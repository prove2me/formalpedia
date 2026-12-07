-- Prove2me | Definitions.hex_67.hex_5e.Def_CityOAEP
-- name    : CityOAEP
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T21:52:53.828597+00:00
-- url     : https://prove2.me/theorems/675e5859-27b4-5b78-9015-0906114eb46c
-- title:
--   OAEP and OAEP+ in the random-oracle model: trapdoor permutations, IND-CCA2 games, extractors and fixed reductions
-- statement:
--   The model shared by every statement of the mission. `prob` is the uniform probability over a finite type ($0$ on an empty type). Adversaries are adaptive oracle algorithms (`OComp`, a free monad of queries) with finite coins. `TDP D` is a trapdoor-permutation family on a finite domain $D$ with key coins, public evaluation $f(pk,\cdot)$ and trapdoor inversion; `TDP.Correct` says inversion undoes evaluation. `advOW`, `advPDOW`, `advSPDOW` are the one-wayness, partial-domain and set-partial-domain one-wayness advantages; `pickRed` outputs a uniformly chosen list entry. OAEP over finite additive groups $M,Z,R$: $s=(m,0)+G(r)$, $t=r+H(s)$, $c=f(pk,(s,t))$; decryption rejects unless the redundancy is $0$. OAEP+: $s=(m+G(r),H'(r,m))$, $t=r+H(s)$; decryption rejects unless $s_2=H'(r,m)$. `advOAEP` / `advPlus` are the IND-CCA2 advantages $|\Pr[A\to1\mid b=0]-\Pr[A\to1\mid b=1]|$ with uniformly random oracles, a single challenge, budgets $q_G,(q_{H'}),q_H,q_D$ enforced by the game, and decryption of the issued challenge refused. Fixed reductions: simulators `oaepSimO`/`plusSimO` (challenge = inversion instance, oracle queries answered and logged, decryption by the plaintext extractors `oaepExt`/`plusExt`), inverters `pdRed`, `owRed`, `plusRed`.
-- source:
--   M. Bellare, P. Rogaway, Optimal asymmetric encryption, EUROCRYPT 1994, https://cseweb.ucsd.edu/~mihir/papers/oaep.pdf; V. Shoup, OAEP reconsidered, CRYPTO 2001 / J. Cryptology 15(4), 2002, https://eprint.iacr.org/2000/060; E. Fujisaki, T. Okamoto, D. Pointcheval, J. Stern, RSA-OAEP is secure under the RSA assumption, CRYPTO 2001 / J. Cryptology 17(2), 2004, https://eprint.iacr.org/2000/061

import Mathlib

/-!
# OAEP and OAEP+ in the random-oracle model

* A trapdoor-permutation family `TDP D` on a finite domain `D`, with one-wayness `advOW`.
  For a product domain `S × T`: partial-domain one-wayness `advPDOW` (recover the `S`-part)
  and set partial-domain one-wayness `advSPDOW` (output a list whose first `L` entries
  contain the `S`-part), and the fixed reduction `pickRed` (output a uniformly chosen entry).
* OAEP (Bellare–Rogaway 1994) over finite additive groups `M` (messages), `Z` (redundancy,
  the role of `0^{k1}`) and `R` (randomness, `{0,1}^{k0}`); bit-string XOR is the case
  `M = (ZMod 2)^n`, etc. With random oracles `G : R → M × Z` and `H : M × Z → R`:
  `s = (m, 0) + G r`, `t = r + H s`, ciphertext `f(s, t)`. Decryption inverts `f`,
  recomputes `r = t - H s`, `(m, z) = s - G r`, and rejects unless `z = 0`.
* OAEP+ (Shoup 2001) with oracles `G : R → M`, `H' : R × M → Z`, `H : M × Z → R`:
  `s = (m + G r, H'(r, m))`, `t = r + H s`; decryption rejects unless the second part of
  `s` equals `H'(r, m)`.
* The IND-CCA2 games of both schemes in the random-oracle model, with explicit budgets on
  the number of answered oracle and decryption queries (the random oracles are uniformly
  random functions, sampled as part of the game's coins).
* The fixed reductions: the shared OAEP simulator `oaepSimO` (challenge = the inversion
  instance, oracles answered from uniformly random functions and logged, decryption answered
  by the plaintext extractor `oaepExt`), the set-PD-OW inverter `pdRed` (outputs the logged
  `H`-queries) and the OW inverter `owRed` (searches the logged `G`/`H` pairs); for OAEP+
  the simulator `plusSimO`, extractor `plusExt` and OW inverter `plusRed`.

All randomness is uniform over finite types (`prob`); adversaries are computationally
unbounded and have finite coin sets; every reduction is defined before the trapdoor
permutation and the adversary are quantified.
-/

namespace CityOAEP

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle computations -/

/-- A computation with adaptive access to an oracle with queries `Q` and answers `A`. -/
inductive OComp (Q A α : Type) : Type
  | ret : α → OComp Q A α
  | query : Q → (A → OComp Q A α) → OComp Q A α

/-- Run a computation against a stateful oracle `O`; returns the result and final state. -/
def OComp.run {Q A α S : Type} (O : S → Q → A × S) : OComp Q A α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => OComp.run O (k (O s q).1) (O s q).2

/-- An oracle adversary with finite coins `Ω` that first receives an input of type `I`. -/
structure OAdv (I Q A α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  comp : Ω → I → OComp Q A α

attribute [instance] OAdv.fintypeΩ

/-- All pairs `(a, b)` with `a ∈ l₁`, `b ∈ l₂` (in lexicographic order). -/
def pairs {α β : Type} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap (fun a => l₂.map (fun b => (a, b)))

/-! ## Trapdoor permutations and (partial-domain) one-wayness -/

/-- A trapdoor-permutation family on the finite domain `D`: key generation from finite coins
`KC`, public evaluation `eval pk` and trapdoor inversion `inv sk`. -/
structure TDP (D : Type) where
  PK : Type
  SK : Type
  KC : Type
  [fintypeKC : Fintype KC]
  keygen : KC → PK × SK
  eval : PK → D → D
  inv : SK → D → D

attribute [instance] TDP.fintypeKC

/-- Correctness: `inv sk` inverts `eval pk` on every generated key pair (so `eval pk` is a
permutation of the finite set `D`). -/
def TDP.Correct {D : Type} (F : TDP D) : Prop :=
  ∀ kc x, F.inv (F.keygen kc).2 (F.eval (F.keygen kc).1 x) = x

/-- An inverter with finite coins `Ω`: on a public key and an image it outputs a value of
type `α` (a preimage, a partial preimage, or a list of candidates). -/
structure Inv (PK D α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → PK → D → α

attribute [instance] Inv.fintypeΩ

/-- One-wayness advantage: `Pr[I(pk, f(pk, x)) = x]` for uniform key coins and uniform
`x ∈ D`. -/
noncomputable def advOW {D : Type} [Fintype D] (F : TDP D) (I : Inv F.PK D D) : ℝ :=
  prob (fun w : I.Ω × F.KC × D =>
    I.run w.1 (F.keygen w.2.1).1 (F.eval (F.keygen w.2.1).1 w.2.2) = w.2.2)

section Partial

variable {S T : Type} [Fintype S] [Fintype T]

/-- Partial-domain one-wayness advantage: `Pr[I(pk, f(pk, (s, t))) = s]` for uniform
`(s, t) ∈ S × T`. -/
noncomputable def advPDOW (F : TDP (S × T)) (I : Inv F.PK (S × T) S) : ℝ :=
  prob (fun w : I.Ω × F.KC × (S × T) =>
    I.run w.1 (F.keygen w.2.1).1 (F.eval (F.keygen w.2.1).1 w.2.2) = w.2.2.1)

/-- Set partial-domain one-wayness advantage with list size `L`:
`Pr[s ∈ first L entries of I(pk, f(pk, (s, t)))]` for uniform `(s, t)`. -/
noncomputable def advSPDOW (F : TDP (S × T)) (L : ℕ) (I : Inv F.PK (S × T) (List S)) : ℝ :=
  prob (fun w : I.Ω × F.KC × (S × T) =>
    w.2.2.1 ∈ (I.run w.1 (F.keygen w.2.1).1 (F.eval (F.keygen w.2.1).1 w.2.2)).take L)

/-- **Set-PD-OW to PD-OW reduction.** Coins `(ω, i)` with `i` uniform in `Fin L`; output the
`i`-th entry of the list (or `default` if the list is shorter). -/
def pickRed {PK : Type} [Inhabited S] (L : ℕ) (I : Inv PK (S × T) (List S)) :
    Inv PK (S × T) S where
  Ω := I.Ω × Fin L
  run w pk y := ((I.run w.1 pk y).take L)[w.2.val]?.getD default

end Partial

/-! ## OAEP -/

section OAEP

variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

/-- The OAEP/OAEP+ trapdoor-permutation domain `(s, t) ∈ (M × Z) × R`. -/
abbrev Dom (M Z R : Type) := (M × Z) × R

/-- OAEP padding: `s = (m, 0) + G r`, `t = r + H s`. -/
def oaepPad (G : R → M × Z) (H : M × Z → R) (m : M) (r : R) : Dom M Z R :=
  ((m, 0) + G r, r + H ((m, 0) + G r))

/-- OAEP unpadding: `r = t - H s`, `(m, z) = s - G r`; reject unless `z = 0`. -/
def oaepUnpad (G : R → M × Z) (H : M × Z → R) (x : Dom M Z R) : Option M :=
  if (x.1 - G (x.2 - H x.1)).2 = 0 then some (x.1 - G (x.2 - H x.1)).1 else none

/-- OAEP encryption of `m` with randomness `r`: `f(pk, oaepPad G H m r)`. -/
def oaepEnc (F : TDP (Dom M Z R)) (G : R → M × Z) (H : M × Z → R) (pk : F.PK) (m : M)
    (r : R) : Dom M Z R :=
  F.eval pk (oaepPad G H m r)

/-- OAEP decryption: `oaepUnpad G H (f⁻¹(sk, y))`. -/
def oaepDec (F : TDP (Dom M Z R)) (G : R → M × Z) (H : M × Z → R) (sk : F.SK)
    (y : Dom M Z R) : Option M :=
  oaepUnpad G H (F.inv sk y)

/-- Queries of an OAEP CCA adversary: the challenge pair, `G`, `H`, decryption. -/
inductive Qry (M Z R : Type)
  | chal : M → M → Qry M Z R
  | g : R → Qry M Z R
  | h : M × Z → Qry M Z R
  | dec : Dom M Z R → Qry M Z R

/-- Answers: challenge ciphertext (`none` after the first challenge query), `G`-value,
`H`-value, decryption result. -/
inductive Ans (M Z R : Type)
  | ct : Option (Dom M Z R) → Ans M Z R
  | gv : M × Z → Ans M Z R
  | hv : R → Ans M Z R
  | pt : Option M → Ans M Z R

/-- State of the real CCA oracle: the challenge ciphertext (once issued) and the numbers of
answered `G`, `H` and decryption queries. -/
structure GSt (C : Type) where
  ch : Option C := none
  ng : ℕ := 0
  nh : ℕ := 0
  nd : ℕ := 0

/-- The real OAEP IND-CCA2 oracle with random oracles `G`, `H`, key pair `(pk, sk)`,
challenge randomness `rs` and challenge bit `b`. The first challenge query `(m₀, m₁)` is
answered with `oaepEnc pk m_b rs`, later ones with `none`. Only the first `qG` (resp. `qH`,
`qD`) queries to `G` (resp. `H`, decryption) are answered; later ones get `0`/`none`.
Decrypting the issued challenge gives `none`. -/
def oaepO (F : TDP (Dom M Z R)) (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (pk : F.PK)
    (sk : F.SK) (rs : R) (b : Bool) : GSt (Dom M Z R) → Qry M Z R → Ans M Z R × GSt (Dom M Z R)
  | st, .chal m₀ m₁ =>
    match st.ch with
    | none =>
      (.ct (some (oaepEnc F G H pk (if b then m₁ else m₀) rs)),
        { st with ch := some (oaepEnc F G H pk (if b then m₁ else m₀) rs) })
    | some _ => (.ct none, st)
  | st, .g r => if st.ng < qG then (.gv (G r), { st with ng := st.ng + 1 }) else (.gv 0, st)
  | st, .h s => if st.nh < qH then (.hv (H s), { st with nh := st.nh + 1 }) else (.hv 0, st)
  | st, .dec y =>
    if st.nd < qD then
      (.pt (if st.ch = some y then none else oaepDec F G H sk y), { st with nd := st.nd + 1 })
    else (.pt none, st)

/-- Output of the OAEP IND-CCA2 game with bit `b` on coins `(ω, key coins, rs, G, H)`; the
random oracles `G`, `H` are uniformly random functions. -/
def oaepOut (F : TDP (Dom M Z R)) (qG qH qD : ℕ) (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool)
    (b : Bool) (w : A.Ω × F.KC × R × (R → M × Z) × (M × Z → R)) : Bool :=
  ((A.comp w.1 (F.keygen w.2.1).1).run
    (oaepO F w.2.2.2.1 w.2.2.2.2 qG qH qD (F.keygen w.2.1).1 (F.keygen w.2.1).2 w.2.2.1 b)
    {}).1

/-- OAEP IND-CCA2 advantage in the random-oracle model:
`|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. With `qD = 0` this is IND-CPA. -/
noncomputable def advOAEP (F : TDP (Dom M Z R)) (qG qH qD : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) : ℝ :=
  |prob (fun w => oaepOut F qG qH qD A false w = true) -
    prob (fun w => oaepOut F qG qH qD A true w = true)|

/-- **OAEP plaintext extractor** (FOPS01): given the logged `G`-queries `gl` and
`H`-queries `hl`, look for `r ∈ gl`, `s ∈ hl` with `s - G r = (m, 0)` and
`oaepEnc pk m r = y`, and return that `m`; otherwise `none`. -/
def oaepExt (F : TDP (Dom M Z R)) (pk : F.PK) (G : R → M × Z) (H : M × Z → R) (gl : List R)
    (hl : List (M × Z)) (y : Dom M Z R) : Option M :=
  ((pairs gl hl).find? (fun p =>
      decide ((p.2 - G p.1).2 = 0 ∧ oaepEnc F G H pk (p.2 - G p.1).1 p.1 = y))).map
    (fun p => (p.2 - G p.1).1)

/-- State of the reduction's simulator: whether the challenge was issued, the numbers of
answered `G`, `H`, decryption queries, and the logs of `G`- and `H`-queries. -/
structure SSt (M Z R : Type) where
  issued : Bool := false
  ng : ℕ := 0
  nh : ℕ := 0
  nd : ℕ := 0
  gl : List R := []
  hl : List (M × Z) := []

/-- **The OAEP simulator** used by the reductions, on instance `y`: the challenge is `y`
itself (whatever `(m₀, m₁)`); `G`, `H` queries are answered by the functions `G`, `H` and
logged (same budgets as the real game); decryption queries (at most `qD`) are answered by
`oaepExt` on the current logs, and the issued challenge by `none`. -/
def oaepSimO (F : TDP (Dom M Z R)) (pk : F.PK) (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ)
    (y : Dom M Z R) : SSt M Z R → Qry M Z R → Ans M Z R × SSt M Z R
  | st, .chal _ _ => if st.issued then (.ct none, st) else (.ct (some y), { st with issued := true })
  | st, .g r =>
    if st.ng < qG then (.gv (G r), { st with ng := st.ng + 1, gl := st.gl ++ [r] })
    else (.gv 0, st)
  | st, .h s =>
    if st.nh < qH then (.hv (H s), { st with nh := st.nh + 1, hl := st.hl ++ [s] })
    else (.hv 0, st)
  | st, .dec y' =>
    if st.nd < qD then
      (.pt (if st.issued = true ∧ y' = y then none else oaepExt F pk G H st.gl st.hl y'),
        { st with nd := st.nd + 1 })
    else (.pt none, st)

/-- Final simulator state after running `A` (coins `ω`, public key `pk`) on instance `y`. -/
def oaepSimRun (F : TDP (Dom M Z R)) (qG qH qD : ℕ) (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool)
    (ω : A.Ω) (G : R → M × Z) (H : M × Z → R) (pk : F.PK) (y : Dom M Z R) : SSt M Z R :=
  ((A.comp ω pk).run (oaepSimO F pk G H qG qH qD y) {}).2

/-- **Set-PD-OW reduction for OAEP** (FOPS01). Coins `(ω, G, H)` with `G`, `H` uniformly
random functions; on `(pk, y)` run `A` against `oaepSimO` and output the list of `A`'s
(answered) `H`-queries. -/
def pdRed (F : TDP (Dom M Z R)) (qG qH qD : ℕ) (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    Inv F.PK (Dom M Z R) (List (M × Z)) where
  Ω := A.Ω × (R → M × Z) × (M × Z → R)
  run w pk y := (oaepSimRun F qG qH qD A w.1 w.2.1 w.2.2 pk y).hl

/-- **OW reduction for OAEP** (BR94). Coins `(ω, G, H)`; on `(pk, y)` run `A` against
`oaepSimO`, then search the pairs `(r, s)` of logged `G`- and `H`-queries for one with
`f(pk, (s, r + H s)) = y` and output `(s, r + H s)` (or `y` if none is found). -/
def owRed (F : TDP (Dom M Z R)) (qG qH qD : ℕ) (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    Inv F.PK (Dom M Z R) (Dom M Z R) where
  Ω := A.Ω × (R → M × Z) × (M × Z → R)
  run w pk y :=
    (((pairs (oaepSimRun F qG qH qD A w.1 w.2.1 w.2.2 pk y).gl
        (oaepSimRun F qG qH qD A w.1 w.2.1 w.2.2 pk y).hl).find?
      (fun p => decide (F.eval pk (p.2, p.1 + w.2.2 p.2) = y))).map
      (fun p => (p.2, p.1 + w.2.2 p.2))).getD y

end OAEP

/-! ## OAEP+ -/

section OAEPPlus

variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

/-- OAEP+ padding: `s = (m + G r, H'(r, m))`, `t = r + H s`. -/
def plusPad (G : R → M) (H' : R × M → Z) (H : M × Z → R) (m : M) (r : R) : Dom M Z R :=
  ((m + G r, H' (r, m)), r + H (m + G r, H' (r, m)))

/-- OAEP+ unpadding: `r = t - H s`, `m = s₁ - G r`; reject unless `s₂ = H'(r, m)`. -/
def plusUnpad (G : R → M) (H' : R × M → Z) (H : M × Z → R) (x : Dom M Z R) : Option M :=
  if x.1.2 = H' (x.2 - H x.1, x.1.1 - G (x.2 - H x.1)) then some (x.1.1 - G (x.2 - H x.1))
  else none

/-- OAEP+ encryption: `f(pk, plusPad G H' H m r)`. -/
def plusEnc (F : TDP (Dom M Z R)) (G : R → M) (H' : R × M → Z) (H : M × Z → R) (pk : F.PK)
    (m : M) (r : R) : Dom M Z R :=
  F.eval pk (plusPad G H' H m r)

/-- OAEP+ decryption: `plusUnpad G H' H (f⁻¹(sk, y))`. -/
def plusDec (F : TDP (Dom M Z R)) (G : R → M) (H' : R × M → Z) (H : M × Z → R) (sk : F.SK)
    (y : Dom M Z R) : Option M :=
  plusUnpad G H' H (F.inv sk y)

/-- Queries of an OAEP+ CCA adversary: challenge pair, `G`, `H'`, `H`, decryption. -/
inductive QryP (M Z R : Type)
  | chal : M → M → QryP M Z R
  | g : R → QryP M Z R
  | h' : R × M → QryP M Z R
  | h : M × Z → QryP M Z R
  | dec : Dom M Z R → QryP M Z R

/-- Answers to OAEP+ queries. -/
inductive AnsP (M Z R : Type)
  | ct : Option (Dom M Z R) → AnsP M Z R
  | gv : M → AnsP M Z R
  | h'v : Z → AnsP M Z R
  | hv : R → AnsP M Z R
  | pt : Option M → AnsP M Z R

/-- State of the real OAEP+ oracle: challenge and numbers of answered `G`, `H'`, `H`,
decryption queries. -/
structure GStP (C : Type) where
  ch : Option C := none
  ng : ℕ := 0
  nh' : ℕ := 0
  nh : ℕ := 0
  nd : ℕ := 0

/-- The real OAEP+ IND-CCA2 oracle (as `oaepO`, with the extra oracle `H'` and budget
`qH'`). -/
def plusO (F : TDP (Dom M Z R)) (G : R → M) (H' : R × M → Z) (H : M × Z → R)
    (qG qH' qH qD : ℕ) (pk : F.PK) (sk : F.SK) (rs : R) (b : Bool) :
    GStP (Dom M Z R) → QryP M Z R → AnsP M Z R × GStP (Dom M Z R)
  | st, .chal m₀ m₁ =>
    match st.ch with
    | none =>
      (.ct (some (plusEnc F G H' H pk (if b then m₁ else m₀) rs)),
        { st with ch := some (plusEnc F G H' H pk (if b then m₁ else m₀) rs) })
    | some _ => (.ct none, st)
  | st, .g r => if st.ng < qG then (.gv (G r), { st with ng := st.ng + 1 }) else (.gv 0, st)
  | st, .h' p =>
    if st.nh' < qH' then (.h'v (H' p), { st with nh' := st.nh' + 1 }) else (.h'v 0, st)
  | st, .h s => if st.nh < qH then (.hv (H s), { st with nh := st.nh + 1 }) else (.hv 0, st)
  | st, .dec y =>
    if st.nd < qD then
      (.pt (if st.ch = some y then none else plusDec F G H' H sk y), { st with nd := st.nd + 1 })
    else (.pt none, st)

/-- Output of the OAEP+ IND-CCA2 game with bit `b` on coins `(ω, key coins, rs, G, H', H)`;
the three random oracles are uniformly random functions. -/
def plusOut (F : TDP (Dom M Z R)) (qG qH' qH qD : ℕ)
    (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) (b : Bool)
    (w : A.Ω × F.KC × R × (R → M) × (R × M → Z) × (M × Z → R)) : Bool :=
  ((A.comp w.1 (F.keygen w.2.1).1).run
    (plusO F w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 qG qH' qH qD (F.keygen w.2.1).1
      (F.keygen w.2.1).2 w.2.2.1 b) {}).1

/-- OAEP+ IND-CCA2 advantage in the random-oracle model. -/
noncomputable def advPlus (F : TDP (Dom M Z R)) (qG qH' qH qD : ℕ)
    (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) : ℝ :=
  |prob (fun w => plusOut F qG qH' qH qD A false w = true) -
    prob (fun w => plusOut F qG qH' qH qD A true w = true)|

/-- **OAEP+ plaintext extractor** (Shoup 2001): look for a logged `H'`-query `(r, m)` with
`plusEnc pk m r = y` and return that `m`; otherwise `none`. -/
def plusExt (F : TDP (Dom M Z R)) (pk : F.PK) (G : R → M) (H' : R × M → Z) (H : M × Z → R)
    (hl' : List (R × M)) (y : Dom M Z R) : Option M :=
  (hl'.find? (fun p => decide (plusEnc F G H' H pk p.2 p.1 = y))).map Prod.snd

/-- State of the OAEP+ simulator: challenge issued, counters, and logs of `G`-, `H'`- and
`H`-queries. -/
structure SStP (M Z R : Type) where
  issued : Bool := false
  ng : ℕ := 0
  nh' : ℕ := 0
  nh : ℕ := 0
  nd : ℕ := 0
  gl : List R := []
  hl' : List (R × M) := []
  hl : List (M × Z) := []

/-- **The OAEP+ simulator** on instance `y`: challenge `y`; `G`, `H'`, `H` answered by the
given functions and logged (same budgets as the real game); decryption (at most `qD`)
answered by `plusExt` on the current `H'`-log, the issued challenge by `none`. -/
def plusSimO (F : TDP (Dom M Z R)) (pk : F.PK) (G : R → M) (H' : R × M → Z) (H : M × Z → R)
    (qG qH' qH qD : ℕ) (y : Dom M Z R) : SStP M Z R → QryP M Z R → AnsP M Z R × SStP M Z R
  | st, .chal _ _ => if st.issued then (.ct none, st) else (.ct (some y), { st with issued := true })
  | st, .g r =>
    if st.ng < qG then (.gv (G r), { st with ng := st.ng + 1, gl := st.gl ++ [r] })
    else (.gv 0, st)
  | st, .h' p =>
    if st.nh' < qH' then (.h'v (H' p), { st with nh' := st.nh' + 1, hl' := st.hl' ++ [p] })
    else (.h'v 0, st)
  | st, .h s =>
    if st.nh < qH then (.hv (H s), { st with nh := st.nh + 1, hl := st.hl ++ [s] })
    else (.hv 0, st)
  | st, .dec y' =>
    if st.nd < qD then
      (.pt (if st.issued = true ∧ y' = y then none else plusExt F pk G H' H st.hl' y'),
        { st with nd := st.nd + 1 })
    else (.pt none, st)

/-- Final OAEP+ simulator state. -/
def plusSimRun (F : TDP (Dom M Z R)) (qG qH' qH qD : ℕ)
    (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) (ω : A.Ω) (G : R → M) (H' : R × M → Z)
    (H : M × Z → R) (pk : F.PK) (y : Dom M Z R) : SStP M Z R :=
  ((A.comp ω pk).run (plusSimO F pk G H' H qG qH' qH qD y) {}).2

/-- Candidate `r`-values of the OAEP+ inverter: logged `G`-queries and the `r`-parts of
logged `H'`-queries. -/
def plusCandR (st : SStP M Z R) : List R := st.gl ++ st.hl'.map Prod.fst

/-- Candidate `s`-values of the OAEP+ inverter: logged `H`-queries and the values
`(m + G r, H'(r, m))` for logged `H'`-queries `(r, m)`. -/
def plusCandS (G : R → M) (H' : R × M → Z) (st : SStP M Z R) : List (M × Z) :=
  st.hl ++ st.hl'.map (fun p => (p.2 + G p.1, H' p))

/-- **OW reduction for OAEP+** (Shoup 2001). Coins `(ω, G, H', H)`; on `(pk, y)` run `A`
against `plusSimO`, then search candidate pairs `(r, s)` for `f(pk, (s, r + H s)) = y` and
output `(s, r + H s)` (or `y` if none is found). -/
def plusRed (F : TDP (Dom M Z R)) (qG qH' qH qD : ℕ)
    (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) : Inv F.PK (Dom M Z R) (Dom M Z R) where
  Ω := A.Ω × (R → M) × (R × M → Z) × (M × Z → R)
  run w pk y :=
    (((pairs (plusCandR (plusSimRun F qG qH' qH qD A w.1 w.2.1 w.2.2.1 w.2.2.2 pk y))
        (plusCandS w.2.1 w.2.2.1
          (plusSimRun F qG qH' qH qD A w.1 w.2.1 w.2.2.1 w.2.2.2 pk y))).find?
      (fun p => decide (F.eval pk (p.2, p.1 + w.2.2.2 p.2) = y))).map
      (fun p => (p.2, p.1 + w.2.2.2 p.2))).getD y

end OAEPPlus

end CityOAEP


