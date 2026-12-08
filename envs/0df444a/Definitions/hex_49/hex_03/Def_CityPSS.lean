-- Prove2me | Definitions.hex_49.hex_03.Def_CityPSS
-- name    : CityPSS
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T21:52:56.055353+00:00
-- url     : https://prove2.me/theorems/4903cec3-ef99-5c9e-8b83-0a7428e47e12
-- title:
--   Trapdoor-permutation signatures in the ROM: PFDH, PSS, Katz–Wang one-bit FDH, FDH, their fixed reductions and Coron's meta-reduction
-- statement:
--   The model shared by every statement of the mission. Probabilities are uniform averages over finite types (`prob`). The trapdoor permutation is an automorphism $f$ of a finite commutative group $G$ (abstract RSA), with $f^{-1}$ as trapdoor; an inverter $I$ has finite nonempty coins and $\mathrm{Adv}^{\mathrm{ow}}_f(I)=\Pr[I(f(x))=x]$ for uniform $x\in G$ (`advOW`). Adversaries are adaptive oracle computations (`OComp`, a free monad) with finite nonempty coins, run against stateful oracles (`OComp.run`). Random oracles are uniform functions between finite types. The file defines the EUF-CMA games and advantages for PFDH (`advPFDH`, at most $q_S$ signing queries, salts from a uniform table $\rho(m,k)$), PSS (`advPSS`, encoding $\mathrm{enc}:G\cong W\times R_s\times\Gamma$, at most $q_H$ queries to $h$ and $g$ together and $q_S$ signing queries), the Katz–Wang one-bit scheme (`advKW`, secret uniform bit $b(m)$) and FDH (`advFDH`); the fixed reductions `pfdhRed`, `pssRed`, `kwRed`, defined uniformly in $f$ and the adversary and using $f$ only in the forward direction; Coron's ideal forger `idealForger`; simple (non-rewinding) reductions `SimpleRed` with success `succRed`; and Coron's meta-reduction `metaRed`. Over-budget queries are answered `none`; a forgery wins only on a message that was never signed.
-- source:
--   M. Bellare, P. Rogaway, The exact security of digital signatures: how to sign with RSA and Rabin, EUROCRYPT 1996, https://doi.org/10.1007/3-540-68339-9_34 (full version: https://cseweb.ucsd.edu/~mihir/papers/exactsigs.html); J.-S. Coron, Optimal security proofs for PSS and other signature schemes, EUROCRYPT 2002, https://eprint.iacr.org/2001/062; J. Katz, N. Wang, Efficiency improvements for signature schemes with tight security reductions, ACM CCS 2003, https://doi.org/10.1145/948109.948132

import Mathlib

/-!
# Probabilistic and tight trapdoor-permutation signatures in the random-oracle model

* The trapdoor permutation is an automorphism `f : G ≃* G` of a finite commutative group
  (abstract RSA: `x ↦ x ^ e` on `(ZMod n)ˣ`); `f.symm` is the trapdoor. Its homomorphic
  structure `f (x * y) = f x * f y` is the random self-reducibility used by every reduction.
* Inverters `Inv G` and one-wayness `advOW f I = Pr[I(f x) = x]`, `x` uniform in `G`.
* Oracle computations `OComp` (free monad, adaptive queries) run against stateful oracles.
* PFDH (probabilistic full-domain hash, Coron 2002), PSS (Bellare–Rogaway 1996), the
  Katz–Wang one-bit scheme (Katz–Wang 2003) and plain FDH, each with its EUF-CMA game in
  the random-oracle model; every random oracle is a uniformly random function between
  finite types.
* Fixed reductions, defined before any adversary: `pfdhRed`, `pssRed`, `kwRed`, and
  Coron's meta-reduction `metaRed` turning any simple reduction for FDH into an inverter.

All randomness is uniform over finite types (`prob`); adversaries are computationally
unbounded with finite nonempty coin sets; signing and hash budgets are enforced by the game
oracles (over-budget queries get `none`).
-/

namespace CityPSS

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle computations -/

/-- A computation with adaptive access to an oracle with queries `Q` and answers `R`. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

/-- Sequential composition. -/
def OComp.bind {Q R α β : Type} : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | .ret a, f => f a
  | .query q k, f => .query q (fun r => (k r).bind f)

/-- Run a computation against a stateful oracle `O`; returns the result and final state. -/
def OComp.run {Q R α S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => OComp.run O (k (O s q).1) (O s q).2

/-- Query the oracle on each element of a list (tagged by `tag`), in order, and return the
list of answers. -/
def queryAll {Q R A : Type} (tag : A → Q) : List A → OComp Q R (List R)
  | [] => .ret []
  | a :: as => .query (tag a) (fun r => (queryAll tag as).bind (fun rs => .ret (r :: rs)))

/-- An oracle adversary with finite nonempty coins `Ω`, queries `Q`, answers `R` and
output `O`. (The trapdoor permutation is fixed, so the adversary gets no input.) -/
structure OAdv (Q R O : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  comp : Ω → OComp Q R O

attribute [instance] OAdv.fintypeΩ OAdv.nonemptyΩ

/-- Lookup in an association list (first match). -/
def lk {K V : Type} [DecidableEq K] (T : List (K × V)) (k : K) : Option V :=
  (T.find? (fun p => decide (p.1 = k))).map Prod.snd

/-! ## Trapdoor permutation and one-wayness -/

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- An inverter for `f`: on an image `y` it outputs a candidate preimage. -/
structure Inv (G : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → G → G

attribute [instance] Inv.fintypeΩ Inv.nonemptyΩ

/-- One-wayness advantage: `Pr[I(f x) = x]` for `x` uniform in `G` (and `I`'s coins). -/
noncomputable def advOW (f : G ≃* G) (I : Inv G) : ℝ :=
  prob (fun w : I.Ω × G => I.run w.1 (f w.2) = w.2)

/-! ## PFDH: probabilistic full-domain hash

Sign `m`: draw a salt `r ∈ Rs` (`|Rs| = 2 ^ k₀`), output `(f⁻¹(H(m, r)), r)`; a signature
`(σ, r)` on `m` is valid iff `f σ = H(m, r)`. The random oracle is a uniform
`H : M × Rs → G`. The signer's salts are a uniform table `ρ : M → Fin qS → Rs`: the
`k`-th signature on `m` uses `ρ m k`. Since every entry is used at most once, the salts of
the signing queries are independent and uniform, exactly as for fresh salts. -/

section PFDH

variable {M Rs : Type} [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]

/-- PFDH queries: `.inl (m, r)` asks `H(m, r)`, `.inr m` asks for a signature on `m`. -/
abbrev PFQ (M Rs : Type) := (M × Rs) ⊕ M
/-- PFDH answers: a hash value, or a signature with its salt (`none` past the budget). -/
abbrev PFR (G Rs : Type) := G ⊕ Option (G × Rs)

/-- Salt of the next signature on `m`, given the list `L` of messages signed so far
(defined while `L.length < qS`). -/
def pfSalt {qS : ℕ} (ρ : M → Fin qS → Rs) (L : List M) (m : M) (hL : L.length < qS) : Rs :=
  ρ m ⟨L.count m, lt_of_le_of_lt (List.count_le_length) hL⟩

/-- PFDH EUF-CMA oracle. State = list of signed messages. At most `qS` signing queries are
answered. -/
def pfdhO (f : G ≃* G) (qS : ℕ) (H : M × Rs → G) (ρ : M → Fin qS → Rs) :
    List M → PFQ M Rs → PFR G Rs × List M
  | L, .inl p => (.inl (H p), L)
  | L, .inr m =>
    if hL : L.length < qS then
      (.inr (some (f.symm (H (m, pfSalt ρ L m hL)), pfSalt ρ L m hL)), L ++ [m])
    else (.inr none, L)

/-- The PFDH forger wins: its output `(m*, r*, σ*)` verifies and `m*` was never signed. -/
def pfdhWins (f : G ≃* G) (qS : ℕ) (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G))
    (w : A.Ω × (M × Rs → G) × (M → Fin qS → Rs)) : Prop :=
  let out := (A.comp w.1).run (pfdhO f qS w.2.1 w.2.2) []
  f out.1.2.2 = w.2.1 (out.1.1, out.1.2.1) ∧ out.1.1 ∉ out.2

/-- PFDH EUF-CMA advantage with at most `qS` signing queries (any number of hash queries),
over the forger's coins, a uniform random oracle `H` and uniform signing salts. -/
noncomputable def advPFDH (f : G ≃* G) (qS : ℕ)
    (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) : ℝ :=
  prob (pfdhWins f qS A)

/-- Salt `r` is among the first `t` pre-drawn salts of `m`. -/
def listed {qS : ℕ} (t : ℕ) (ρ : M → Fin qS → Rs) (m : M) (r : Rs) : Bool :=
  decide (∃ k : Fin qS, k.val < t ∧ ρ m k = r)

/-- The random oracle programmed by `pfdhRed` on instance `y`: if `m` is of embedding type
(`c m = 0`) and `r` is not one of the first `t` salts of `m`, `H(m, r) = y * f(s(m, r))`;
otherwise `H(m, r) = f(s(m, r))`. -/
def pfdhSimH (f : G ≃* G) {N qS : ℕ} (t : ℕ) (y : G) (c : M → Fin N) (s : M × Rs → G)
    (ρ : M → Fin qS → Rs) (p : M × Rs) : G :=
  if (c p.1).val = 0 ∧ listed t ρ p.1 p.2 = false then y * f (s p) else f (s p)

/-- Oracle simulated by `pfdhRed`: hash queries get `pfdhSimH`; the `k`-th signing query on
`m` uses salt `ρ m k` and is answered `(s(m, r), r)`, except that it aborts (answers `none`)
if `m` has embedding type and `k ≥ t`. The budget `qS` is enforced as in `pfdhO`. -/
def pfdhSimO (f : G ≃* G) {N : ℕ} (qS t : ℕ) (y : G) (c : M → Fin N) (s : M × Rs → G)
    (ρ : M → Fin qS → Rs) : List M → PFQ M Rs → PFR G Rs × List M
  | L, .inl p => (.inl (pfdhSimH f t y c s ρ p), L)
  | L, .inr m =>
    if hL : L.length < qS then
      if (c m).val = 0 ∧ t ≤ L.count m then (.inr none, L ++ [m])
      else (.inr (some (s (m, pfSalt ρ L m hL), pfSalt ρ L m hL)), L ++ [m])
    else (.inr none, L)

/-- **Coron's PFDH reduction** with list length `t` and bias `1 / N`. Coins: the forger's
coins, message types `c : M → Fin N` (embedding type iff `c m = 0`), `s : M × Rs → G` and
salt lists `ρ`. Run the forger against `pfdhSimO` and output `σ* * s(m*, r*)⁻¹`. -/
def pfdhRed (f : G ≃* G) (qS t N : ℕ) [NeZero N]
    (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) : Inv G where
  Ω := A.Ω × (M → Fin N) × (M × Rs → G) × (M → Fin qS → Rs)
  nonemptyΩ := ⟨(Classical.arbitrary _, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
    fun _ => 1, fun _ _ => Classical.arbitrary _)⟩
  run w y :=
    let out := (A.comp w.1).run (pfdhSimO f qS t y w.2.1 w.2.2.1 w.2.2.2) []
    out.1.2.2 * (w.2.2.1 (out.1.1, out.1.2.1))⁻¹

end PFDH

/-! ## PSS: the probabilistic signature scheme

Random oracles `h : M × Rs → W` and `g : W → Rs × Γ` (`g = (g₁, g₂)`), and a fixed
encoding `enc : G ≃ W × Rs × Γ` of the domain of `f` (BR96: `y = 0 ‖ w ‖ r* ‖ γ`). The salt
group `Rs` plays the role of `{0,1}^{k₀}` with `+` for `⊕`; `W` plays `{0,1}^{k₁}`.
Sign `m` with salt `r`: `w = h(m, r)`, `r* = g₁(w) + r`, `σ = f⁻¹(enc⁻¹(w, r*, g₂(w)))`.
Verify `σ` on `m`: parse `enc(f σ) = (w, r*, γ)`, set `r = r* - g₁(w)`, and accept iff
`h(m, r) = w` and `g₂(w) = γ`. -/

section PSS

variable {M Rs W Γ : Type} [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs]
  [AddCommGroup Rs] [Fintype W] [DecidableEq W] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]

/-- PSS signing with salt `r`. -/
def pssSign (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (h : M × Rs → W) (g : W → Rs × Γ)
    (m : M) (r : Rs) : G :=
  f.symm (enc.symm (h (m, r), (g (h (m, r))).1 + r, (g (h (m, r))).2))

/-- PSS verification. -/
def pssVerify (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (h : M × Rs → W) (g : W → Rs × Γ)
    (m : M) (σ : G) : Prop :=
  h (m, (enc (f σ)).2.1 - (g (enc (f σ)).1).1) = (enc (f σ)).1 ∧
    (g (enc (f σ)).1).2 = (enc (f σ)).2.2

/-- PSS queries: `.inl (m, r)` asks `h(m, r)`, `.inr (.inl w)` asks `g(w)`,
`.inr (.inr m)` asks for a signature on `m`. -/
abbrev PSSQ (M Rs W : Type) := (M × Rs) ⊕ W ⊕ M
/-- PSS answers (`none` past the budget). -/
abbrev PSSR (G Rs W Γ : Type) := Option (W ⊕ (Rs × Γ) ⊕ G)

/-- PSS EUF-CMA oracle. State = (signed messages, number of hash queries). At most `qH`
queries to `h` and `g` together and at most `qS` signing queries are answered; the `j`-th
signature uses the fresh salt `ρ j`. -/
def pssO (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (h : M × Rs → W) (g : W → Rs × Γ)
    (ρ : Fin qS → Rs) : List M × ℕ → PSSQ M Rs W → PSSR G Rs W Γ × (List M × ℕ)
  | (L, n), .inl p => if n < qH then (some (.inl (h p)), (L, n + 1)) else (none, (L, n))
  | (L, n), .inr (.inl w) =>
    if n < qH then (some (.inr (.inl (g w))), (L, n + 1)) else (none, (L, n))
  | (L, n), .inr (.inr m) =>
    if hL : L.length < qS then
      (some (.inr (.inr (pssSign f enc h g m (ρ ⟨L.length, hL⟩)))), (L ++ [m], n))
    else (none, (L, n))

/-- The PSS forger wins: its output `(m*, σ*)` verifies and `m*` was never signed. -/
def pssWins (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G))
    (w : A.Ω × (M × Rs → W) × (W → Rs × Γ) × (Fin qS → Rs)) : Prop :=
  let out := (A.comp w.1).run (pssO f enc qH qS w.2.1 w.2.2.1 w.2.2.2) ([], 0)
  pssVerify f enc w.2.1 w.2.2.1 out.1.1 out.1.2 ∧ out.1.1 ∉ out.2.1

/-- PSS EUF-CMA advantage with at most `qH` random-oracle queries and `qS` signing queries,
over the forger's coins, uniform random oracles `h`, `g` and uniform signing salts. -/
noncomputable def advPSS (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) : ℝ :=
  prob (pssWins f enc qH qS A)

/-- State of the PSS reduction: the `h`-table (point ↦ (`w`, known `u`, embedded?)), the
`g`-table, the signed messages and the number of hash queries. -/
abbrev PSSSt (M Rs W Γ G : Type) :=
  List ((M × Rs) × (W × G × Bool)) × List (W × (Rs × Γ)) × List M × ℕ

/-- Simulated `h` on instance `y` (lazy, programmed). A defined point returns its value. A
new point `p = (m, r)` gets `z = y * f(u p)`, parsed as `enc z = (w, r*, γ)`; it sets
`h(p) = w` and, if `g(w)` is still undefined, `g(w) = (r* - r, γ)`, so that `z` is the
image point of `(m, r)`. -/
def pssSimH (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (y : G) (u : M × Rs → G)
    (st : PSSSt M Rs W Γ G) (p : M × Rs) : W × PSSSt M Rs W Γ G :=
  match lk st.1 p with
  | some v => (v.1, st)
  | none =>
    ((enc (y * f (u p))).1,
      (st.1 ++ [(p, ((enc (y * f (u p))).1, u p, true))],
        (if (lk st.2.1 (enc (y * f (u p))).1).isSome then st.2.1
          else st.2.1 ++ [((enc (y * f (u p))).1,
            ((enc (y * f (u p))).2.1 - p.2, (enc (y * f (u p))).2.2))]),
        st.2.2))

/-- Simulated `g`: a defined point returns its value, a new point `w` gets `g₀ w`. -/
def pssSimG (g0 : W → Rs × Γ) (st : PSSSt M Rs W Γ G) (w : W) :
    (Rs × Γ) × PSSSt M Rs W Γ G :=
  match lk st.2.1 w with
  | some v => (v, st)
  | none => (g0 w, (st.1, st.2.1 ++ [(w, g0 w)], st.2.2))

/-- Simulated signing of `m` with salt `r` and fresh `x`: if `(m, r)` was defined by an
earlier signature, return the same signature; if it was defined by a hash query, abort
(answer `1`); otherwise set `z = f x`, program `h(m, r)` and `g` from `enc z` as in
`pssSimH`, and return `x`. Records `m` as signed. -/
def pssSimSign (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (x : G) (st : PSSSt M Rs W Γ G)
    (m : M) (r : Rs) : G × PSSSt M Rs W Γ G :=
  match lk st.1 (m, r) with
  | some (_, x', false) => (x', (st.1, st.2.1, st.2.2.1 ++ [m], st.2.2.2))
  | some (_, _, true) => (1, (st.1, st.2.1, st.2.2.1 ++ [m], st.2.2.2))
  | none =>
    (x, (st.1 ++ [((m, r), ((enc (f x)).1, x, false))],
      (if (lk st.2.1 (enc (f x)).1).isSome then st.2.1
        else st.2.1 ++ [((enc (f x)).1, ((enc (f x)).2.1 - r, (enc (f x)).2.2))]),
      st.2.2.1 ++ [m], st.2.2.2))

/-- Oracle simulated by `pssRed` on instance `y`, with the same budgets as `pssO`; the
`j`-th signing query uses salt `ρ j` and fresh `v j`. -/
def pssSimO (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y : G) (u : M × Rs → G)
    (v : Fin qS → G) (g0 : W → Rs × Γ) (ρ : Fin qS → Rs) :
    PSSSt M Rs W Γ G → PSSQ M Rs W → PSSR G Rs W Γ × PSSSt M Rs W Γ G
  | st, .inl p =>
    if st.2.2.2 < qH then
      (some (.inl (pssSimH f enc y u st p).1),
        let st' := (pssSimH f enc y u st p).2; (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2 + 1))
    else (none, st)
  | st, .inr (.inl w) =>
    if st.2.2.2 < qH then
      (some (.inr (.inl (pssSimG g0 st w).1)),
        let st' := (pssSimG g0 st w).2; (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2 + 1))
    else (none, st)
  | st, .inr (.inr m) =>
    if hL : st.2.2.1.length < qS then
      (some (.inr (.inr (pssSimSign f enc (v ⟨st.2.2.1.length, hL⟩) st m
        (ρ ⟨st.2.2.1.length, hL⟩)).1)),
        (pssSimSign f enc (v ⟨st.2.2.1.length, hL⟩) st m (ρ ⟨st.2.2.1.length, hL⟩)).2)
    else (none, st)

/-- **The Bellare–Rogaway PSS reduction.** Coins: the forger's coins, `u : M × Rs → G`
(hash points), `v : Fin qS → G` (signatures), `g₀ : W → Rs × Γ` (fresh `g` values) and
signing salts `ρ`. Run the forger against `pssSimO`; on its output `(m*, σ*)` evaluate the
verification queries itself (`g` at `w* = (enc (f σ*)).1`, then `h` at `(m*, r)`), and
output `σ* * x⁻¹` where `x` is the value recorded at `(m*, r)` (`1` if none). -/
def pssRed (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) : Inv G where
  Ω := A.Ω × (M × Rs → G) × (Fin qS → G) × (W → Rs × Γ) × (Fin qS → Rs)
  nonemptyΩ := ⟨(Classical.arbitrary _, fun _ => 1, fun _ => 1,
    fun _ => (0, Classical.arbitrary _), fun _ => 0)⟩
  run w y :=
    let out := (A.comp w.1).run
      (pssSimO f enc qH qS y w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) ([], [], [], 0)
    let z := enc (f out.1.2)
    let gr := pssSimG w.2.2.2.1 out.2 z.1
    let r := z.2.1 - gr.1.1
    let hr := pssSimH f enc y w.2.1 gr.2 (out.1.1, r)
    match lk hr.2.1 (out.1.1, r) with
    | some v => out.1.2 * v.2.1⁻¹
    | none => 1

end PSS

/-! ## Katz–Wang one-bit full-domain hash

The secret key holds a uniformly random bit `b(m)` per message (in KW03, the output of a
PRF). Sign `m`: `(b(m), f⁻¹(H(b(m), m)))`; a signature `(β, σ)` on `m` is valid iff
`f σ = H(β, m)`. -/

section KW

variable {M : Type} [Fintype M] [DecidableEq M]

/-- Katz–Wang queries: `.inl (β, m)` asks `H(β, m)`, `.inr m` asks for a signature. -/
abbrev KWQ (M : Type) := (Bool × M) ⊕ M
/-- Katz–Wang answers: a hash value or a signature. -/
abbrev KWR (G : Type) := G ⊕ (Bool × G)

/-- Katz–Wang EUF-CMA oracle with random oracle `H` and secret bits `b`; state = signed
messages. -/
def kwO (f : G ≃* G) (H : Bool × M → G) (b : M → Bool) : List M → KWQ M → KWR G × List M
  | L, .inl p => (.inl (H p), L)
  | L, .inr m => (.inr (b m, f.symm (H (b m, m))), L ++ [m])

/-- The Katz–Wang forger wins: its output `(m*, β*, σ*)` verifies and `m*` was not signed. -/
def kwWins (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G))
    (w : A.Ω × (Bool × M → G) × (M → Bool)) : Prop :=
  let out := (A.comp w.1).run (kwO f w.2.1 w.2.2) []
  f out.1.2.2 = w.2.1 (out.1.2.1, out.1.1) ∧ out.1.1 ∉ out.2

/-- Katz–Wang EUF-CMA advantage (any number of signing and hash queries), over the forger's
coins, a uniform random oracle `H` and uniform secret bits. -/
noncomputable def advKW (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G)) : ℝ :=
  prob (kwWins f A)

/-- Oracle simulated by the Katz–Wang reduction: `H(β, m) = f(s(β, m))` if `β = c m` and
`y * f(s(β, m))` otherwise; a signing query on `m` gets `(c m, s(c m, m))`. -/
def kwSimO (f : G ≃* G) (y : G) (c : M → Bool) (s : Bool × M → G) :
    List M → KWQ M → KWR G × List M
  | L, .inl p => (.inl (if p.1 = c p.2 then f (s p) else y * f (s p)), L)
  | L, .inr m => (.inr (c m, s (c m, m)), L ++ [m])

/-- **The Katz–Wang reduction.** Coins: the forger's coins, guessed bits `c` and
`s : Bool × M → G`; output `σ* * s(β*, m*)⁻¹`. -/
def kwRed (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G)) : Inv G where
  Ω := A.Ω × (M → Bool) × (Bool × M → G)
  run w y :=
    let out := (A.comp w.1).run (kwSimO f y w.2.1 w.2.2) []
    out.1.2.2 * (w.2.2 (out.1.2.1, out.1.1))⁻¹

end KW

/-! ## FDH and Coron's meta-reduction

FDH: `σ = f⁻¹(H(m))`, unique signatures. A *simple* reduction runs one copy of the forger
straight-line, answering its hash and signing queries from its own state; it never
rewinds the forger. -/

section Coron

variable {M : Type} [Fintype M] [DecidableEq M]

/-- FDH EUF-CMA oracle: `.inl m` asks `H(m)`, `.inr m` asks for `f⁻¹(H(m))` (recorded). -/
def fdhO (f : G ≃* G) (H : M → G) : List M → M ⊕ M → G × List M
  | L, .inl m => (H m, L)
  | L, .inr m => (f.symm (H m), L ++ [m])

/-- The FDH forger wins: `f σ* = H(m*)` and `m*` was not signed. -/
def fdhWins (f : G ≃* G) (A : OAdv (M ⊕ M) G (M × G)) (w : A.Ω × (M → G)) : Prop :=
  let out := (A.comp w.1).run (fdhO f w.2) []
  f out.1.2 = w.2 out.1.1 ∧ out.1.1 ∉ out.2

/-- FDH EUF-CMA advantage for a uniform random oracle `H : M → G`. -/
noncomputable def advFDH (f : G ≃* G) (A : OAdv (M ⊕ M) G (M × G)) : ℝ :=
  prob (fdhWins f A)

/-- The indices other than `i`, in increasing order. -/
def others {q : ℕ} (i : Fin (q + 1)) : List (Fin (q + 1)) :=
  (List.finRange (q + 1)).filter (fun j => decide (j ≠ i))

/-- All signatures `ss` returned for the indices `others i` are valid for the hash values
`hs`. -/
def allValid (f : G ≃* G) {q : ℕ} (hs : List G) (i : Fin (q + 1)) (ss : List G) : Bool :=
  ((others i).zip ss).all (fun p => decide (f p.2 = hs.getD p.1.val 1))

/-- **Coron's ideal forger** for FDH with `q` signing queries on the messages
`msgs 0, …, msgs q`. Coins: an index `i`. It asks `H(msgs j)` for all `j` in order, then
signatures on all `msgs j` with `j ≠ i` in order; if all are valid it outputs the forgery
`(msgs i, f⁻¹(H(msgs i)))` (computed with the trapdoor), otherwise `(msgs i, 1)`. -/
def idealForger (f : G ≃* G) (q : ℕ) (msgs : Fin (q + 1) → M) : OAdv (M ⊕ M) G (M × G) where
  Ω := Fin (q + 1)
  comp i :=
    (queryAll Sum.inl (List.ofFn msgs)).bind fun hs =>
      (queryAll Sum.inr ((others i).map msgs)).bind fun ss =>
        .ret (msgs i, if allValid f hs i ss then f.symm (hs.getD i.val 1) else 1)

/-- A simple (straight-line, non-rewinding) black-box reduction from inverting `f` to
forging FDH: from its coins and the instance `y` it initializes a state, answers each hash
or signing query of the forger from its state, and finally maps the forger's output to a
candidate preimage of `y`. -/
structure SimpleRed (G M : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  S : Type
  init : Ω → G → S
  ans : S → M ⊕ M → G × S
  out : S → M × G → G

attribute [instance] SimpleRed.fintypeΩ SimpleRed.nonemptyΩ

/-- Success probability of the simple reduction `R` run with forger `A`, on `y = f x` for
uniform `x`: `Pr[R^A(f x) = x]`. -/
noncomputable def succRed (f : G ≃* G) (R : SimpleRed G M) (A : OAdv (M ⊕ M) G (M × G)) :
    ℝ :=
  prob (fun w : R.Ω × A.Ω × G =>
    let o := (A.comp w.2.1).run R.ans (R.init w.1 (f w.2.2))
    R.out o.2 o.1 = w.2.2)

/-- **Coron's meta-reduction.** Coins: `R`'s coins and an index `i`. It runs `R` on `y`
through the ideal forger's hash phase (state `s₀`); then, rewinding `R` to `s₀`, it runs the
signing phase that excludes `j` for each `j ≠ i` and takes the first valid signature on
`msgs i` found there; finally it runs the signing phase excluding `i` from `s₀` and hands
`R` the forgery on `msgs i` exactly as the ideal forger would, using the signature found
in place of `f⁻¹(H(msgs i))`. Only `f` (never `f.symm`) is used. -/
def metaRed (f : G ≃* G) (q : ℕ) (msgs : Fin (q + 1) → M) (R : SimpleRed G M) : Inv G where
  Ω := R.Ω × Fin (q + 1)
  run w y :=
    let h0 := (queryAll Sum.inl (List.ofFn msgs)).run R.ans (R.init w.1 y)
    let hs := h0.1
    let i := w.2
    let cand : Option G := (others i).findSome? fun j =>
      (((others j).zip ((queryAll Sum.inr ((others j).map msgs)).run R.ans h0.2).1).find?
        (fun p => decide (p.1 = i ∧ f p.2 = hs.getD i.val 1))).map Prod.snd
    let s1 := (queryAll Sum.inr ((others i).map msgs)).run R.ans h0.2
    R.out s1.2 (msgs i, if allValid f hs i s1.1 then cand.getD 1 else 1)

end Coron

end CityPSS


