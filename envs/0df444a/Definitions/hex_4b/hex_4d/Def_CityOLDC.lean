-- Prove2me | Definitions.hex_4b.hex_4d.Def_CityOLDC
-- name    : CityOLDC
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-05T02:35:21.699777+00:00
-- url     : https://prove2.me/theorems/4b4da795-80e8-5e83-9e7c-828d1615a007
-- title:
--   Oblivious locally decodable codes, permuted Reed–Muller codes, and hidden permutation with noise
-- statement:
--   Shared definitions (namespace `CityOLDC`). All probabilities are uniform over finite types; permutations are truly random.
--
--   - **Oracle computations.** Finite query trees run against a stateful oracle. $\mathrm{cap}(c,\mathrm{ans},r)$ answers at most $c$ queries (and at most the length of the coin vector $r$), the $n$-th answered query using coin $r_n$; further queries get $\mathrm{none}$.
--   - **OLDC** (BIPW17 Def. 3.1). Secret key $k$, encoding $\mathrm{enc}_k:\mathrm{Msg}\to\mathrm{Sym}^{\mathrm{Pos}}$, randomized query $\mathrm{query}_k(i,r)\in\mathrm{Pos}^q$, decoder $\mathrm{dec}_k$. **Correct**: decoding the queried symbols always returns $\mathrm{val}(x,i)$. **Security game** $\mathrm{Adv}^{\mathrm{oldc}}_{S,B}$: the adversary adaptively asks indices and sees query position tuples (at most $B$ in total besides the challenge), outputs $(i_0,i_1)$, gets $\mathrm{query}_k(i_b,\cdot)$, continues, and guesses $b$.
--   - **Curves, Lagrange weights.** $\mathrm{curve}_{a,c}(t)=a+\sum_{j=1}^e c_{\cdot,j}t^j$; $\lambda_l(t)=\prod_{j\ne l}t_j/(t_j-t_l)$, the weights for interpolating at $0$.
--   - **rmOLDC** (BIPW17 Construction 4.1). Key $\pi\in\mathrm{Sym}(F^m)$, message $P$ of total degree $\le d$, $\mathrm{enc}_\pi(P)(p)=P(\pi^{-1}p)$, query $\pi(\mathrm{curve}_{a,c}(t_l))_{l\le D}$ for uniform $c$ and distinct nonzero $t$, decoding $\sum_l\lambda_l(t)y_l$.
--   - **advConj** (BIPW17 Conjecture 4.2): an adaptive oracle adversary distinguishes $\pi(\mathrm{curve}_{v,c}(t_l))_l$ (fresh $c,t$ per query) from fresh uniform tuples. **conjRed** is the fixed reduction from the OLDC game.
--   - **SKE**, vector advantage $\mathrm{advSKE}_{\gamma_0}$ (real symbol vector vs. constant $\gamma_0$ everywhere), **PDEPIR** with passive-server security $\mathrm{advPD}$ (LMW25 Def. 2.1, fixed database and indices; the server sees the preprocessed table and the query positions), **compile$(S,E)$** (encrypt each codeword symbol), and the fixed reductions **skeRed**, **oldcRed**.
--   - **Independence tools.** $\mathrm{IsDist}$, marginals, $t$-wise independence $\mathrm{TWise}$, total variation $d_{TV}$ on $\alpha^k$.
--   - **LDC**, **Smooth$(t)$** (any $\le t$ query coordinates are independent uniform), **advCHR** (CHR17 Thm 1 view: $B$ adaptive queries answered by $(\pi_l(\mathrm{query}(i,r)_l))_l$ with $k$ independent random permutations, vs. $B$ uniform tuples), **rmLDC** (curves through $z$ evaluated at fixed nodes).
--   - **HPN** (CHR17 §5). $\mathrm{hpnSample}$ returns $\pi(\mathrm{curve}_{z,c}(\mathrm{pts}_l))$ on a hidden $r$-set $T$ of rows and uniform noise elsewhere; $\mathrm{advHPN}$ is the static decisional assumption with $L$ samples at uniform public points; $\mathrm{hpnDB}(\pi,\tau,P)(x)=\tau(x,P(\pi^{-1}x))$, $\mathrm{hpnDec}$ interpolates on $T$; $\mathrm{advHPNScheme}$ is adaptive scheme security (database visible); **hpnRed** answers the $\ell$-th query from block $\ell$ of $w$ samples.
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552

import Mathlib

/-!
# Doubly efficient PIR before LWE: permuted Reed–Muller codes (BIPW17, CHR17)

Definitions for the designated-client (secret-key) DEPIR candidates of
* Boyle–Ishai–Pass–Wootters, *Can we access a database both locally and privately?*
  (TCC 2017, eprint 2017/567), "BIPW17": oblivious locally decodable codes (OLDC, Def. 3.1),
  the permuted Reed–Muller candidate (Construction 4.1) and the Permuted Low-Degree
  Polynomials Conjecture 4.2;
* Canetti–Holmgren–Richelson, *Towards doubly efficient private information retrieval*
  (TCC 2017, eprint 2017/568), "CHR17": the bounded-query scheme from a `t`-smooth LDC and
  independent random permutations (§4.2, Def. 5), and the hidden-permutation-with-noise
  (HPN) scheme of §5.1 with the static decisional HPN assumption (Def. 7).

Modelling conventions.
* All randomness is uniform over finite types (`prob`); every random permutation is a
  uniform element of `Equiv.Perm`.
* Adaptive oracle adversaries are finite trees of oracle queries (`OComp`). Oracles with
  per-query coins use a budget: the `n`-th answered query uses coin `r n`; once the budget
  is used up, queries are answered with `none` (`capOracle`).
* Advantages are distinguishing advantages `|Pr[out = 1 | world 0] - Pr[out = 1 | world 1]|`
  (twice the guessing advantage `|Pr[b' = b] - 1/2|` of the papers).
* Computational statements are concrete: each bounds an adversary's advantage by advantages
  of explicit black-box reductions defined in this file, before any scheme or adversary.
* Messages of the Reed–Muller schemes are polynomials of total degree `≤ d` (the papers'
  low-degree interpolation / extension of the database), and indices are points of `Fᵐ`.
-/

namespace CityOLDC

open Finset

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle computations -/

/-- A computation with adaptive access to an oracle with queries `Q` and answers `R`,
returning a value of type `α`. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

namespace OComp

variable {Q R α β : Type}

/-- Sequential composition. -/
def bind : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | .ret a, f => f a
  | .query q k, f => .query q (fun r => bind (k r) f)

/-- Run a computation against a stateful oracle `O`; returns the result and final state. -/
def run {S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => run O (k (O s q).1) (O s q).2

end OComp

/-- An oracle adversary: finite coins `Ω` and, for each coin value, an oracle computation. -/
structure OAdv (Q R α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  comp : Ω → OComp Q R α

attribute [instance] OAdv.fintypeΩ

/-- A budgeted oracle with coins `r : Fin B → ρ`. The state `n` is the number of queries
answered so far. While `n < cap` (and `n < B`), query `x` is answered with
`some (ans x (r n))` and the state becomes `n + 1`; otherwise the answer is `none` and the
state is unchanged. -/
def capOracle {Q ρ R : Type} {B : ℕ} (cap : ℕ) (ans : Q → ρ → R) (r : Fin B → ρ) :
    ℕ → Q → Option R × ℕ :=
  fun n x => if h : n < cap ∧ n < B then (some (ans x (r ⟨n, h.2⟩)), n + 1) else (none, n)

/-- Forward queries while fewer than `cap` have been forwarded (the count starts at `n`);
answer every later query with `none` without forwarding it. Returns the result together
with the final count. -/
def capT {Q R α : Type} (cap : ℕ) : ℕ → OComp Q (Option R) α → OComp Q (Option R) (α × ℕ)
  | n, .ret a => .ret (a, n)
  | n, .query x k =>
    if n < cap then .query x (fun y => capT cap (n + 1) (k y)) else capT cap n (k none)

/-- Ask the queries `js 0, …, js (n-1)` in order and return the answers. -/
def queryAll {Q R : Type} : (n : ℕ) → (Fin n → Q) → OComp Q R (Fin n → R)
  | 0, _ => .ret Fin.elim0
  | n + 1, js =>
    .query (js 0) fun a => (queryAll n (fun i => js i.succ)).bind fun rest => .ret (Fin.cons a rest)

/-! ## Oblivious LDCs (BIPW17 Definition 3.1) -/

/-- An oblivious locally decodable code (BIPW17 Def. 3.1), generalized to arbitrary message,
index, position and symbol types. A secret key `k : K` (sampled uniformly; any encoder
randomness is part of the key) encodes a message `x` as the codeword `enc k x : Pos → Sym`.
To decode index `i` with coins `r : ρ`, the client reads the `q` positions `query k i r` and
applies `dec k i r` to the symbols read; it should obtain `val x i`. -/
structure OLDC where
  K : Type
  Msg : Type
  Idx : Type
  Pos : Type
  Sym : Type
  Val : Type
  ρ : Type
  q : ℕ
  [fintypeK : Fintype K]
  [fintypeρ : Fintype ρ]
  [fintypePos : Fintype Pos]
  [decEqPos : DecidableEq Pos]
  [nonemptyPos : Nonempty Pos]
  val : Msg → Idx → Val
  enc : K → Msg → Pos → Sym
  query : K → Idx → ρ → Fin q → Pos
  dec : K → Idx → ρ → (Fin q → Sym) → Val

attribute [instance] OLDC.fintypeK OLDC.fintypeρ OLDC.fintypePos OLDC.decEqPos
  OLDC.nonemptyPos

/-- Perfect correctness of an OLDC: decoding always returns the requested value. -/
def OLDC.Correct (S : OLDC) : Prop :=
  ∀ (k : S.K) (x : S.Msg) (i : S.Idx) (r : S.ρ),
    S.dec k i r (fun l => S.enc k x (S.query k i r l)) = S.val x i

/-- An OLDC adversary (BIPW17 Def. 3.1, security game): with oracle access to the query
sampler `Q_sk`, it outputs a challenge pair `(i₀, i₁)` and a continuation, which receives
the challenge query `I*` and keeps oracle access. -/
structure OLDCAdv (I P : Type) (q : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → OComp I (Option (Fin q → P))
    (I × I × ((Fin q → P) → OComp I (Option (Fin q → P)) Bool))

attribute [instance] OLDCAdv.fintypeΩ

/-- The OLDC security game with challenge bit `b` and oracle budget `B`. The `n`-th call to
the query sampler (oracle queries and the challenge alike) uses coin `r n`, where
`r : Fin (B + 1) → ρ` is uniform. The first phase gets at most `B` oracle answers; the
challenge is always answered; the whole game answers at most `B` oracle queries. -/
def oldcGame (S : OLDC) (B : ℕ) (A : OLDCAdv S.Idx S.Pos S.q) (b : Bool)
    (w : A.Ω × S.K × (Fin (B + 1) → S.ρ)) : Bool :=
  let p := (A.run w.1).run (capOracle B (S.query w.2.1) w.2.2) 0
  let n := min p.2 B
  let I := S.query w.2.1 (if b then p.1.2.1 else p.1.1)
    (w.2.2 ⟨n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  ((p.1.2.2 I).run (capOracle (B + 1) (S.query w.2.1) w.2.2) (n + 1)).1

/-- OLDC advantage of `A` with oracle budget `B`. -/
noncomputable def advOLDC (S : OLDC) (B : ℕ) (A : OLDCAdv S.Idx S.Pos S.q) : ℝ :=
  |prob (fun w : A.Ω × S.K × (Fin (B + 1) → S.ρ) => oldcGame S B A false w = true) -
    prob (fun w : A.Ω × S.K × (Fin (B + 1) → S.ρ) => oldcGame S B A true w = true)|

/-! ## Polynomial curves and Lagrange decoding -/

section Curves

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The degree-`≤ e` curve `t ↦ a + ∑_{j=1}^{e} c_j tʲ` in `Fᵐ` through `a` (at `t = 0`),
with coefficient vectors `c h j` (coordinate `h`, degree `j + 1`). -/
def curve {m e : ℕ} (a : Fin m → F) (c : Fin m → Fin e → F) (t : F) : Fin m → F :=
  fun h => a h + ∑ j : Fin e, c h j * t ^ ((j : ℕ) + 1)

/-- Lagrange coefficient of node `t l` for interpolation at `0`:
`∏_{j ≠ l} t j / (t j - t l)`. -/
def lagrange0 {D : ℕ} (t : Fin (D + 1) → F) (l : Fin (D + 1)) : F :=
  ∏ j ∈ univ.erase l, t j / (t j - t l)

/-- Sequences of `D + 1` distinct nonzero field elements. -/
def DistinctNZ (D : ℕ) : Type :=
  {t : Fin (D + 1) → F // Function.Injective t ∧ ∀ l, t l ≠ 0}

noncomputable instance (D : ℕ) : Fintype (DistinctNZ F D) := by
  classical
  unfold DistinctNZ
  infer_instance

end Curves

/-! ## The permuted Reed–Muller OLDC (BIPW17 Construction 4.1) and Conjecture 4.2 -/

section BIPW

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Query coins of Construction 4.1: the curve coefficients and `D + 1` distinct nonzero
parameters `t₀, …, t_D` (`D = dλ` in BIPW17). -/
abbrev RMCoins (m e D : ℕ) : Type := (Fin m → Fin e → F) × DistinctNZ F D

/-- **BIPW17 Construction 4.1.** The key is a uniform permutation `π` of `Fᵐ`; a polynomial
`P` of total degree `≤ d` is encoded as `X[π a] = P(a)`; to decode `P(a)` the client picks a
uniform degree-`≤ e` curve through `a` and `D + 1` distinct nonzero parameters `tₗ`, reads
positions `π(curve(tₗ))`, and outputs `∑ₗ cₗ Xₗ` with the Lagrange coefficients for
interpolation at `0`. -/
noncomputable abbrev rmOLDC (m d e D : ℕ) : OLDC where
  K := Equiv.Perm (Fin m → F)
  Msg := {P : MvPolynomial (Fin m) F // P.totalDegree ≤ d}
  Idx := Fin m → F
  Pos := Fin m → F
  Sym := F
  Val := F
  ρ := RMCoins F m e D
  q := D + 1
  val P a := MvPolynomial.eval a P.1
  enc π P p := MvPolynomial.eval (π.symm p) P.1
  query π a r l := π (curve F a r.1 (r.2.1 l))
  dec _ _ r ys := ∑ l, lagrange0 F r.2.1 l * ys l

/-- `Samp₀(π, v)` of Conjecture 4.2: `D + 1` points of a uniform degree-`≤ e` curve through
`v` at distinct nonzero parameters, each mapped by `π`. -/
def samp0 {m e D : ℕ} (π : Equiv.Perm (Fin m → F)) (v : Fin m → F) (r : RMCoins F m e D) :
    Fin (D + 1) → Fin m → F :=
  fun l => π (curve F v r.1 (r.2.1 l))

/-- Advantage against the **Permuted Low-Degree Polynomials Conjecture 4.2** (BIPW17), with
oracle budget `B`: the adversary adaptively queries points `v` and receives `Samp₀(π, v)`
for a uniform permutation `π` of `Fᵐ` (world 0) or `D + 1` independent uniform points of
`Fᵐ` (world 1, `Samp₁`). -/
noncomputable def advConj (m e D B : ℕ)
    (A : OAdv (Fin m → F) (Option (Fin (D + 1) → Fin m → F)) Bool) : ℝ :=
  |prob (fun w : A.Ω × Equiv.Perm (Fin m → F) × (Fin B → RMCoins F m e D) =>
      ((A.comp w.1).run (capOracle B (samp0 F w.2.1) w.2.2) 0).1 = true) -
    prob (fun w : A.Ω × (Fin B → Fin (D + 1) → Fin m → F) =>
      ((A.comp w.1).run
        (capOracle B (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2) 0).1 = true)|

/-- The reduction of BIPW17 Proposition 4.3 for challenge index `c`: run the OLDC
adversary, forwarding its first-phase queries (at most `B`) to the `Samp` oracle; when it
outputs `(i₀, i₁)`, query the oracle at `i_c` and hand the answer over as the challenge;
then forward all further queries. -/
def conjRed (m D B : ℕ) (c : Bool) (A : OLDCAdv (Fin m → F) (Fin m → F) (D + 1)) :
    OAdv (Fin m → F) (Option (Fin (D + 1) → Fin m → F)) Bool where
  Ω := A.Ω
  comp ω := (capT B 0 (A.run ω)).bind fun p =>
    .query (if c then p.1.2.1 else p.1.1) fun ans =>
      match ans with
      | some I => p.1.2.2 I
      | none => .ret false

end BIPW

/-! ## Passive-server secret-key DEPIR (LMW25 Def. 2.1 and 4.2) from OLDC and encryption -/

/-- A symmetric encryption scheme for symbols `Γ`, with keys `Ke`, encryption coins `ρe`
and ciphertexts `C`. -/
structure SKE (Γ : Type) where
  Ke : Type
  ρe : Type
  C : Type
  [fintypeKe : Fintype Ke]
  [fintypeρe : Fintype ρe]
  enc : Ke → Γ → ρe → C
  dec : Ke → C → Γ

attribute [instance] SKE.fintypeKe SKE.fintypeρe

/-- Perfect correctness of an encryption scheme. -/
def SKE.Correct {Γ : Type} (E : SKE Γ) : Prop :=
  ∀ (k : E.Ke) (γ : Γ) (r : E.ρe), E.dec k (E.enc k γ r) = γ

/-- An adversary against encryption of a vector of symbols indexed by `P`: it picks the
vector `msgs ω` and guesses from the ciphertext vector. -/
structure SKEAdv (P Γ C : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  msgs : Ω → P → Γ
  guess : Ω → (P → C) → Bool

attribute [instance] SKEAdv.fintypeΩ

/-- Vector indistinguishability advantage: encryptions (one key, independent coins per
entry) of the chosen vector versus of the constant vector `γ₀`. -/
noncomputable def advSKE {Γ : Type} (E : SKE Γ) (γ₀ : Γ) {P : Type} [Fintype P]
    [DecidableEq P] (A : SKEAdv P Γ E.C) : ℝ :=
  |prob (fun w : A.Ω × E.Ke × (P → E.ρe) =>
      A.guess w.1 (fun p => E.enc w.2.1 (A.msgs w.1 p) (w.2.2 p)) = true) -
    prob (fun w : A.Ω × E.Ke × (P → E.ρe) =>
      A.guess w.1 (fun p => E.enc w.2.1 γ₀ (w.2.2 p)) = true)|

/-- A two-round passive-server SK-DEPIR (LMW25 Def. 2.1 and 4.2): uniform key `k`,
preprocessing `prep k x ρP : Pos → Sym` of the database `x`; to read index `i` with coins
`r`, the client sends the positions `query k i r`, the server returns the symbols stored
there, and the client outputs `dec k i r` of them. -/
structure PDEPIR where
  K : Type
  Msg : Type
  Idx : Type
  Pos : Type
  Sym : Type
  Val : Type
  ρP : Type
  ρ : Type
  q : ℕ
  [fintypeK : Fintype K]
  [fintypeρP : Fintype ρP]
  [fintypeρ : Fintype ρ]
  val : Msg → Idx → Val
  prep : K → Msg → ρP → Pos → Sym
  query : K → Idx → ρ → Fin q → Pos
  dec : K → Idx → ρ → (Fin q → Sym) → Val

attribute [instance] PDEPIR.fintypeK PDEPIR.fintypeρP PDEPIR.fintypeρ

/-- Perfect correctness of a passive-server SK-DEPIR. -/
def PDEPIR.Correct (S : PDEPIR) : Prop :=
  ∀ (k : S.K) (x : S.Msg) (rp : S.ρP) (i : S.Idx) (r : S.ρ),
    S.dec k i r (fun l => S.prep k x rp (S.query k i r l)) = S.val x i

/-- A distinguisher in the LMW25 security game for `L` non-challenge queries: it sees the
preprocessed database, the positions of the `L` queries and of the challenge query. (For a
passive server the server's answers are determined by these.) -/
structure PDist (Pos Sym : Type) (q L : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  guess : Ω → (Pos → Sym) → (Fin L → Fin q → Pos) → (Fin q → Pos) → Bool

attribute [instance] PDist.fintypeΩ

/-- LMW25 Def. 2.1 security advantage for a fixed database `x`, fixed non-challenge indices
`js` and challenge pair `(i₀, i₁)`; every query uses fresh uniform coins. -/
noncomputable def advPD (S : PDEPIR) {L : ℕ} (x : S.Msg) (js : Fin L → S.Idx) (i₀ i₁ : S.Idx)
    (A : PDist S.Pos S.Sym S.q L) : ℝ :=
  |prob (fun w : A.Ω × S.K × S.ρP × (Fin L → S.ρ) × S.ρ =>
      A.guess w.1 (S.prep w.2.1 x w.2.2.1) (fun l => S.query w.2.1 (js l) (w.2.2.2.1 l))
        (S.query w.2.1 i₀ w.2.2.2.2) = true) -
    prob (fun w : A.Ω × S.K × S.ρP × (Fin L → S.ρ) × S.ρ =>
      A.guess w.1 (S.prep w.2.1 x w.2.2.1) (fun l => S.query w.2.1 (js l) (w.2.2.2.1 l))
        (S.query w.2.1 i₁ w.2.2.2.2) = true)|

/-- OLDC with encrypted codeword symbols as a passive-server SK-DEPIR: the server stores the
symbol-wise encryption of the codeword; the client queries as in the OLDC, decrypts the
symbols read and decodes. -/
abbrev compile (S : OLDC) (E : SKE S.Sym) : PDEPIR where
  K := S.K × E.Ke
  Msg := S.Msg
  Idx := S.Idx
  Pos := S.Pos
  Sym := E.C
  Val := S.Val
  ρP := S.Pos → E.ρe
  ρ := S.ρ
  q := S.q
  val := S.val
  prep k x rp p := E.enc k.2 (S.enc k.1 x p) (rp p)
  query k i r := S.query k.1 i r
  dec k i r cs := S.dec k.1 i r (fun l => E.dec k.2 (cs l))

/-- Encryption reduction for challenge index `i`: sample the OLDC key and query coins, ask
for encryptions of the codeword, and run the distinguisher on real queries. -/
def skeRed (S : OLDC) (E : SKE S.Sym) {L : ℕ} (x : S.Msg) (js : Fin L → S.Idx) (i : S.Idx)
    (A : PDist S.Pos E.C S.q L) : SKEAdv S.Pos S.Sym E.C where
  Ω := A.Ω × S.K × (Fin L → S.ρ) × S.ρ
  msgs w p := S.enc w.2.1 x p
  guess w cs := A.guess w.1 cs (fun l => S.query w.2.1 (js l) (w.2.2.1 l))
    (S.query w.2.1 i w.2.2.2)

/-- OLDC reduction: encrypt the constant vector `γ₀` under an own key as the database, ask
the query oracle for the indices `js`, output the challenge pair `(i₀, i₁)` and run the
distinguisher on the challenge. -/
noncomputable def oldcRed (S : OLDC) (E : SKE S.Sym) (γ₀ : S.Sym) {L : ℕ} (js : Fin L → S.Idx)
    (i₀ i₁ : S.Idx) (A : PDist S.Pos E.C S.q L) : OLDCAdv S.Idx S.Pos S.q where
  Ω := A.Ω × E.Ke × (S.Pos → E.ρe)
  run w := (queryAll L js).bind fun ans => .ret (i₀, i₁, fun I =>
    .ret (A.guess w.1 (fun p => E.enc w.2.1 γ₀ (w.2.2 p))
      (fun l => (ans l).getD (fun _ => Classical.arbitrary S.Pos)) I))

/-! ## Statistical tools of CHR17 §4.2.1 -/

section Independence

variable {k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- A probability distribution on `Fin k → α`, given by its weights. -/
def IsDist (μ : (Fin k → α) → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Marginal probability that coordinate `i` equals `a`. -/
def marg (μ : (Fin k → α) → ℝ) (i : Fin k) (a : α) : ℝ :=
  ∑ x ∈ univ.filter (fun x => x i = a), μ x

/-- `t`-wise independence: every set of at most `t` coordinates is independent. -/
def TWise (μ : (Fin k → α) → ℝ) (t : ℕ) : Prop :=
  ∀ S : Finset (Fin k), S.card ≤ t → ∀ z : Fin k → α,
    ∑ x ∈ univ.filter (fun x => ∀ i ∈ S, x i = z i), μ x = ∏ i ∈ S, marg μ i (z i)

/-- Total variation distance. -/
noncomputable def dTV (μ ν : (Fin k → α) → ℝ) : ℝ := (1 / 2) * ∑ x, |μ x - ν x|

end Independence

/-! ## The CHR17 bounded-query scheme (§4.2) -/

/-- A locally decodable code in the sense of CHR17 Def. 5 (no error correction,
non-adaptive queries): deterministic encoding `enc x : Pos → Sym`; to decode index `i` with
coins `r`, read the `k` positions `query i r` and apply `dec i r`. -/
structure LDC where
  Msg : Type
  Idx : Type
  Pos : Type
  Sym : Type
  Val : Type
  ρ : Type
  k : ℕ
  [fintypePos : Fintype Pos]
  [decEqPos : DecidableEq Pos]
  [fintypeρ : Fintype ρ]
  val : Msg → Idx → Val
  enc : Msg → Pos → Sym
  query : Idx → ρ → Fin k → Pos
  dec : Idx → ρ → (Fin k → Sym) → Val

attribute [instance] LDC.fintypePos LDC.decEqPos LDC.fintypeρ

/-- Perfect correctness of an LDC. -/
def LDC.Correct (L : LDC) : Prop :=
  ∀ (x : L.Msg) (i : L.Idx) (r : L.ρ), L.dec i r (fun l => L.enc x (L.query i r l)) = L.val x i

/-- `t`-smoothness (CHR17 Def. 5): for every index, any at most `t` of the queried
positions are independent and uniform over `Pos`. -/
def LDC.Smooth (L : LDC) (t : ℕ) : Prop :=
  ∀ (i : L.Idx) (S : Finset (Fin L.k)), S.card ≤ t → ∀ v : Fin L.k → L.Pos,
    prob (fun r : L.ρ => ∀ l ∈ S, L.query i r l = v l) = ((Fintype.card L.Pos : ℝ)⁻¹) ^ S.card

/-- The view of an adaptive adversary in the CHR17 §4.2 scheme with query budget `B`: the
key is `k` independent uniform permutations `πₗ` of `Pos`; query `i` with coins `r` is
answered with the permuted positions `(πₗ (query i r l))ₗ`. (The stored database is
`Encₗ ∘ πₗ⁻¹` with encrypted entries, so the adversary sees only the queries.) -/
def chrReal (L : LDC) (B : ℕ) (A : OAdv L.Idx (Option (Fin L.k → L.Pos)) Bool)
    (w : A.Ω × (Fin L.k → Equiv.Perm L.Pos) × (Fin B → L.ρ)) : Bool :=
  ((A.comp w.1).run (capOracle B (fun i r l => w.2.1 l (L.query i r l)) w.2.2) 0).1

/-- The simulated view: every answered query is a fresh uniform tuple of positions. -/
def chrSim (L : LDC) (B : ℕ) (A : OAdv L.Idx (Option (Fin L.k → L.Pos)) Bool)
    (w : A.Ω × (Fin B → Fin L.k → L.Pos)) : Bool :=
  ((A.comp w.1).run (capOracle B (fun (_ : L.Idx) (u : Fin L.k → L.Pos) => u) w.2) 0).1

/-- Distinguishing advantage between the real queries and the simulation. -/
noncomputable def advCHR (L : LDC) (B : ℕ) (A : OAdv L.Idx (Option (Fin L.k → L.Pos)) Bool) :
    ℝ :=
  |prob (fun w : A.Ω × (Fin L.k → Equiv.Perm L.Pos) × (Fin B → L.ρ) => chrReal L B A w = true) -
    prob (fun w : A.Ω × (Fin B → Fin L.k → L.Pos) => chrSim L B A w = true)|

section RMLDC

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The Reed–Muller LDC of CHR17 §4.2: a polynomial `P` of total degree `≤ d` is encoded by
its evaluation table on `Fᵐ`; to decode `P(z)`, pick a uniform degree-`≤ t` curve `φ` with
`φ(0) = z`, read `φ` at the fixed nodes `pts l`, and interpolate at `0`. -/
noncomputable abbrev rmLDC (m d t D : ℕ) (pts : Fin (D + 1) → F) : LDC where
  Msg := {P : MvPolynomial (Fin m) F // P.totalDegree ≤ d}
  Idx := Fin m → F
  Pos := Fin m → F
  Sym := F
  Val := F
  ρ := Fin m → Fin t → F
  k := D + 1
  val P z := MvPolynomial.eval z P.1
  enc P p := MvPolynomial.eval p P.1
  query z c l := curve F z c (pts l)
  dec _ _ ys := ∑ l, lagrange0 F pts l * ys l

end RMLDC

/-! ## The CHR17 HPN scheme (§5.1) and static decisional HPN (Def. 7) -/

section HPN

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Coins of one HPN sample: curve coefficients and the noise points. -/
abbrev HPNCoins (m e k : ℕ) : Type := (Fin m → Fin e → F) × (Fin k → Fin m → F)

/-- A sample of the HPN distribution `D(π, z, T)` (CHR17 Def. 6): coordinate `l ∈ T` is
`π(φ(pts l))` for a uniform degree-`≤ e` curve `φ` with `φ(0) = z`; every other coordinate is
a uniform point (noise). -/
def hpnSample {m e k : ℕ} (pts : Fin k → F) (π : Equiv.Perm (Fin m → F)) (T : Finset (Fin k))
    (z : Fin m → F) (c : HPNCoins F m e k) : Fin k → Fin m → F :=
  fun l => if l ∈ T then π (curve F z c.1 (pts l)) else c.2 l

/-- Subsets of `Fin k` of size `r`. -/
abbrev TSet (k r : ℕ) : Type := {T : Finset (Fin k) // T.card = r}

/-- A distinguisher for `L` static HPN samples `(z_α, y_α)`. -/
structure HPNDist (F : Type) (m k L : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  guess : Ω → (Fin L → (Fin m → F) × (Fin k → Fin m → F)) → Bool

attribute [instance] HPNDist.fintypeΩ

/-- Advantage against **static decisional HPN** (CHR17 Def. 7, averaged form): `L` samples
`(z_α, y_α)` with public uniform `z_α`, and `y_α ← D(π, z_α, T)` for a uniform permutation
`π` of `Fᵐ` and uniform `T` with `|T| = r` (world 0), or uniform `y_α` (world 1). -/
noncomputable def advHPN (m e k r L : ℕ) (pts : Fin k → F) (A : HPNDist F m k L) : ℝ :=
  |prob (fun w : A.Ω × Equiv.Perm (Fin m → F) × TSet k r × (Fin L → Fin m → F) ×
        (Fin L → HPNCoins F m e k) =>
      A.guess w.1 (fun α => (w.2.2.2.1 α,
        hpnSample F pts w.2.1 w.2.2.1.1 (w.2.2.2.1 α) (w.2.2.2.2 α))) = true) -
    prob (fun w : A.Ω × (Fin L → Fin m → F) × (Fin L → Fin k → Fin m → F) =>
      A.guess w.1 (fun α => (w.2.1 α, w.2.2 α)) = true)|

/-- Preprocessed database of the HPN scheme (CHR17 §5.1): row `x` holds
`τ(x, P(π⁻¹ x))` for a permutation `τ` of `Fᵐ × F`. -/
noncomputable def hpnDB {m : ℕ} (π : Equiv.Perm (Fin m → F)) (τ : Equiv.Perm ((Fin m → F) × F))
    (P : MvPolynomial (Fin m) F) : (Fin m → F) → (Fin m → F) × F :=
  fun x => τ (x, MvPolynomial.eval (π.symm x) P)

/-- Decoding of the HPN scheme: for `l ∈ T` recover `αₗ` from `τ⁻¹` of the row read, let `ψ`
be the interpolant of the points `(pts l, αₗ)`, `l ∈ T`, and output `ψ(0)` if `deg ψ ≤ Dd`
(`⊥ = none` otherwise). -/
noncomputable def hpnDec {m k : ℕ} (pts : Fin k → F) (τ : Equiv.Perm ((Fin m → F) × F))
    (T : Finset (Fin k)) (Dd : ℕ) (a : Fin k → (Fin m → F) × F) : Option F :=
  let ψ := Lagrange.interpolate T pts (fun l => (τ.symm (a l)).2)
  if ψ.natDegree ≤ Dd then some (ψ.eval 0) else none

/-- An adversary against the HPN scheme: it sees the preprocessed database (as a function
from rows to entries) and then adaptively queries points `z ∈ Fᵐ`. -/
structure HPNSchemeAdv (F : Type) (m k : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → ((Fin m → F) → (Fin m → F) × F) →
    OComp (Fin m → F) (Option (Fin k → Fin m → F)) Bool

attribute [instance] HPNSchemeAdv.fintypeΩ

/-- Designated-client security advantage of the HPN scheme for the database polynomial `P`
and query budget `q` (CHR17 Def. 2, with the simulator of Claim 5). Real world: uniform
permutations `π` of `Fᵐ` and `τ` of `Fᵐ × F` (the papers' pseudorandom permutations
replaced by random ones), uniform `T` with `|T| = r`, database `hpnDB π τ P`, query `z`
answered by `D(π, z, T)`. Ideal world: database `x ↦ τ(x, 0)`, queries answered by uniform
points. -/
noncomputable def advHPNScheme (m e k r q : ℕ) (pts : Fin k → F) (P : MvPolynomial (Fin m) F)
    (A : HPNSchemeAdv F m k) : ℝ :=
  |prob (fun w : A.Ω × Equiv.Perm (Fin m → F) × Equiv.Perm ((Fin m → F) × F) × TSet k r ×
        (Fin q → HPNCoins F m e k) =>
      ((A.run w.1 (hpnDB F w.2.1 w.2.2.1 P)).run
        (capOracle q (hpnSample F pts w.2.1 w.2.2.2.1.1) w.2.2.2.2) 0).1 = true) -
    prob (fun w : A.Ω × Equiv.Perm ((Fin m → F) × F) × (Fin q → Fin k → Fin m → F) =>
      ((A.run w.1 (fun x => w.2.1 (x, 0))).run
        (capOracle q (fun (_ : Fin m → F) (u : Fin k → Fin m → F) => u) w.2.2) 0).1 = true)|

/-- In block `ℓ` (samples `ℓ w, …, ℓ w + w - 1`), the first sample whose public point is `z`. -/
def blockFind {m k : ℕ} (q w : ℕ) (smp : Fin (q * w) → (Fin m → F) × (Fin k → Fin m → F))
    (ℓ : ℕ) (z : Fin m → F) : Option (Fin k → Fin m → F) :=
  (List.finRange w).findSome? fun j =>
    if h : ℓ * w + j < q * w then
      (if (smp ⟨ℓ * w + j, h⟩).1 = z then some (smp ⟨ℓ * w + j, h⟩).2 else none)
    else none

/-- Run an HPN-scheme adversary on static samples: the `ℓ`-th answered query `z` (`ℓ < q`)
gets the first sample of block `ℓ` with public point `z`; if there is none, abort with
output `false`. Queries beyond the budget `q` are answered with `none`. -/
def runSim {m k : ℕ} (q w : ℕ) (smp : Fin (q * w) → (Fin m → F) × (Fin k → Fin m → F)) :
    OComp (Fin m → F) (Option (Fin k → Fin m → F)) Bool → ℕ → Bool
  | .ret b, _ => b
  | .query z cont, ℓ =>
    if ℓ < q then
      match blockFind F q w smp ℓ z with
      | some y => runSim q w smp (cont (some y)) (ℓ + 1)
      | none => false
    else runSim q w smp (cont none) ℓ

/-- The static-to-adaptive reduction of CHR17 Claim 5, with `q * w` samples: simulate the
database as `x ↦ τ(x, 0)` for an own uniform `τ`, and answer the adversary's queries from
the samples (`runSim`). -/
def hpnRed {m k : ℕ} (q w : ℕ) (A : HPNSchemeAdv F m k) : HPNDist F m k (q * w) where
  Ω := A.Ω × Equiv.Perm ((Fin m → F) × F)
  guess v smp := runSim F q w smp (A.run v.1 (fun x => v.2 (x, 0))) 0

end HPN

end CityOLDC


