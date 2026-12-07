-- Prove2me | Definitions.hex_60.hex_c0.Def_CityLMW
-- name    : CityLMW
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T22:30:09.764806+00:00
-- url     : https://prove2.me/theorems/60c09f42-559f-513b-82b9-10d3b599ff03
-- title:
--   ASHE, DEPIR, polynomial preprocessing and the BV scheme (Lin–Mook–Wichs)
-- statement:
--   Shared model for Lin–Mook–Wichs DEPIR from Ring LWE. All probabilities are over uniform coins from finite types; adversaries are arbitrary functions of their finite coins.
--
--   **Polynomials over $\mathbb F_d$.** $\mathrm{IndivDegLT}\,d\,f$: every variable has degree $<d$ in $f$. $\mathrm{interp}(y)=\sum_{x\in\mathbb F_d^m} y(x)\prod_j\bigl(1-(X_j-x_j)^{d-1}\bigr)$. $\mathrm{digits}(d,m,i)$ are the $m$ base-$d$ digits of $i$, least significant first, and $f_{\mathrm{DB}}=\mathrm{toPoly}(d,m,\mathrm{DB})$ interpolates $x\mapsto\mathrm{DB}[i]$ if $x=\mathrm{digits}(i)$ for some $i<N$, else $0$.
--
--   **ASHE** (Definition 3.1, fixed parameters). Ciphertexts in a commutative ring $R$; $\mathsf{gen}:\mathsf{KC}\to K$, $\mathsf{enc}:K\times\mathbb Z_d\times\mathsf{EC}\to R$, $\mathsf{dec}$, and a coefficient map $\mathsf{lift}:\mathbb Z_d\to R$; $\bar f=\mathrm{liftPoly}(\mathsf{lift},f)$ lifts every coefficient. $E.\mathrm{Correct}(D,T)$: for every key, plaintexts, coins and every $f$ with at most $T$ terms and total degree $<D$, $\mathsf{dec}(s,\bar f(\mathrm{ct}_1,\dots,\mathrm{ct}_m))=f(\mu_1,\dots,\mu_m)$. $\mathrm{advCPA}(E,k,A)$: $A$ picks two vectors in $\mathbb Z_d^k$ and sees their encryptions under one fresh key.
--
--   **Preprocessing** ($\mathrm{PolyPrep}$, interface of Theorem 2.1): a table of $S$ cells built from $f$; evaluation at $x$ reads only the cells $\mathsf{probes}(x)$ and reconstructs the value. $\mathrm{Correct}\,d$: correct for every $f$ of individual degree $<d$.
--
--   **DEPIR** (Definition 4.1): deterministic $\mathsf{prep}$, randomized $\mathsf{query}$ (query and decoding key), $\mathsf{resp}$, $\mathsf{dec}$. $\mathrm{advDEPIR}$: one query on $i_0$ or $i_1$, chosen by the adversary; $\mathrm{advMulti}(P,k,A)$: $k$ adaptive queries.
--
--   **Construction and fixed reductions.** $\mathrm{depirOfASHE}$ is Algorithm 4.3; $\mathsf{depirRed}$ maps a DEPIR adversary to an ASHE adversary on the digit vectors; $\mathsf{hybRed}$ is the hybrid reduction from $k$ queries to one (position $j$ is the challenge, earlier queries use $i_1$, later use $i_0$, simulated by the reduction since the scheme is unkeyed).
--
--   **BV** (Section 3.1): $Q=\mathbb Z_q[Z]/(Z^n+1)$, $R=Q[Y]/(Y^D+1)$, $\mathrm{Enc}(s,\mu)=-aY+(as+d\,e+\mu)$, $\mathrm{Dec}$ evaluates the degree-$<D$ representative at $Y=s$ and reduces the centered constant coefficient mod $d$; $\mathrm{normQ}$ is the infinity norm of centered coefficients; $\mathrm{advRLWE}$ is $k$-sample scaled-error Ring LWE; $\mathsf{bvRed}(A,c)$ turns samples $(a_i,b_i)$ into $-a_iY+(b_i+\mu_{c,i})$.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Sections 2–4

import Mathlib

/-!
# Doubly efficient PIR from algebraic somewhat homomorphic encryption (Lin–Mook–Wichs)

Definitions for W.-K. Lin, E. Mook, D. Wichs, *Doubly Efficient Private Information Retrieval
and Fully Homomorphic RAM Computation from Ring LWE*, STOC 2023, eprint 2022/1703.

* Polynomials over `ZMod d` of individual degree `< d` (`IndivDegLT`), the interpolation
  polynomial `interp` (Lemma 2.2), base-`d` digits `digits`, and the database polynomial
  `toPoly` (Claim 4.2.1).
* Algebraic somewhat homomorphic encryption `ASHE` (Definition 3.1): plaintexts `ZMod d`,
  ciphertexts in a commutative ring `R`, a coefficient lift `lift : ZMod d → R`; correctness
  `ASHE.Correct D T` for polynomials with at most `T` terms and total degree `< D`, and a
  `k`-message IND-CPA game `advCPA`.
* Polynomial evaluation with preprocessing `PolyPrep` (the interface of Theorem 2.1): a table
  of `S` cells, and an evaluator that reads the cells `probes x` and reconstructs `f(x)`.
* Unkeyed DEPIR `DEPIR N` (Definition 4.1), its correctness, its one-query security game
  `advDEPIR`, and an adaptive `k`-query game `advMulti`.
* The construction `depirOfASHE` (Algorithm 4.3) and the fixed black-box reductions
  `depirRed` (DEPIR adversary to ASHE adversary) and `hybRed` (`k` queries to one query).
* The Brakerski–Vaikuntanathan scheme `bv` over `Q = ZMod q[Z]/(Z^n+1)` and
  `R = Q[Y]/(Y^D+1)` (Section 3.1), the infinity norm `normQ`, the scaled-error RingLWE game
  `advRLWE`, and the fixed reduction `bvRed`.

All randomness is uniform over finite types; adversaries are arbitrary functions of finite coins.
-/

namespace CityLMW

open MvPolynomial

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Polynomials over `𝔽_d` -/

/-- `f` has degree `< d` in every variable. -/
def IndivDegLT {σ R : Type*} [CommSemiring R] (d : ℕ) (f : MvPolynomial σ R) : Prop :=
  ∀ i, f.degreeOf i < d

/-- The interpolation polynomial of `y : 𝔽_d^m → 𝔽_d`:
`∑_x y(x) ∏_j (1 - (X_j - x_j)^(d-1))`. -/
noncomputable def interp {d m : ℕ} [NeZero d] (y : (Fin m → ZMod d) → ZMod d) :
    MvPolynomial (Fin m) (ZMod d) :=
  ∑ x : Fin m → ZMod d, C (y x) * ∏ j : Fin m, (1 - (X j - C (x j)) ^ (d - 1))

/-- The `m` base-`d` digits of `i`, least significant first: `i = ∑_j digit_j d^j`. -/
def digits (d m i : ℕ) : Fin m → ZMod d :=
  fun j => (((i / d ^ (j : ℕ)) % d : ℕ) : ZMod d)

/-- A bit as an element of `ZMod d`. -/
def bit {d : ℕ} (b : Bool) : ZMod d := if b then 1 else 0

/-- The database polynomial `f_DB` of Claim 4.2.1: the interpolation of
`x ↦ DB[i]` if `x = digits(i)` for some `i < N`, and `0` otherwise. -/
noncomputable def toPoly (d m : ℕ) [NeZero d] {N : ℕ} (DB : Fin N → Bool) :
    MvPolynomial (Fin m) (ZMod d) :=
  interp (fun x => ∑ i : Fin N, if digits d m i = x then bit (DB i) else 0)

/-- Coefficient-wise lift of a polynomial over `ZMod d` along an arbitrary map `lift`
(`f̄ = Lift(f)` in Definition 3.1). -/
noncomputable def liftPoly {σ R : Type*} [CommRing R] {d : ℕ} (lift : ZMod d → R)
    (f : MvPolynomial σ (ZMod d)) : MvPolynomial σ R :=
  ∑ s ∈ f.support, monomial s (lift (f.coeff s))

/-! ## Algebraic somewhat homomorphic encryption (Definition 3.1) -/

/-- An ASHE scheme with plaintext space `ZMod d` (for fixed public parameters): ciphertexts in a
commutative ring `R`, key-generation coins `KC`, encryption coins `EC`. -/
structure ASHE (d : ℕ) where
  R : Type
  [ring : CommRing R]
  K : Type
  KC : Type
  EC : Type
  [fintypeKC : Fintype KC]
  [fintypeEC : Fintype EC]
  [nonemptyKC : Nonempty KC]
  [nonemptyEC : Nonempty EC]
  gen : KC → K
  enc : K → ZMod d → EC → R
  dec : K → R → ZMod d
  lift : ZMod d → R

attribute [instance] ASHE.ring ASHE.fintypeKC ASHE.fintypeEC ASHE.nonemptyKC ASHE.nonemptyEC

/-- ASHE correctness for polynomials with at most `T` terms and total degree `< D`: for every
key, all plaintexts and all encryption coins, decrypting `f̄(ct_1,…,ct_m)` gives
`f(μ_1,…,μ_m)`. -/
def ASHE.Correct {d : ℕ} (E : ASHE d) (D T : ℕ) : Prop :=
  ∀ (m : ℕ) (f : MvPolynomial (Fin m) (ZMod d)), f.support.card ≤ T → f.totalDegree < D →
    ∀ (kc : E.KC) (μ : Fin m → ZMod d) (ec : Fin m → E.EC),
      E.dec (E.gen kc) (eval (fun j => E.enc (E.gen kc) (μ j) (ec j)) (liftPoly E.lift f)) =
        eval μ f

/-- A `k`-message IND-CPA adversary against an ASHE scheme with ciphertext ring `R`: from its
coins it picks two plaintext vectors, then guesses from the `k` ciphertexts. -/
structure CPAAdv (d : ℕ) (R : Type) (k : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  choose : Ω → (Fin k → ZMod d) × (Fin k → ZMod d)
  guess : Ω → (Fin k → R) → Bool

attribute [instance] CPAAdv.fintypeΩ

/-- Output of the IND-CPA game with challenge bit `b`: one key, plaintext `i` of vector `μ_b`
encrypted with independent coins `ec i`. -/
def cpaOut {d : ℕ} (E : ASHE d) (k : ℕ) (A : CPAAdv d E.R k) (b : Bool)
    (w : A.Ω × E.KC × (Fin k → E.EC)) : Bool :=
  A.guess w.1 (fun i =>
    E.enc (E.gen w.2.1) ((if b then (A.choose w.1).2 else (A.choose w.1).1) i) (w.2.2 i))

/-- IND-CPA advantage `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. -/
noncomputable def advCPA {d : ℕ} (E : ASHE d) (k : ℕ) (A : CPAAdv d E.R k) : ℝ :=
  |prob (fun w => cpaOut E k A false w = true) - prob (fun w => cpaOut E k A true w = true)|

/-! ## Polynomial evaluation with preprocessing (interface of Theorem 2.1) -/

/-- A preprocessing scheme for `m`-variate polynomials over `R`: `prep f` is a table of `S`
cells; to evaluate at `x` the evaluator reads the cells `probes x` (a list fixed by `x`) and
reconstructs the value with `recon`. -/
structure PolyPrep (R : Type) [CommRing R] (m : ℕ) where
  Cell : Type
  S : ℕ
  prep : MvPolynomial (Fin m) R → Fin S → Cell
  probes : (Fin m → R) → List (Fin S)
  recon : (Fin m → R) → List Cell → R

/-- Evaluation from a table `tab`, reading only the cells `probes x`. -/
def PolyPrep.evalAt {R : Type} [CommRing R] {m : ℕ} (P : PolyPrep R m)
    (tab : Fin P.S → P.Cell) (x : Fin m → R) : R :=
  P.recon x ((P.probes x).map tab)

/-- Correctness for polynomials of individual degree `< d`. -/
def PolyPrep.Correct {R : Type} [CommRing R] {m : ℕ} (P : PolyPrep R m) (d : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin m) R, IndivDegLT d f → ∀ x, P.evalAt (P.prep f) x = eval x f

/-! ## Unkeyed DEPIR (Definition 4.1) -/

/-- An unkeyed DEPIR scheme for `N`-bit databases: deterministic `prep`, randomized `query`
with coins `QC` (outputting the query and a decoding key), deterministic `resp` and `dec`. -/
structure DEPIR (N : ℕ) where
  Mem : Type
  Ct : Type
  Key : Type
  Ans : Type
  QC : Type
  [fintypeQC : Fintype QC]
  [nonemptyQC : Nonempty QC]
  prep : (Fin N → Bool) → Mem
  query : Fin N → QC → Ct × Key
  resp : Mem → Ct → Ans
  dec : Key → Ans → Bool

attribute [instance] DEPIR.fintypeQC DEPIR.nonemptyQC

/-- Perfect correctness: for every database, index and query coins, decoding the response to
the query recovers `DB[i]`. -/
def DEPIR.Correct {N : ℕ} (P : DEPIR N) : Prop :=
  ∀ (DB : Fin N → Bool) (i : Fin N) (qc : P.QC),
    P.dec (P.query i qc).2 (P.resp (P.prep DB) (P.query i qc).1) = DB i

/-- A one-query DEPIR adversary: from its coins it picks indices `(i₀, i₁)`, then guesses from
the query. -/
structure DAdv (N : ℕ) (Ct : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  choose : Ω → Fin N × Fin N
  guess : Ω → Ct → Bool

attribute [instance] DAdv.fintypeΩ

/-- Select `i₀` (`b = false`) or `i₁` (`b = true`). -/
def sel {α : Type*} (b : Bool) (p : α × α) : α := if b then p.2 else p.1

/-- Output of the one-query security game with challenge bit `b`. -/
def dOut {N : ℕ} (P : DEPIR N) (A : DAdv N P.Ct) (b : Bool) (w : A.Ω × P.QC) : Bool :=
  A.guess w.1 (P.query (sel b (A.choose w.1)) w.2).1

/-- One-query DEPIR advantage `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. -/
noncomputable def advDEPIR {N : ℕ} (P : DEPIR N) (A : DAdv N P.Ct) : ℝ :=
  |prob (fun w => dOut P A false w = true) - prob (fun w => dOut P A true w = true)|

/-- An adaptive `k`-query DEPIR adversary: before each query it picks the next index pair from
the queries seen so far; at the end it guesses. -/
structure MAdv (N : ℕ) (Ct : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  next : Ω → List Ct → Fin N × Fin N
  guess : Ω → List Ct → Bool

attribute [instance] MAdv.fintypeΩ

/-- The transcript of the first `t` queries when the query for step `s` and index pair `p` is
`ans s p`. -/
def trans {N : ℕ} {Ct : Type} (A : MAdv N Ct) (ω : A.Ω) (ans : ℕ → Fin N × Fin N → Ct) :
    ℕ → List Ct
  | 0 => []
  | t + 1 => trans A ω ans t ++ [ans t (A.next ω (trans A ω ans t))]

/-- Query coins for step `t` (an arbitrary fixed value once `t ≥ k`; never used). -/
noncomputable def coinAt {N : ℕ} (P : DEPIR N) {k : ℕ} (qc : Fin k → P.QC) (t : ℕ) : P.QC :=
  if h : t < k then qc ⟨t, h⟩ else Classical.arbitrary P.QC

/-- Output of the adaptive `k`-query game with challenge bit `b`: step `t` uses fresh coins
`qc t` and the index `sel b` of the pair chosen at that step. -/
noncomputable def mOut {N : ℕ} (P : DEPIR N) (k : ℕ) (A : MAdv N P.Ct) (b : Bool)
    (w : A.Ω × (Fin k → P.QC)) : Bool :=
  A.guess w.1 (trans A w.1 (fun t p => (P.query (sel b p) (coinAt P w.2 t)).1) k)

/-- Adaptive `k`-query DEPIR advantage. -/
noncomputable def advMulti {N : ℕ} (P : DEPIR N) (k : ℕ) (A : MAdv N P.Ct) : ℝ :=
  |prob (fun w => mOut P k A false w = true) - prob (fun w => mOut P k A true w = true)|

/-- The hybrid reduction from `k` queries to one query. Its coins pick a position `j`, the
adversary's coins and query coins for every step. Steps `t < j` are answered with the index
`i₁`, step `j` is the challenge query, and steps `t > j` are answered with `i₀`; the queries
for `t ≠ j` are generated by the reduction itself (the scheme is unkeyed). -/
noncomputable def hybRed {N : ℕ} (P : DEPIR N) (k : ℕ) (A : MAdv N P.Ct) : DAdv N P.Ct where
  Ω := A.Ω × Fin k × (Fin k → P.QC)
  choose w :=
    A.next w.1 (trans A w.1 (fun t p => (P.query p.2 (coinAt P w.2.2 t)).1) w.2.1)
  guess w c :=
    A.guess w.1 (trans A w.1 (fun t p =>
      if t < (w.2.1 : ℕ) then (P.query p.2 (coinAt P w.2.2 t)).1
      else if t = (w.2.1 : ℕ) then c
      else (P.query p.1 (coinAt P w.2.2 t)).1) k)

/-! ## DEPIR from ASHE (Algorithm 4.3) -/

/-- Algorithm 4.3. `prep` interpolates `f_DB`, lifts it to `R` and preprocesses it; `query`
encrypts the `m` base-`d` digits of `i` under a fresh key; `resp` evaluates `f̄_DB` on the
ciphertexts from the table; `dec` decrypts and outputs `1` iff the plaintext is `1`. -/
noncomputable def depirOfASHE (d m N : ℕ) [NeZero d] (E : ASHE d) (PP : PolyPrep E.R m) :
    DEPIR N where
  Mem := Fin PP.S → PP.Cell
  Ct := Fin m → E.R
  Key := E.K
  Ans := E.R
  QC := E.KC × (Fin m → E.EC)
  prep DB := PP.prep (liftPoly E.lift (toPoly d m DB))
  query i qc := (fun j => E.enc (E.gen qc.1) (digits d m i j) (qc.2 j), E.gen qc.1)
  resp tab ct := PP.evalAt tab ct
  dec s a := decide (E.dec s a = 1)

/-- The reduction from a DEPIR adversary to an `m`-message IND-CPA adversary: the plaintext
vectors are the base-`d` digits of `i₀` and `i₁`, and the guess is passed through. -/
def depirRed (d m N : ℕ) (E : ASHE d) (A : DAdv N (Fin m → E.R)) : CPAAdv d E.R m where
  Ω := A.Ω
  choose ω := (digits d m (A.choose ω).1, digits d m (A.choose ω).2)
  guess := A.guess

/-! ## The Brakerski–Vaikuntanathan ASHE (Section 3.1) -/

/-- `Q = ZMod q[Z]/(Z^n + 1)`. -/
abbrev Q (n q : ℕ) : Type := AdjoinRoot (Polynomial.X ^ n + 1 : Polynomial (ZMod q))

/-- `R = Q[Y]/(Y^D + 1)`. -/
abbrev RR (n q D : ℕ) : Type := AdjoinRoot (Polynomial.X ^ D + 1 : Polynomial (Q n q))

/-- The element of `Q` with coefficient vector `v`. -/
noncomputable def ofVec {n q : ℕ} (v : Fin n → ZMod q) : Q n q :=
  AdjoinRoot.mk _ (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i))

/-- The canonical representative (degree `< n`) of `a ∈ Q`. -/
noncomputable def repQ {n q : ℕ} (a : Q n q) : Polynomial (ZMod q) :=
  Classical.choose (AdjoinRoot.mk_surjective a) %ₘ (Polynomial.X ^ n + 1)

/-- The canonical representative (degree `< D` in `Y`) of `c ∈ R`. -/
noncomputable def repR {n q D : ℕ} (c : RR n q D) : Polynomial (Q n q) :=
  Classical.choose (AdjoinRoot.mk_surjective c) %ₘ (Polynomial.X ^ D + 1)

/-- `‖a‖_∞`: the largest absolute value of a centered coefficient (in `(-q/2, q/2]`) of `a`. -/
noncomputable def normQ {n q : ℕ} (a : Q n q) : ℕ :=
  (Finset.range n).sup (fun i => ((repQ a).coeff i).valMinAbs.natAbs)

/-- Reinterpret `μ ∈ ZMod d` as an element of `ZMod q` via its representative in `(-d/2, d/2]`. -/
def liftZ {d q : ℕ} (μ : ZMod d) : ZMod q := (μ.valMinAbs : ZMod q)

/-- Reinterpret `μ ∈ ZMod d` as a constant of `Q`. -/
noncomputable def liftQ {d n q : ℕ} (μ : ZMod d) : Q n q := AdjoinRoot.of _ (liftZ μ)

/-- The BV scheme with ring dimension `n`, modulus `q`, plaintext modulus `d`, degree bound `D`
and error sampler `χ : Ωχ → Q` (an arbitrary distribution, given as the image of uniform coins).
Keys `s ∈ Q` are uniform; `Enc(s, μ) = -a·Y + (a·s + d·e + μ)` with `a ∈ Q` uniform and
`e = χ(ω)`; `Dec(s, ct)` evaluates the representative of `ct` at `Y = s`, takes the constant
coefficient `h ∈ ZMod q`, and reinterprets its centered representative in `ZMod d`. -/
noncomputable def bv (n q d D : ℕ) [NeZero q] {Ωχ : Type} [Fintype Ωχ] [Nonempty Ωχ] (χ : Ωχ → Q n q) :
    ASHE d where
  R := RR n q D
  K := Q n q
  KC := Fin n → ZMod q
  EC := (Fin n → ZMod q) × Ωχ
  gen := ofVec
  enc s μ c :=
    AdjoinRoot.mk _ (Polynomial.C (ofVec c.1 * s + (d : Q n q) * χ c.2 + liftQ μ) -
      Polynomial.C (ofVec c.1) * Polynomial.X)
  dec s ct := (((repQ (Polynomial.eval s (repR ct))).coeff 0).valMinAbs : ZMod d)
  lift μ := AdjoinRoot.of _ (liftQ μ)

/-- A distinguisher for `k` RingLWE samples. -/
structure RLWEAdv (n q k : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  guess : Ω → (Fin k → Q n q × Q n q) → Bool

attribute [instance] RLWEAdv.fintypeΩ

/-- Scaled-error RingLWE advantage with `k` samples: distinguish `(a_i, a_i·s + d·e_i)` (with
`s, a_i` uniform and `e_i = χ(ω_i)`) from `(a_i, u_i)` with `a_i, u_i` uniform. -/
noncomputable def advRLWE (n q d : ℕ) [NeZero q] {Ωχ : Type} [Fintype Ωχ] (χ : Ωχ → Q n q) (k : ℕ)
    (B : RLWEAdv n q k) : ℝ :=
  |prob (fun w : B.Ω × (Fin n → ZMod q) × (Fin k → (Fin n → ZMod q) × Ωχ) =>
      B.guess w.1 (fun i => (ofVec (w.2.2 i).1,
        ofVec (w.2.2 i).1 * ofVec w.2.1 + (d : Q n q) * χ (w.2.2 i).2)) = true) -
    prob (fun w : B.Ω × (Fin k → (Fin n → ZMod q) × (Fin n → ZMod q)) =>
      B.guess w.1 (fun i => (ofVec (w.2 i).1, ofVec (w.2 i).2)) = true)|

/-- The reduction from IND-CPA against `bv` to RingLWE: on samples `(a_i, b_i)` it runs `A`
on the ciphertexts `-a_i·Y + (b_i + μ_{c,i})` for the fixed bit `c` and outputs `A`'s guess. -/
noncomputable def bvRed (n q d D k : ℕ) (A : CPAAdv d (RR n q D) k) (c : Bool) :
    RLWEAdv n q k where
  Ω := A.Ω
  guess ω smp := A.guess ω (fun i =>
    AdjoinRoot.mk _ (Polynomial.C ((smp i).2 +
        liftQ ((if c then (A.choose ω).2 else (A.choose ω).1) i)) -
      Polynomial.C (smp i).1 * Polynomial.X))

end CityLMW


