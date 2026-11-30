-- Prove2me | Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
-- name    : STOC2027BoolCSP_Approximation_SDPSolver
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:23:13.873808+00:00
-- url     : https://prove2.me/theorems/c2e7be1b-08cf-467d-960c-bfd079f5af95
-- title:
--   Rounded ellipsoid solver for the relaxation (5), equation (32)
-- statement:
--   This definition file specifies, as explicit computable rational arithmetic, the ellipsoid solver behind equation (32) of Section 7.1: the Grötschel–Lovász–Schrijver central-cut ellipsoid method with rounding, specialised to the feasible region $\mathcal F=\{G\in\mathcal A: G\succeq0\}$ of the relaxation (5).
--
--   **Free coordinates.** Every $G\in\mathcal A$ is determined by its free upper-triangular entries: the shared pairs $G_{a,b}$ ($a<b$), the clause diagonals $q_C=G_{z_C,z_C}$, the clause pairs $G_{z_C,z_{C'}}$ ($C<C'$), and the entries $G_{d_i,z_C}$ with $i\notin C$. Writing $y\in K^{\mathrm{Slot}}$ for these $d$ coordinates measured from the interior point $G_0$ of Lemma 7.1, the map
--   $$G(y)=G_0+\Delta(y)$$
--   is an affine bijection from $K^d$ onto $\mathcal A$; in $\Delta(y)$ the prescribed entries are $\Delta_{e,z_C}=y_{q_C}$ and $\Delta_{d_i,z_C}=\sigma_{C,i}\,y_{q_C}$ ($i\in C$), and the shared diagonal is $0$.
--
--   **Separation oracle.** `psdWitness` tests positive semidefiniteness of a symmetric rational matrix by pivoting on the first diagonal entry $a$ with first row $b$ and trailing block $A'$: if $a<0$ it returns $e_0$; if $a=0$ and $b_j\neq0$ it returns $t e_0+e_j$ with $t=-(A'_{jj}+1)/(2b_j)$; if $a=0=b$ it recurses on $A'$; if $a>0$ it recurses on the Schur complement $A'-bb^{\mathsf T}/a$ and lifts a witness $v'$ to $(-b^{\mathsf T}v'/a,\,v')$. A returned vector $v$ has $v^{\mathsf T}Av<0$ and yields the cut direction $a_\ell=v^{\mathsf T}\Delta(e_\ell)v$.
--
--   **Ellipsoids.** An ellipsoid is stored in dual form
--   $$E(c,Q)=\{y:\ (x^{\mathsf T}(y-c))^2\le x^{\mathsf T}Qx\ \text{ for all }x\}.$$
--   A cut by $\{y: a^{\mathsf T}(y-c)\ge0\}$ with $u=Qa$, $\nu=a^{\mathsf T}Qa>0$ uses the central-cut matrix
--   $$Q^*=\frac{d^2}{d^2-1}\Big(Q-\frac{2}{d+1}\,\frac{uu^{\mathsf T}}{\nu}\Big),$$
--   and sets the new center to $\mathrm{round}_p\big(c+u/((d+1)s)\big)$, where $s$ is an integer-square-root approximation of $\sqrt\nu$ with relative error below $2^{-p}$, and the new shape matrix to $\mathrm{round}_p\big((1+2\beta)Q^*\big)$ with $\beta=1/(12d^2)$; here $\mathrm{round}_p(x)=\lfloor 2^px\rfloor/2^p$ entrywise.
--
--   **Iteration.** Starting from $c=0$ (that is, $G_0$), $Q=R_0^2I$ with $R_0^2=4D^2d$ ($D=n+1+M$) and best point $0$, each step either cuts with the separating vector of $G(c)$ when $G(c)\not\succeq0$, or else records $c$ if it improves the objective $f(G(c))=\sum_C w_Cq_C$ and cuts with the objective direction. With $\lambda=1/(2M+4(k+1))$, box half-width $s_0=\lambda/(2Dk)$, ratio $W=R_0^2/((\tau/8)s_0)^2$, the iteration count is
--   $$T=(2d+2)\,d\,\big(\lfloor\log_2\lceil W\rceil\rfloor+1\big),$$
--   and the precision is $p=2T+16+5d$ fractional bits, both polynomial in the instance size and $\log(1/\tau)$. The solver output is
--   $$\mathtt{sdpSolve}(C,\tau)=G(\text{best point after }T\text{ steps}),$$
--   whose entries are $G_0$-entries (denominators dividing $4(k+1)^2$) plus dyadic numbers with denominator $2^p$.
--
--   **Formalization Note.** All objects are computable Lean definitions over $\mathbb Q$ in the namespace `STOC2027BoolCSP.Approximation.SDPSolver`; the coordinate map `gramOf` and the linear part `delta` are stated over an arbitrary field so that real points of $\mathcal F$ can be described by real coordinates.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.1, equation (32), printed p. 13 (citing Grötschel–Lovász–Schrijver 1988, Geometric Algorithms and Combinatorial Optimization, Ch. 3, central-cut ellipsoid method with rounding, and de Klerk–Vallentin 2016, Theorem 1.1)

import Mathlib
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_d5.hex_97.Def_STOC2027BoolCSP_Approximation_InteriorPoint

/-!
# An explicit rational ellipsoid solver for the relaxation (5) (Section 7.1, equation (32))

A computable, dyadic fixed-point specification of the Grötschel–Lovász–Schrijver central-cut
ellipsoid method, specialised to the feasible region `𝓕` of the relaxation (5):

* the affine space `𝒜` is parametrised by free coordinates `y : Slot C → K` around the interior
  point `G₀` of Lemma 7.1 (`gramOf`);
* the separation oracle is an exact rational pivoting test for positive semidefiniteness that
  returns a vector `v` with `vᵀ G v < 0` when `G` is not positive semidefinite (`psdWitness`);
* ellipsoids are kept in the dual form `E(c, Q) = {y | ∀ x, (xᵀ(y - c))² ≤ xᵀ Q x}`; each step
  applies the central-cut update and rounds the center and the shape matrix to `p` fractional bits
  after blowing the shape matrix up by `1 + 2β`, `β = 1/(12 d²)`;
* the iteration count `iters` and the precision `prec` are explicit polynomials in the number of
  free coordinates `d` and in `log (1/τ)`.
-/

namespace STOC2027BoolCSP.Approximation

namespace SDPSolver

open Matrix

/-! ## Generic exact arithmetic -/

/-- Rounding down to `p` fractional binary digits: `⌊x 2^p⌋ / 2^p`. -/
def dyRound (p : ℕ) (x : ℚ) : ℚ := (⌊x * 2 ^ p⌋ : ℚ) / 2 ^ p

/-- A lower approximation of `√x` (for `x > 0`) with relative error below `2^{-m}`:
`⌊2^m √(num · den)⌋ / (2^m den)`, computed with the integer square root. -/
def sqrtLow (m : ℕ) (x : ℚ) : ℚ :=
  (Nat.sqrt (x.num.toNat * x.den * 4 ^ m) : ℚ) / (2 ^ m * x.den)

/-- Exact rational positive-semidefiniteness test by symmetric pivoting on the first diagonal
entry. For a symmetric `A`, the result is `none` iff `A ⪰ 0`; otherwise it is a vector `v` with
`vᵀ A v < 0`. With `a = A₀₀`, `b = (A₀ⱼ)_{j ≥ 1}` and the trailing block `A'`:
* `a < 0`: the first unit vector;
* `a = 0`, `b_j ≠ 0`: the vector `t e₀ + e_j` with `t = -(A'_{jj} + 1)/(2 b_j)` (value `-1`);
* `a = 0`, `b = 0`: recurse on `A'`;
* `a > 0`: recurse on the Schur complement `A' - b bᵀ / a` and lift `v'` to `(-bᵀv'/a, v')`. -/
def psdWitness : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Option (Fin m → ℚ)
  | 0, _ => none
  | m + 1, A =>
    if A 0 0 < 0 then some (Fin.cons 1 0)
    else if A 0 0 = 0 then
      match (List.finRange m).find? (fun j => A 0 j.succ ≠ 0) with
      | some j => some (Fin.cons (-(A j.succ j.succ + 1) / (2 * A 0 j.succ)) (Pi.single j 1))
      | none => (psdWitness m (fun i j => A i.succ j.succ)).map (Fin.cons 0)
    else
      (psdWitness m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)).map
        (fun v => Fin.cons (-(∑ j, A 0 j.succ * v j) / A 0 0) v)

/-- The central-cut shape matrix `Q* = d²/(d²-1) (Q - 2/(d+1) · (Qa)(Qa)ᵀ / (aᵀQa))`. -/
def qStar {σ : Type} [Fintype σ] (Q : Matrix σ σ ℚ) (a : σ → ℚ) : Matrix σ σ ℚ :=
  let d : ℚ := Fintype.card σ
  let u := Q *ᵥ a
  let n := a ⬝ᵥ u
  Matrix.of fun i j => d ^ 2 / (d ^ 2 - 1) * (Q i j - 2 / (d + 1) * (u i * u j) / n)

/-- The rounding slack `β = 1/(12 d²)`. -/
def slack (d : ℕ) : ℚ := 1 / (12 * (d : ℚ) ^ 2)

/-- One rounded central cut of `E(c, Q)` by the half-space `{y | aᵀ(y - c) ≥ 0}`:
new center `round_p(c + Qa/((d+1)s))` with `s ≈ √(aᵀQa)`, new shape
`round_p((1 + 2β) Q*)`. Nothing changes when `aᵀQa ≤ 0`. -/
def cutUpdate {σ : Type} [Fintype σ] (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ) :
    (σ → ℚ) × Matrix σ σ ℚ :=
  let d : ℚ := Fintype.card σ
  let u := Q *ᵥ a
  let n := a ⬝ᵥ u
  if n ≤ 0 then (c, Q) else
    let s := sqrtLow p n
    (fun i => dyRound p (c i + u i / ((d + 1) * s)),
      Matrix.of fun i j => dyRound p ((1 + 2 * slack (Fintype.card σ)) * qStar Q a i j))

/-! ## Free coordinates of the affine space `𝒜` -/

variable {k : ℕ}

/-- The coefficient of `G_{z_C z_C}` prescribed for the shared entry `G_{a, z_C}` (`a = 0` is `e`,
`a = i + 1` is `d_i`): `1` for `e`, `σ_{C,i}` for a literal `i ∈ C`, `0` otherwise. -/
def link (C : ConjInstance k) (c : Fin C.M) (a : Fin (C.n + 1)) : ℚ :=
  if a = 0 then 1 else
    ∑ j : Fin k, if ((C.clause c).vars j).succ = a then sgnQ ((C.clause c).sign j) else 0

/-- Whether the shared entry `G_{a, z_C}` is prescribed by `𝒜` (`a` is `e` or a literal of `C`). -/
def linked (C : ConjInstance k) (c : Fin C.M) (a : Fin (C.n + 1)) : Bool :=
  decide (a = 0) || decide (∃ j : Fin k, ((C.clause c).vars j).succ = a)

/-- The free positions of a matrix in `𝒜` (upper triangle): shared pairs `a < b`, unprescribed
shared–clause entries, and clause pairs `c ≤ c'` (the diagonal `c = c'` carries `q_C`). -/
def slotB (C : ConjInstance k) : Idx C.n C.M × Idx C.n C.M → Bool
  | (Sum.inl a, Sum.inl b) => decide (a < b)
  | (Sum.inl a, Sum.inr c) => !(linked C c a)
  | (Sum.inr _, Sum.inl _) => false
  | (Sum.inr c, Sum.inr c') => decide (c ≤ c')

/-- The free coordinates of `𝒜`. -/
abbrev Slot (C : ConjInstance k) := {p : Idx C.n C.M × Idx C.n C.M // slotB C p = true}

/-- A coordinate vector read at an arbitrary position (zero off the free positions). -/
def yAt {K : Type} [Zero K] {C : ConjInstance k} (y : Slot C → K) (p : Idx C.n C.M × Idx C.n C.M) :
    K :=
  if h : slotB C p = true then y ⟨p, h⟩ else 0

/-- The linear part `Δ(y) ∈ 𝒜 - G₀` determined by the free coordinates `y`. -/
def delta {K : Type} [Field K] (C : ConjInstance k) (y : Slot C → K) :
    Matrix (Idx C.n C.M) (Idx C.n C.M) K
  | Sum.inl a, Sum.inl b =>
      if a < b then yAt y (Sum.inl a, Sum.inl b)
      else if b < a then yAt y (Sum.inl b, Sum.inl a) else 0
  | Sum.inl a, Sum.inr c =>
      if linked C c a then (link C c a : K) * yAt y (Sum.inr c, Sum.inr c)
      else yAt y (Sum.inl a, Sum.inr c)
  | Sum.inr c, Sum.inl a =>
      if linked C c a then (link C c a : K) * yAt y (Sum.inr c, Sum.inr c)
      else yAt y (Sum.inl a, Sum.inr c)
  | Sum.inr c, Sum.inr c' =>
      if c ≤ c' then yAt y (Sum.inr c, Sum.inr c') else yAt y (Sum.inr c', Sum.inr c)

/-- The matrix `G(y) = G₀ + Δ(y)` of `𝒜` with free coordinates `y`. -/
def gramOf {K : Type} [Field K] (C : ConjInstance k) (y : Slot C → K) :
    Matrix (Idx C.n C.M) (Idx C.n C.M) K :=
  fun i j => (G0mat C i j : K) + delta C y i j

/-- The objective `f(G(y)) = Σ_C w_C G(y)_{z_C z_C}` over the rationals. -/
def objQ (C : ConjInstance k) (y : Slot C → ℚ) : ℚ :=
  ∑ c, C.w c * gramOf C y (zIdx c) (zIdx c)

/-- The objective direction: `w_C` on the clause-diagonal coordinate `q_C`, zero elsewhere, so
`f(G(y)) = f(G₀) + Σ_ℓ objVec ℓ · y_ℓ`. -/
def objVec (C : ConjInstance k) (l : Slot C) : ℚ :=
  match l.1 with
  | (Sum.inr c, Sum.inr c') => if c = c' then C.w c else 0
  | _ => 0

/-- The cut direction `a_ℓ = vᵀ Δ(e_ℓ) v` of a separating vector `v`, so that
`vᵀ G(y) v = vᵀ G₀ v + Σ_ℓ a_ℓ y_ℓ`. -/
def cutVec (C : ConjInstance k) (v : Idx C.n C.M → ℚ) (l : Slot C) : ℚ :=
  v ⬝ᵥ delta C (Pi.single l (1 : ℚ)) *ᵥ v

/-- The pivoting test applied to a Gram-type matrix (indices reordered `e, d_1, …, d_n, z_1, …`). -/
def gramWitness (C : ConjInstance k) (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ) :
    Option (Idx C.n C.M → ℚ) :=
  (psdWitness (C.n + 1 + C.M) (G.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)).map
    (fun v => v ∘ finSumFinEquiv)

/-! ## The ellipsoid iteration -/

/-- State of the method: the current ellipsoid `E(c, Q)` and the best feasible point so far. -/
structure State (σ : Type) where
  c : σ → ℚ
  Q : Matrix σ σ ℚ
  best : σ → ℚ

/-- One iteration: if `G(c)` is not positive semidefinite, cut with the separating vector;
otherwise record `c` if it improves the objective and cut with the objective. -/
def step (C : ConjInstance k) (p : ℕ) (st : State (Slot C)) : State (Slot C) :=
  match gramWitness C (gramOf C st.c) with
  | some v =>
      let r := cutUpdate p st.c st.Q (cutVec C v)
      ⟨r.1, r.2, st.best⟩
  | none =>
      let r := cutUpdate p st.c st.Q (objVec C)
      ⟨r.1, r.2, if objQ C st.best < objQ C st.c then st.c else st.best⟩

/-- The dimension `D = n + 1 + M` of the Gram matrix. -/
def gramDim (C : ConjInstance k) : ℕ := C.n + 1 + C.M

/-- The number `d` of free coordinates. -/
def dim (C : ConjInstance k) : ℕ := Fintype.card (Slot C)

/-- The eigenvalue bound `λ = 1/(2M + 4(k+1))` of Lemma 7.1. -/
def lam (C : ConjInstance k) : ℚ := 1 / (2 * (C.M : ℚ) + 4 * ((k : ℚ) + 1))

/-- The half-width `s = λ/(2Dk)` of a coordinate box around `G₀` inside `𝓕`. -/
def boxRad (C : ConjInstance k) : ℚ := lam C / (2 * (gramDim C : ℚ) * k)

/-- The squared initial radius `R₀² = 4D²d` (every feasible point has coordinates of size `≤ 2D`). -/
def initRadSq (C : ConjInstance k) : ℚ := 4 * (gramDim C : ℚ) ^ 2 * dim C

/-- The volume ratio `W = R₀² / (θ s)²`, `θ = τ/8`. -/
def volRatio (C : ConjInstance k) (τ : ℚ) : ℚ := initRadSq C / ((τ / 8) * boxRad C) ^ 2

/-- Number of halvings of the determinant needed: `L = d (⌊log₂ ⌈W⌉⌋ + 1)`. -/
def halvings (C : ConjInstance k) (τ : ℚ) : ℕ := dim C * (Nat.log 2 ⌈volRatio C τ⌉₊ + 1)

/-- The iteration count `T = (2d + 2) L`. -/
def iters (C : ConjInstance k) (τ : ℚ) : ℕ := (2 * dim C + 2) * halvings C τ

/-- The working precision `p = 2T + 16 + 5d` (fractional bits). -/
def prec (C : ConjInstance k) (τ : ℚ) : ℕ := 2 * iters C τ + 16 + 5 * dim C

/-- The initial state: center `0` (that is, `G₀`), shape `R₀² I`, best point `0`. -/
def initState (C : ConjInstance k) : State (Slot C) :=
  ⟨0, initRadSq C • (1 : Matrix (Slot C) (Slot C) ℚ), 0⟩

/-- The output of the ellipsoid solver for (32): `G(best)` after `T` iterations at precision `p`. -/
def sdpSolve (C : ConjInstance k) (τ : ℚ) : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ :=
  gramOf C ((step C (prec C τ))^[iters C τ] (initState C)).best

end SDPSolver

end STOC2027BoolCSP.Approximation


