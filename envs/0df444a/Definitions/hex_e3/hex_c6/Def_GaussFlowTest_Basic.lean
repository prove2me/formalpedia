-- Prove2me | Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic
-- name    : GaussFlowTest_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:51.355921+00:00
-- url     : https://prove2.me/theorems/e3c60e11-24db-59f2-b30a-890da9ca0814
-- title:
--   Target distance and angle, rejection, first variation $D(\psi^{\otimes q})[v]$, correction $\chi_\psi$, sphere gradient/Hessian, $U_q$, $\ell_\kappa$, $\ell_B$, $h_{q,\lambda}$, overlapping blocks
-- statement:
--   Generic objects over a Hilbert space $H=\ell^2(\iota)$, $H^{\otimes q}=\ell^2(\mathrm{Fin}\,q\to\iota)$:
--   - `prodVec`: $\psi_0\otimes\cdots\otimes\psi_{k-1}$; `dTensor q ψ v` $=D(\psi^{\otimes q})[v]=\sum_a\psi^{\otimes a}\otimes v\otimes\psi^{\otimes(q-a-1)}$ (D.2).
--   - `accProb K ψ` $=p(\psi)=\|P\psi^{\otimes q}\|^2$, `rejNorm K x` $=\|(I-P)x\|^2$, `zeroSet K` $=Z=\{g:\|g\|=1,R(g)=0\}$ (D.50), `PerfectlyComplete K T`: $R(g)=0$ on $T$.
--   - `thetaT T ψ` $=\theta_T=\arcsin d_T$ (C.1a); `Uq q x` $=1-(1-x)^q$; `ellK κ x` $=4\kappa x(1-x)$ for $x\le1/2$, $\kappa$ otherwise (D.74); `ellB` $=\ell_{1/8}\circ\ell_{1/4}$; `wNormSq q x` $=1-(1-x)^q-qx(1-x)^{q-1}$ (D.23); `hql q λ x` $=[\sqrt\lambda\sqrt x(1-x)^{(q-1)/2}-\sqrt{1-\lambda/q}\sqrt{\texttt{wNormSq}}]_+^2$ (D.24), with $x=d_T^2$.
--   - `PermInvariant K`: $\operatorname{ran}P$ invariant under copy permutations. `IsChi K ψ χ`: $\chi=\chi_\psi$ of (D.3a), characterized by $\langle v,\chi\rangle=\langle\psi^{\otimes(q-1)}\otimes v,P\psi^{\otimes q}\rangle-p(\psi)\langle v,\psi\rangle$ (contraction of all copies but the last).
--   - `IsSphereGrad f ψ w`: $w$ is the gradient of $f$ on the unit sphere with metric $\operatorname{Re}\langle u,v\rangle$ (C.16); `IsSphereCritical`, `IsSphereCriticalIn S` (critical points, on the sphere of a subspace $S$); `IsSphereHess f ψ v h`: $\mathrm{Hess}_Sf(\psi)[v,v]=h$ (second derivative along every $C^2$ unit curve with velocity $v$, Section C 4 a); `HasNegCurvatureCurve S f ψ`: a smooth unit curve in $S$ through $\psi$ with $(f\circ\gamma)''(0)<0$.
--   - `placeK e K`: range of $P_B=P\otimes I$ on the block $B=\operatorname{ran}e$; `overlapAvg e K` $=T=\frac1m\sum_iP_{B_i}$ (D.39); `IsOverlappingBlocks e`: the blocks cover the $N$ copies and any two share exactly one copy; `SpecGap A β`: $\operatorname{spec}(A)\subseteq\{1\}\cup[0,\beta]$ (D.40).
--   - `IsClosestExpansion T ψ g η d`: (D.10)-(D.11) with $g$ a closest target and $d=d_T(\psi)\in(0,1)$; `twoState t φ ζ` $=\sqrt{1-t^2}\varphi+t\zeta$; `phaseOrbit g` $=\{e^{i\theta}g\}$.
--
--   **Formalization Note** Every Hilbert space is $\ell^2$ of an orthonormal basis; projectors are given by their ranges; $d_T$ is the published `GaussTesting.distTo` (equal to $\sqrt{1-F_T}$ for nonempty $T$) and $R$ the published `GaussTesting.rejProb` (equal to $\|(I-P)\psi^{\otimes q}\|^2$ for unit $\psi$).
-- source:
--   arXiv:2609.40270v1, Section C 1 (Eqs. (C.1)-(C.4)), p. 14; Section C 4, pp. 17-19; Section D 1 (Eqs. (D.1)-(D.3)), pp. 23-24; Section D 2 (Eqs. (D.10), (D.22)-(D.25)), pp. 25-26; Section D 3 (Eqs. (D.39), (D.50), (D.74)-(D.75)), pp. 28-32

import Definitions.hex_a4.hex_b9.Def_GaussTesting_tpow
import Definitions.hex_0e.hex_2e.Def_GaussTesting_proj
import Definitions.hex_c3.hex_62.Def_GaussTesting_distTo
import Definitions.hex_4d.hex_f0.Def_GaussTesting_rejProb
import Definitions.hex_02.hex_91.Def_GaussTesting_symSub

/-!
# Generic objects: tensor powers, distances, rejection, first variations, overlapping blocks

Yaghubi Rad, Puig, Hassanandani, Coffman, Eisert, Bravo-Prieto, Mele, *Testing quantum Gaussianity
with constant sample complexity*, arXiv:2609.40270v1, Section C 1 (Eqs. (C.1)-(C.4), p. 14),
Section C 4 (pp. 17-19), Section D 1 (Eqs. (D.1)-(D.3), pp. 23-24), Section D 2 (Eqs. (D.10),
(D.22)-(D.25), pp. 25-26), Section D 3 (Eqs. (D.39), (D.50), (D.73)-(D.77), pp. 28-32) and the
notation table (p. 13).

**Formalization Note.**
* Every Hilbert space is `ℓ²(ι)` of an orthonormal basis `ι` (`GaussTesting.Ell2 ι`); this is no
  restriction (every complex Hilbert space has an orthonormal basis). The `q`-fold tensor power is
  `ℓ²(Fin q → ι)`, copy `a` being the coordinate `x a` (`GaussTesting.tpow`). Copies are 0-based.
* An orthogonal projector `P` on `H^{⊗q}` is given by its range, a closed subspace `K`
  (`GaussTesting.proj K`). The rejection probability is the published `GaussTesting.rejProb K ψ =
  1 − Re⟨ψ^{⊗q}, P ψ^{⊗q}⟩`, which equals `‖(I − P)ψ^{⊗q}‖²` (C.3a) for unit `ψ`; all statements
  are about unit vectors.
* The distance `d_T(ψ)` is the published `GaussTesting.distTo ψ T = inf_{g ∈ T} √(1 − |⟨g,ψ⟩|²)`,
  which equals `√(1 − F_T(ψ))` of (C.1a) for nonempty `T` (the square root is decreasing and
  continuous). `θ_T = arcsin d_T = arccos √F_T`.
-/

namespace GaussFlowTest

open GaussTesting

/-- Helper: the coefficients of a product vector `ψ₁ ⊗ ⋯ ⊗ ψ_k` are square-summable. -/
theorem summable_prod_sq_vec {ι : Type*} :
    ∀ (k : ℕ) (ψs : Fin k → Ell2 ι), Summable (fun x : Fin k → ι => ∏ j, ‖ψs j (x j)‖ ^ 2)
  | 0, _ => by simpa using (summable_of_hasFiniteSupport (Set.toFinite _) :
      Summable (fun _ : Fin 0 → ι => (1 : ℝ)))
  | k + 1, ψs => by
    have h1 := (memℓp_two_iff _).1 (ψs 0).2
    have h2 := summable_prod_sq_vec k (fun j => ψs j.succ)
    have h3 := h1.mul_of_nonneg h2 (fun _ => by positivity)
      (fun _ => Finset.prod_nonneg (fun _ _ => by positivity))
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).summable_iff]
    convert h3 using 1
    ext p
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- The product vector `ψ₀ ⊗ ψ₁ ⊗ ⋯ ⊗ ψ_{k−1} ∈ ℓ²(Fin k → ι)`: `(⊗ψ)(x) = ∏ₐ ψₐ(x a)`. -/
noncomputable def prodVec {ι : Type*} {k : ℕ} (ψs : Fin k → Ell2 ι) : Ell2 (Fin k → ι) :=
  ⟨fun x => ∏ j, ψs j (x j), by
    refine (memℓp_two_iff _).2 ?_
    simpa [norm_prod, Finset.prod_pow] using summable_prod_sq_vec k ψs⟩

/-- The first variation of the tensor power (D.1)-(D.2):
`D(ψ^{⊗q})[v] = ∑_{a} ψ^{⊗a} ⊗ v ⊗ ψ^{⊗(q−a−1)}` (copy `a` replaced by `v`). -/
noncomputable def dTensor {ι : Type*} (q : ℕ) (ψ v : Ell2 ι) : Ell2 (Fin q → ι) :=
  ∑ a : Fin q, prodVec (Function.update (fun _ : Fin q => ψ) a v)

/-- The acceptance probability `p(ψ) = ‖P ψ^{⊗q}‖²` (C.3a). -/
noncomputable def accProb {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι)))
    (ψ : Ell2 ι) : ℝ :=
  ‖proj K (tpow q ψ)‖ ^ 2

/-- The rejected part `‖(I − P) x‖²` of an arbitrary vector `x` of `H^{⊗q}`. -/
noncomputable def rejNorm {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (x : Ell2 α) : ℝ :=
  ‖x - proj K x‖ ^ 2

/-- The perfectly accepted unit vectors `Z = {g : ‖g‖ = 1, R(g) = 0}` (D.50). -/
def zeroSet {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) : Set (Ell2 ι) :=
  {g | ‖g‖ = 1 ∧ rejProb K g = 0}

/-- Perfect completeness of the test `K` for the family `T`: `R(g) = 0` for every `g ∈ T`. -/
def PerfectlyComplete {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι)))
    (T : Set (Ell2 ι)) : Prop :=
  ∀ g ∈ T, rejProb K g = 0

/-- The angular distance `θ_T(ψ) = arcsin d_T(ψ) = arccos √F_T(ψ)` (C.1a), (p. 28). -/
noncomputable def thetaT {ι : Type*} (T : Set (Ell2 ι)) (ψ : Ell2 ι) : ℝ :=
  Real.arcsin (distTo ψ T)

/-- The universal upper bound `U_q(x) = 1 − (1 − x)^q` (C.4), with `x = d_T²`. -/
noncomputable def Uq (q : ℕ) (x : ℝ) : ℝ := 1 - (1 - x) ^ q

/-- `ℓ_κ(x) = 4κx(1 − x)` for `x ≤ 1/2` and `κ` for `x ≥ 1/2` (D.74), with `x = d_T²`. -/
noncomputable def ellK (κ x : ℝ) : ℝ := if x ≤ 1 / 2 then 4 * κ * x * (1 - x) else κ

/-- `ℓ_B = ℓ_{1/8} ∘ ℓ_{1/4}` (p. 32). -/
noncomputable def ellB (x : ℝ) : ℝ := ellK (1 / 8) (ellK (1 / 4) x)

/-- The squared norm of the remainder `‖w‖² = 1 − (1 − x)^q − q x (1 − x)^{q−1}` (D.23), `x = d_T²`. -/
noncomputable def wNormSq (q : ℕ) (x : ℝ) : ℝ := 1 - (1 - x) ^ q - q * x * (1 - x) ^ (q - 1)

/-- `h_{q,λ}(x) = [√λ √x (1 − x)^{(q−1)/2} − √(1 − λ/q) ‖w‖]₊²` (D.24)-(D.25), with `x = d_T²`;
`(1 − x)^{(q−1)/2} = √(1 − x)^{q−1}`. -/
noncomputable def hql (q : ℕ) (lam x : ℝ) : ℝ :=
  (max (Real.sqrt lam * Real.sqrt x * Real.sqrt (1 - x) ^ (q - 1) -
    Real.sqrt (1 - lam / q) * Real.sqrt (wNormSq q x)) 0) ^ 2

/-- `K` is invariant under the copy permutations (equivalently, its projector commutes with them). -/
def PermInvariant {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) : Prop :=
  ∀ σ : Equiv.Perm (Fin q), ∀ f ∈ K, permVec σ f ∈ K

/-- The correction `χ_ψ = (⟨ψ|^{⊗(q−1)} ⊗ I) P ψ^{⊗q} − p(ψ) ψ` (D.3a), contracted on all copies but
the last: `χ` is characterized by `⟨v, χ⟩ = ⟨ψ^{⊗(q−1)} ⊗ v, P ψ^{⊗q}⟩ − p(ψ)⟨v, ψ⟩` for all `v`
(Riesz; it exists and is unique). -/
def IsChi {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (ψ χ : Ell2 ι) : Prop :=
  ∀ (a : Fin q), a.val + 1 = q → ∀ v : Ell2 ι,
    inner ℂ v χ = inner ℂ (prodVec (Function.update (fun _ : Fin q => ψ) a v)) (proj K (tpow q ψ))
      - (accProb K ψ : ℂ) * inner ℂ v ψ

/-- `w` is the gradient of `f` at the unit vector `ψ` on the unit sphere with the real metric
`Re⟨u, v⟩` (Section C 4 a, (C.16)): `w` is tangent (`Re⟨ψ, w⟩ = 0`) and, along every curve of unit
vectors through `ψ` that is differentiable at `0` with velocity `v`, `(f ∘ γ)'(0) = Re⟨w, v⟩`. -/
def IsSphereGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : E → ℝ)
    (ψ w : E) : Prop :=
  (inner ℂ ψ w).re = 0 ∧
    ∀ (γ : ℝ → E) (v : E), (∀ t, ‖γ t‖ = 1) → γ 0 = ψ → HasDerivAt γ v 0 →
      HasDerivAt (fun t => f (γ t)) (inner ℂ w v).re 0

/-- `ψ` is a critical point of `f` on the unit sphere: every curve of unit vectors through `ψ`,
differentiable at `0`, has `(f ∘ γ)'(0) = 0` (gradient `0`, Section C 4 a). -/
def IsSphereCritical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : E → ℝ)
    (ψ : E) : Prop :=
  ∀ γ : ℝ → E, (∀ t, ‖γ t‖ = 1) → γ 0 = ψ → DifferentiableAt ℝ γ 0 →
    HasDerivAt (fun t => f (γ t)) 0 0

/-- `ψ` is a critical point of `f` on the unit sphere of the subspace `S` (a parity or
particle-number sector): every curve of unit vectors of `S` through `ψ`, differentiable at `0`, has
`(f ∘ γ)'(0) = 0`. -/
def IsSphereCriticalIn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) (f : E → ℝ) (ψ : E) : Prop :=
  ∀ γ : ℝ → E, (∀ t, ‖γ t‖ = 1) → (∀ t, γ t ∈ S) → γ 0 = ψ → DifferentiableAt ℝ γ 0 →
    HasDerivAt (fun t => f (γ t)) 0 0

/-- `Hess_S f(ψ)[v, v] = h` (Section C 4 a): along every `C²` curve of unit vectors through `ψ`
with velocity `v`, the second derivative of `f ∘ γ` at `0` is `h`. At a critical point the second
derivative depends only on `v`, so this defines the Hessian there. -/
def IsSphereHess {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : E → ℝ)
    (ψ v : E) (h : ℝ) : Prop :=
  ∀ γ : ℝ → E, (∀ t, ‖γ t‖ = 1) → γ 0 = ψ → ContDiff ℝ 2 γ → deriv γ 0 = v →
    HasDerivAt (deriv (fun t => f (γ t))) h 0

/-- A smooth curve of unit vectors through `ψ` along which `f` has a strictly negative second
derivative at `ψ` ("can be changed smoothly, while remaining normalized, so that the second
derivative of rejection is strictly negative", Theorem E.8, p. 50; Theorem E.9, p. 52). The curve
stays in the subspace `S` (the whole space, or a parity or particle-number sector). -/
def HasNegCurvatureCurve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) (f : E → ℝ) (ψ : E) : Prop :=
  ∃ γ : ℝ → E, (∀ t, ‖γ t‖ = 1) ∧ (∀ t, γ t ∈ S) ∧ γ 0 = ψ ∧ ContDiff ℝ ⊤ γ ∧
    deriv (deriv (fun t => f (γ t))) 0 < 0

/-- Placement of a `k`-copy test on the copies `e(0), …, e(k−1)` of `N` copies: `P_B = P ⊗ I`
(D.39). Its range consists of the vectors all of whose slices (the other copies fixed) lie in `K`.

**Formalization Note.** `Function.extend e w z` puts `w` on the copies in the range of `e` and `z` on
the others. The set is a closed subspace; closure and span only package it. -/
noncomputable def placeK {ι : Type*} {k N : ℕ} (e : Fin k ↪ Fin N)
    (K : ClosedSubmodule ℂ (Ell2 (Fin k → ι))) : ClosedSubmodule ℂ (Ell2 (Fin N → ι)) :=
  (Submodule.span ℂ {f : Ell2 (Fin N → ι) | ∀ z : Fin N → ι, ∃ g ∈ K,
    ∀ w : Fin k → ι, g w = f (Function.extend e w z)}).closure

/-- The overlapping-block average `T = (1/m) ∑ᵢ P_{Bᵢ}` (D.39) of the `q`-copy test `K` placed on the
blocks `Bᵢ = range (e i)` of `N` copies. -/
noncomputable def overlapAvg {ι : Type*} {q N m : ℕ} (e : Fin m → (Fin q ↪ Fin N))
    (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) : Ell2 (Fin N → ι) →L[ℂ] Ell2 (Fin N → ι) :=
  ((m : ℂ)⁻¹) • ∑ i, proj (placeK (e i) K)

/-- The blocks `Bᵢ = range (e i)` cover the `N` copies and any two distinct blocks share exactly
one copy (Section D 3, p. 28). -/
def IsOverlappingBlocks {q N m : ℕ} (e : Fin m → (Fin q ↪ Fin N)) : Prop :=
  (∀ c : Fin N, ∃ i a, e i a = c) ∧
    ∀ i j, i ≠ j → ∃! c : Fin N, c ∈ Set.range (e i) ∧ c ∈ Set.range (e j)

/-- The spectral condition `spec(A) ⊆ {1} ∪ [0, β]` (D.40). -/
def SpecGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (β : ℝ) : Prop :=
  spectrum ℂ A ⊆ {1} ∪ (Complex.ofReal '' Set.Icc 0 β)

/-- The closest-target expansion (D.10)-(D.11): `ψ` is a unit vector, `g ∈ T` maximizes `|⟨g', ψ⟩|`
over `T` (a closest target), `d = d_T(ψ)` with `0 < d < 1`, and `ψ = √(1 − d²) g + d η` with
`⟨g, η⟩ = 0`, `‖η‖ = 1` (so `⟨g, ψ⟩ = √(1 − d²) > 0`). -/
def IsClosestExpansion {ι : Type*} (T : Set (Ell2 ι)) (ψ g η : Ell2 ι) (d : ℝ) : Prop :=
  ‖ψ‖ = 1 ∧ g ∈ T ∧ (∀ g' ∈ T, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖) ∧ d = distTo ψ T ∧ 0 < d ∧ d < 1 ∧
    inner ℂ g η = 0 ∧ ‖η‖ = 1 ∧ ψ = ((Real.sqrt (1 - d ^ 2) : ℝ) : ℂ) • g + ((d : ℝ) : ℂ) • η

/-- The superposition `ψ_t = √(1 − t²) φ + t ζ` of (D.37), (D.154), (E.127). -/
noncomputable def twoState {ι : Type*} (t : ℝ) (φ ζ : Ell2 ι) : Ell2 ι :=
  ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) • φ + ((t : ℝ) : ℂ) • ζ

/-- The family `{e^{iθ} g : θ ∈ ℝ}` of the phases of one unit vector (e.g. the vacuum family `{Ω}`
of (F.36), "including their global phases", Table I). -/
def phaseOrbit {ι : Type*} (g : Ell2 ι) : Set (Ell2 ι) :=
  {h | ∃ θ : ℝ, h = Complex.exp (θ * Complex.I) • g}

end GaussFlowTest


