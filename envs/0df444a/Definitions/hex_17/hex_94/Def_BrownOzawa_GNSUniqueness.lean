-- Prove2me | Definitions.hex_17.hex_94.Def_BrownOzawa_GNSUniqueness
-- name    : BrownOzawa_GNSUniqueness
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T21:56:51.670854+00:00
-- url     : https://prove2.me/theorems/17945481-9cfe-555c-a49e-2fcffadc6575
-- title:
--   Hypotheses and constructions for uniqueness of GNS representations
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $f$ a positive linear functional on $A$, $A_0\subseteq A$ a unital $*$-subalgebra, $H$ a complex Hilbert space, $\rho\colon A_0\to\mathbb B(H)$ a unital $*$-homomorphism and $v\in H$.
--
--   1. `Hyp f ρ v` bundles the hypotheses of Proposition 1.2.3: $A_0$ is norm dense in $A$, $f(x)=\langle\rho(x)v,v\rangle$ for all $x\in A_0$, and $\rho(A_0)v$ is dense in $H$.
--   2. Under these hypotheses, `ext f ρ v h` is the extension of $\rho$ to a $*$-representation $\pi\colon A\to\mathbb B(H)$, obtained by continuity after showing $\|\rho(x)\|\le\|x\|$.
--   3. `unitary h` is the unitary $U\colon L^2(A,f)\to H$ with $U\hat a=\pi(a)v$, built from the isometry $\hat a\mapsto\pi(a)v$ on the dense subspace $\hat A\subseteq L^2(A,f)$.
--   4. `liFromCompletion` extends a linear isometry into a complete space to the completion of its domain.
--
--   Here $L^2(A,f)$ and the GNS representation $\pi_f$ are Mathlib's `PositiveLinearMap.GNS` and `gnsStarAlgHom`. The uniqueness theorem (Proposition 1.2.3) is stated with `Hyp`.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.2.3 and its proof, p. 3. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Mathlib

/-!
# Uniqueness of GNS representations (Brown–Ozawa, Proposition 1.2.3)

Let `f` be a positive linear functional on a unital C⋆-algebra `A`, let `A₀ ⊆ A` be a norm-dense
⋆-subalgebra and `ρ : A₀ → 𝔹(H)` a ⋆-homomorphism, and suppose there is a vector `v ∈ H` with
`ρ(A₀) v` dense in `H` and `f(x) = ⟨ρ(x) v, v⟩` for `x ∈ A₀`. Then:

* `BrownOzawa.GNSUniqueness.ext`: `ρ` extends to a representation `π : A → 𝔹(H)`, and
  `f(a) = ⟨π(a) v, v⟩` for every `a ∈ A`;
* `BrownOzawa.GNSUniqueness.unitary`: `π` is unitarily equivalent to the GNS representation
  `π_f` on `L²(A, f)`, through a unitary `U : L²(A, f) → H` with `U â = π(a) v`.

The book states this for a state `f`; positivity is all the proof uses. As in the book, `U` is
first defined on the dense subspace `Â₀` and checked to be isometric. Here the order is reversed:
`ρ` is first shown to be contractive (`‖ρ(x) ρ(y) v‖ ≤ ‖x‖ ‖ρ(y) v‖`), extended to `A` by
continuity, and `U` is then defined on all of `Â`.
-/

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap UniformSpace

noncomputable section

namespace BrownOzawa.GNSUniqueness

/-- A linear isometry into a complete space extends to the completion (ported from newer
Mathlib's `LinearIsometry.fromCompletion`). -/
def liFromCompletion {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (g : E →ₗᵢ[ℂ] F) :
    Completion E →ₗᵢ[ℂ] F where
  __ := g.toContinuousLinearMap.fromCompletion
  norm_map' := g.isometry.completion_extension.norm_map_of_map_zero
    g.toContinuousLinearMap.fromCompletion.map_zero

lemma liFromCompletion_apply_coe {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (g : E →ₗᵢ[ℂ] F) (x : E) :
    liFromCompletion g x = g x :=
  ContinuousLinearMap.fromCompletion_apply_coe g.toContinuousLinearMap x

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (f : A →ₚ[ℂ] ℂ) {A₀ : StarSubalgebra ℂ A} (ρ : A₀ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)

/-- The hypotheses of Proposition 1.2.3. -/
structure Hyp : Prop where
  dense_subalgebra : Dense (A₀ : Set A)
  map_eq_inner : ∀ x : A₀, f x = ⟪v, ρ x v⟫_ℂ
  dense_orbit : Dense (Set.range fun x : A₀ => ρ x v)

variable {f ρ v}

omit [CompleteSpace H] in
lemma clm_mul_apply (S T : H →L[ℂ] H) (w : H) : (S * T) w = S (T w) := rfl

/-- `‖ρ(x) w‖² = re ⟪w, ρ(x⋆x) w⟫`. -/
lemma norm_rho_apply_sq (x : A₀) (w : H) : ‖ρ x w‖ ^ 2 = (⟪w, ρ (star x * x) w⟫_ℂ).re := by
  rw [map_mul, map_star, star_eq_adjoint, clm_mul_apply, adjoint_inner_right,
    @norm_sq_eq_re_inner ℂ]
  rfl

/-- The key estimate: `‖ρ(x) ρ(y) v‖ ≤ ‖x‖ ‖ρ(y) v‖`. -/
lemma norm_rho_apply_orbit_le (h : Hyp f ρ v) (x y : A₀) :
    ‖ρ x (ρ y v)‖ ≤ ‖(x : A)‖ * ‖ρ y v‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, ← clm_mul_apply, ← map_mul,
    norm_rho_apply_sq, norm_rho_apply_sq, ← h.map_eq_inner, ← h.map_eq_inner]
  have hle : star ((y : A)) * star (x : A) * ((x : A) * y) ≤
      ‖(x : A)‖ ^ 2 • (star (y : A) * y) := by
    rw [← mul_assoc, mul_assoc _ (star (x : A)), sq, ← CStarRing.norm_star_mul_self (x := (x : A))]
    exact CStarAlgebra.star_left_conjugate_le_norm_smul ..
  have := OrderHomClass.mono f hle
  rw [← Complex.coe_smul, map_smul] at this
  have hre := (Complex.le_def.mp this).1
  simp only [smul_eq_mul, Complex.re_ofReal_mul] at hre
  simpa [star_mul, mul_assoc] using hre

/-- `ρ` is contractive. -/
lemma norm_rho_le (h : Hyp f ρ v) (x : A₀) : ‖ρ x‖ ≤ ‖(x : A)‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  have hw : w ∈ closure (Set.range fun y : A₀ => ρ y v) := by
    rw [h.dense_orbit.closure_eq]; trivial
  refine closure_minimal ?_ (isClosed_le (continuous_norm.comp (ρ x).continuous)
    (continuous_const.mul continuous_norm)) hw
  rintro _ ⟨y, rfl⟩
  exact norm_rho_apply_orbit_le h x y

/-- The inclusion `A₀ → A`. -/
abbrev incl (A₀ : StarSubalgebra ℂ A) : A₀ →ₗ[ℂ] A := A₀.toSubalgebra.toSubmodule.subtype

lemma denseRange_incl (h : Hyp f ρ v) : DenseRange (incl A₀) := by
  have := h.dense_subalgebra
  unfold DenseRange
  convert this using 1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

set_option linter.unusedVariables false in
variable (f ρ v) in
/-- The extension of `ρ` to `A`, as a continuous linear map. -/
def extL (h : Hyp f ρ v) : A →L[ℂ] (H →L[ℂ] H) :=
  (ρ.toLinearMap).extendOfNorm (incl A₀)

lemma extL_coe (h : Hyp f ρ v) (x : A₀) : extL f ρ v h (incl A₀ x) = ρ x :=
  LinearMap.extendOfNorm_eq (denseRange_incl h) ⟨1, fun x => by rw [one_mul]; exact norm_rho_le h x⟩ x

lemma extL_mul (h : Hyp f ρ v) (a b : A) :
    extL f ρ v h (a * b) = extL f ρ v h a * extL f ρ v h b := by
  refine (denseRange_incl h).induction_on₂ (p := fun a b =>
    extL f ρ v h (a * b) = extL f ρ v h a * extL f ρ v h b)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_) a b
  rw [show incl A₀ x * incl A₀ y = incl A₀ (x * y) from rfl, extL_coe, extL_coe, extL_coe,
    map_mul]

lemma extL_star (h : Hyp f ρ v) (a : A) : extL f ρ v h (star a) = star (extL f ρ v h a) := by
  refine (denseRange_incl h).induction_on (p := fun a =>
    extL f ρ v h (star a) = star (extL f ρ v h a)) a
    (isClosed_eq ((extL f ρ v h).continuous.comp continuous_star)
      (continuous_star.comp (extL f ρ v h).continuous)) (fun x => ?_)
  rw [show star (incl A₀ x) = incl A₀ (star x) from rfl, extL_coe, extL_coe, map_star]

variable (f ρ v) in
/-- **Proposition 1.2.3**, first part: the extension `π : A → 𝔹(H)` of `ρ`. -/
def ext (h : Hyp f ρ v) : A →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := extL f ρ v h
  map_one' := by
    have := extL_coe h 1
    rw [show incl A₀ 1 = 1 from rfl] at this
    rw [this]
    exact map_one ρ
  map_mul' := extL_mul h
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]
    congr 1
    have := extL_coe h 1
    rw [show incl A₀ 1 = 1 from rfl] at this
    rw [this]
    exact map_one ρ
  map_star' := extL_star h

theorem ext_coe (h : Hyp f ρ v) (x : A₀) : ext f ρ v h x = ρ x := extL_coe h x

theorem map_eq_inner_ext (h : Hyp f ρ v) (a : A) : f a = ⟪v, ext f ρ v h a v⟫_ℂ := by
  refine (denseRange_incl h).induction_on (p := fun a => f a = ⟪v, ext f ρ v h a v⟫_ℂ) a
    (isClosed_eq (map_continuous f) ?_) (fun x => ?_)
  · exact (continuous_const.inner ((apply ℂ H v).continuous.comp (extL f ρ v h).continuous))
  · change f x = ⟪v, ext f ρ v h (x : A) v⟫_ℂ
    rw [ext_coe, h.map_eq_inner]

/-! ### The unitary `U : L²(A, f) → H` -/

/-- `â ↦ π(a) v` on the pre-GNS space. -/
def U₀ (h : Hyp f ρ v) : f.PreGNS →ₗᵢ[ℂ] H where
  toFun x := ext f ρ v h (f.ofPreGNS x) v
  map_add' x y := by simp [map_add, add_apply]
  map_smul' c x := by simp [map_smul, smul_apply]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 := f.preGNS_norm_sq x
    have h2 : ‖ext f ρ v h (f.ofPreGNS x) v‖ ^ 2 =
        (f (star (f.ofPreGNS x) * f.ofPreGNS x)).re := by
      rw [@norm_sq_eq_re_inner ℂ, ← adjoint_inner_right, ← star_eq_adjoint, ← map_star,
        ← clm_mul_apply, ← map_mul, ← map_eq_inner_ext h]
      rfl
    change ‖ext f ρ v h (f.ofPreGNS x) v‖ ^ 2 = _
    rw [h2, ← h1]
    norm_cast

/-- **Proposition 1.2.3**, second part: the unitary `U : L²(A, f) → H` with `U â = π(a) v`,
intertwining the GNS representation `π_f` with the extension `π` of `ρ`. -/
def unitary (h : Hyp f ρ v) : f.GNS ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (liFromCompletion (U₀ h)) <| by
    have hcl : IsClosed (Set.range (liFromCompletion (U₀ h))) :=
      (liFromCompletion (U₀ h)).isometry.isClosedEmbedding.isClosed_range
    have hsub : (Set.range fun x : A₀ => ρ x v) ⊆ Set.range (liFromCompletion (U₀ h)) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨((f.toPreGNS x : f.PreGNS) : f.GNS), ?_⟩
      rw [liFromCompletion_apply_coe]
      change ext f ρ v h (x : A) v = _
      rw [ext_coe]
    rw [← Set.range_eq_univ, ← hcl.closure_eq, ← Set.univ_subset_iff, ← h.dense_orbit.closure_eq]
    exact closure_mono hsub







end BrownOzawa.GNSUniqueness


