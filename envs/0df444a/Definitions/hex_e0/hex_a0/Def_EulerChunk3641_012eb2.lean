-- Prove2me | Definitions.hex_e0.hex_a0.Def_EulerChunk3641_012eb2
-- name    : EulerChunk3641_012eb2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:30:25.175368+00:00
-- url     : https://prove2.me/theorems/e0a0de16-0b47-5641-ac08-2891015484e1
-- title:
--   EulerChunk3641_012eb2
-- statement:
--   EulerChunk3641_012eb2 is the next chunk in the Euler comparator development, following the published chunk 012ea2. It continues the analytic construction involving slopes, derivatives, and manifold structure used in the Euler chunk sequence, with the same statements and proofs as the staged chunk 012eb apart from the updated predecessor import.
-- source:
--   Local v4.33.1 port; see handoffs/euler/012eb2/chunk_012eb2.lean (gate run167).

import Definitions.hex_ae.hex_fc.Def_EulerChunk3641_012ea2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.MeanValue

section EulerChunkUnit

/-! The ordinary closed L² gradient space has zero distributional curl.
For smooth representatives this gives actual pointwise symmetry of the derivative. -/

noncomputable section

namespace EulerMeanPressure

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus EulerMeanSolenoidal
open scoped ContDiff

theorem scalar_test_ibp (f ψ : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (i : Fin 3) :
    (∫ x, partialDerivative f i x * ψ x) = -∫ x, f x * partialDerivative ψ i x := by
  have hi₁ : Integrable (fun x => partialDerivative f i x * ψ x) :=
    ((contDiff_partialDerivative f hf i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have hi₂ : Integrable (fun x => f x * partialDerivative ψ i x) :=
    (hf.continuous.mul (contDiff_partialDerivative ψ hψ i).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_left
  have hi₀ : Integrable (fun x => f x * ψ x) :=
    (hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Space)) (v := EuclideanSpace.single i 1) hi₁ hi₂ hi₀
    (fun x _ => (hf.differentiable (by simp)).differentiableAt)
    (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
  change (∫ x, f x * partialDerivative ψ i x) =
    -∫ x, partialDerivative f i x * ψ x at h
  linarith

def skewTest (i j : Fin 3) (ψ : Space → ℝ) (x : Space) : Space :=
  partialDerivative ψ j x • EuclideanSpace.single i 1 -
    partialDerivative ψ i x • EuclideanSpace.single j 1

theorem skewTest_smooth (i j : Fin 3) (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (skewTest i j ψ) :=
  ((contDiff_partialDerivative ψ hψ j).smul contDiff_const).sub
    ((contDiff_partialDerivative ψ hψ i).smul contDiff_const)

theorem skewTest_compact (i j : Fin 3) (ψ : Space → ℝ) (hc : HasCompactSupport ψ) :
    HasCompactSupport (skewTest i j ψ) := by
  apply HasCompactSupport.intro hc
  intro x hx
  simp only [skewTest, partialDerivative, fderiv_of_notMem_tsupport ℝ hx,
    zero_apply, zero_smul, sub_self]

theorem skewTest_inner (i j : Fin 3) (ψ : Space → ℝ) (x v : Space) :
    ⟪v, skewTest i j ψ x⟫_ℝ = v i * partialDerivative ψ j x - v j * partialDerivative ψ i x := by
  simp only [skewTest, inner_sub_right, inner_smul_right,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  ring

theorem gradient_coordinate (φ : Space → ℝ) (x : Space) (i : Fin 3) :
    gradient φ x i = partialDerivative φ i x := by
  simpa only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, partialDerivative]
    using (inner_gradient_left (f := φ) (x := x) (y := EuclideanSpace.single i 1))

theorem gradient_skewTest_integral (i j : Fin 3) (φ ψ : Space → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, ⟪gradient φ x, skewTest i j ψ x⟫_ℝ) = 0 := by
  have hi (a b : Fin 3) : Integrable (fun x => partialDerivative φ a x * partialDerivative ψ b x) :=
    ((contDiff_partialDerivative φ hφ a).continuous.mul
      (contDiff_partialDerivative ψ hψ b).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (EuclideanSpace.single b 1)).mul_left
  simp_rw [skewTest_inner, gradient_coordinate]
  rw [integral_sub (hi i j) (hi j i),
    scalar_test_ibp φ (partialDerivative ψ j) hφ (contDiff_partialDerivative ψ hψ j)
      (hc.fderiv_apply ℝ (EuclideanSpace.single j 1)) i,
    scalar_test_ibp φ (partialDerivative ψ i) hφ (contDiff_partialDerivative ψ hψ i)
      (hc.fderiv_apply ℝ (EuclideanSpace.single i 1)) j]
  simp_rw [partialDerivative_comm ψ (hψ.of_le ENat.LEInfty.out) j i]
  exact sub_self _

def skewTestLp (i j : Fin 3) (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : L2 :=
  ((skewTest_smooth i j ψ hψ).continuous.memLp_of_hasCompactSupport
    (skewTest_compact i j ψ hc)).toLp (skewTest i j ψ)

theorem skewTestLp_ae (i j : Fin 3) (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : skewTestLp i j ψ hψ hc =ᵐ[volume] skewTest i j ψ :=
  MemLp.coeFn_toLp _

theorem skewTestLp_solenoidal (i j : Fin 3) (ψ : Space → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    skewTestLp i j ψ hψ hc ∈ solenoidalSpace := by
  apply (mem_solenoidal_iff _).2
  intro φ _ hφ
  calc
    (∫ x, ⟪gradient φ x, skewTestLp i j ψ hψ hc x⟫_ℝ) =
        ∫ x, ⟪gradient φ x, skewTest i j ψ x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [skewTestLp_ae i j ψ hψ hc] with x hx
      rw [hx]
    _ = 0 := gradient_skewTest_integral i j φ ψ hφ hψ hc

theorem gradientSpace_weak_curl_zero (p : L2) (hp : p ∈ gradientSpace)
    (i j : Fin 3) (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, p x i * partialDerivative ψ j x - p x j * partialDerivative ψ i x) = 0 := by
  have h := pressure_pairing_zero hp (skewTestLp_solenoidal i j ψ hψ hc)
  rw [MeasureTheory.L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [skewTestLp_ae i j ψ hψ hc] with x hx
  rw [hx, skewTest_inner]

/-- The distributional statement becomes the actual classical closedness identity. -/
theorem gradientSpace_classical_curl_zero (p : L2) (hp : p ∈ gradientSpace)
    (g : Space → Space) (hrep : p =ᵐ[volume] g) (hg : ContDiff ℝ ∞ g) :
    ∀ x i j, (fderiv ℝ g x (EuclideanSpace.single i 1)) j =
      (fderiv ℝ g x (EuclideanSpace.single j 1)) i := by
  intro x i j
  let gi : Space → ℝ := fun y => g y i
  let gj : Space → ℝ := fun y => g y j
  have hgi : ContDiff ℝ ∞ gi := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hg
  have hgj : ContDiff ℝ ∞ gj := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp hg
  let q : Space → ℝ := fun y => partialDerivative gi j y - partialDerivative gj i y
  have hqa := contDiff_partialDerivative gi hgi j
  have hqb := contDiff_partialDerivative gj hgj i
  have hq : ContDiff ℝ ∞ q := hqa.sub hqb
  have hz : q =ᵐ[volume] 0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hq.continuous.locallyIntegrable (fun ψ hψ hc => by
      have hw := gradientSpace_weak_curl_zero p hp i j ψ hψ hc
      have hw' : (∫ y, gi y * partialDerivative ψ j y - gj y * partialDerivative ψ i y) = 0 := by
        rw [← hw]
        apply integral_congr_ae
        filter_upwards [hrep] with y hy
        rw [hy]
      have hIa : Integrable (fun y => gi y * partialDerivative ψ j y) :=
        (hgi.continuous.mul (contDiff_partialDerivative ψ hψ j).continuous).integrable_of_hasCompactSupport
          (hc.fderiv_apply ℝ (EuclideanSpace.single j 1)).mul_left
      have hIb : Integrable (fun y => gj y * partialDerivative ψ i y) :=
        (hgj.continuous.mul (contDiff_partialDerivative ψ hψ i).continuous).integrable_of_hasCompactSupport
          (hc.fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_left
      have hJa : Integrable (fun y => partialDerivative gi j y * ψ y) :=
        (hqa.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
      have hJb : Integrable (fun y => partialDerivative gj i y * ψ y) :=
        (hqb.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
      rw [integral_sub hIa hIb] at hw'
      have ha := scalar_test_ibp gi ψ hgi hψ hc j
      have hb := scalar_test_ibp gj ψ hgj hψ hc i
      change (∫ y, ψ y * (partialDerivative gi j y - partialDerivative gj i y)) = 0
      simp_rw [mul_comm (ψ _), sub_mul]
      rw [integral_sub hJa hJb]
      linarith)
  have hzero := congrFun (MeasureTheory.Measure.eq_of_ae_eq hz hq.continuous continuous_const) x
  change partialDerivative gi j x - partialDerivative gj i x = 0 at hzero
  dsimp [partialDerivative, gi, gj] at hzero
  rw [fderiv_coordinate g x (hg.differentiable (by simp)).differentiableAt,
    fderiv_coordinate g x (hg.differentiable (by simp)).differentiableAt] at hzero
  exact (sub_eq_zero.mp hzero).symm

end EulerMeanPressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! A canonically normalized actual scalar potential for ordinary mean pressure gradients. -/

noncomputable section

namespace EulerMeanPressure

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal
  EulerCanonicalGraphPotential EulerMeanCoefficients
open scoped ContDiff

theorem symmetry_of_coordinates (L : Space →L[ℝ] Space)
    (hL : ∀ i j, (L (EuclideanSpace.single i 1)) j = (L (EuclideanSpace.single j 1)) i)
    (a b : Space) : ⟪L a, b⟫_ℝ = ⟪L b, a⟫_ℝ := by
  let B : LinearMap.BilinForm ℝ Space := (innerₗ Space).comp L.toLinearMap
  have hB : LinearMap.BilinForm.IsSymm B :=
    (LinearMap.BilinForm.isSymm_iff_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2 (fun i j => by
      change ⟪L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i),
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j⟫_ℝ =
        ⟪L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j),
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i⟫_ℝ
      simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using hL i j)
  exact hB.eq a b

/-- Smooth representatives of the actual closed gradient space have a genuine scalar potential. -/
theorem gradientSpace_has_potential (p : L2) (hp : p ∈ gradientSpace)
    (g : Space → Space) (hrep : p =ᵐ[volume] g) (hg : ContDiff ℝ ∞ g) :
    ∃ q : Space → ℝ, ContDiff ℝ ∞ q ∧ ∀ x, gradient q x = g x := by
  apply EulerGraphPullback.smooth_gradient_potential g hg
  intro x a b
  exact symmetry_of_coordinates (fderiv ℝ g x)
    (gradientSpace_classical_curl_zero p hp g hrep hg x) a b

/-- The concrete radial integral gives a fixed additive normalization, not just an existential pressure. -/
theorem gradientSpace_radial_potential (p : L2) (hp : p ∈ gradientSpace)
    (g : Space → Space) (hrep : p =ᵐ[volume] g) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (radialPotential g) ∧ radialPotential g 0 = 0 ∧
      ∀ x, gradient (radialPotential g) x = g x := by
  obtain ⟨q, hq, hgrad⟩ := gradientSpace_has_potential p hp g hrep hg
  exact ⟨radialPotential_smooth g hg.continuous q hq hgrad,
    radialPotential_zero g, radialPotential_gradient g hg.continuous q hq hgrad⟩

/-- An F-adjoint pressure residual is the actual pullback of a scalar gradient. -/
theorem weighted_pressure_has_potential (F FT : Field) (hFT : ∀ x, FT x = (F x).adjoint)
    (r : L2) (hr : (multiplier F).adjoint r ∈ gradientSpace)
    (g : Space → Space) (hrep : r =ᵐ[volume] g)
    (hg : ContDiff ℝ ∞ (fun x => (F x).adjoint (g x))) :
    ContDiff ℝ ∞ (radialPotential (fun x => (F x).adjoint (g x))) ∧
      radialPotential (fun x => (F x).adjoint (g x)) 0 = 0 ∧
      ∀ x, gradient (radialPotential (fun x => (F x).adjoint (g x))) x =
        (F x).adjoint (g x) := by
  apply gradientSpace_radial_potential ((multiplier F).adjoint r) hr
    (fun x => (F x).adjoint (g x)) ?_ hg
  rw [← multiplier_adjoint F FT hFT]
  filter_upwards [multiplier_ae FT r, hrep] with x hx hrx
  rw [hx, hrx, hFT]

end EulerMeanPressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! Classical divergence and pressure identities for the reconstructed mean fields. -/

noncomputable section

namespace EulerMeanClassical

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus EulerMeanSolenoidal
  EulerMeanSmoothRepresentative EulerMeanPressure EulerCanonicalGraphPotential
open scoped ContDiff

theorem solenoidal_representative_divergence (u : L2) (hu : u ∈ solenoidalSpace)
    (f : Space → Space) (hf : ContDiff ℝ ∞ f) (hrep : u =ᵐ[volume] f) :
    ∀ x, divergence f x = 0 := by
  have he : divergence f = coordinateTrace ∘ fderiv ℝ f := by
    funext x
    exact (coordinateTrace_eq_linearTrace (fderiv ℝ f x)).symm
  have hc : Continuous (divergence f) := by
    rw [he]
    exact coordinateTrace.continuous.comp (hf.fderiv_right (m := ∞) (by simp)).continuous
  have hz : divergence f =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable (fun φ hφ hcφ => by
      have hw := weak_divergence_test hu φ hcφ hφ
      have hi := gradient_test_integration_by_parts f hf φ hcφ hφ
      have heq : (∫ x, ⟪gradient φ x, u x⟫_ℝ) = ∫ x, ⟪gradient φ x, f x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [hrep] with x hx
        rw [hx]
      change (∫ x, φ x * divergence f x) = 0
      rw [heq, hi] at hw
      exact neg_eq_zero.mp hw)
  intro x
  exact congrFun (Measure.eq_of_ae_eq hz hc continuous_const) x

/-- The actual smooth representative inherits the weak solenoidal constraint pointwise. -/
theorem representative_divergence (u : L2) (hu : u ∈ solenoidalSpace) (hs : SmoothOrbit u) :
    ∀ x, divergence (representative u hs) x = 0 :=
  solenoidal_representative_divergence u hu (representative u hs)
    (representative_smooth u hs) (representative_ae u hs)

/-- A smooth translation orbit in the genuine gradient space has a normalized classical pressure. -/
theorem representative_pressure (p : L2) (hp : p ∈ gradientSpace) (hs : SmoothOrbit p) :
    ContDiff ℝ ∞ (radialPotential (representative p hs)) ∧
      radialPotential (representative p hs) 0 = 0 ∧
      ∀ x, gradient (radialPotential (representative p hs)) x = representative p hs x :=
  gradientSpace_radial_potential p hp (representative p hs)
    (representative_ae p hs) (representative_smooth p hs)

end EulerMeanClassical
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# A normalized scalar pressure for the actual mean solution

The radial integral is applied to the real F-adjoint pressure force, whose
closed-gradient-space membership was proved from the actual Gram equation.
The resulting scalar is spatially smooth, normalized at zero, and gives the
pointwise physical equation. No scalar potential or pressure time derivative
is assumed.
-/

noncomputable section

namespace EulerMeanScalarPressure

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanSmoothRepresentative EulerMeanCoefficients
  EulerMeanTimeContinuousTranslation EulerMeanVariationalInverse EulerMeanPressure
  EulerCanonicalGraphPotential EulerTimeLp EulerVolterraConvolution
open scoped ContDiff

/-- The canonical smooth spatial representative of an actual continuous L² path. -/
def pathRepresentative (T : ℝ) (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
    (t : Icc (0 : ℝ) T) : Space → Space :=
  representative (p t) (pathTranslation_evaluation_contDiff T p hp t)

theorem pathRepresentative_smooth (T : ℝ) (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (pathRepresentative T p hp t) := representative_smooth _ _

theorem pathRepresentative_ae (T : ℝ) (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) (t : Icc (0 : ℝ) T) :
    (p t : Space → Space) =ᵐ[volume] pathRepresentative T p hp t := representative_ae _ _

theorem pathRepresentative_continuous (T : ℝ) (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) :
    Continuous (fun z : Icc (0 : ℝ) T × Space => pathRepresentative T p hp z.1 z.2) :=
  path_representative_joint_continuous T p hp

/-- An actual L² equation between continuous spatial representatives holds everywhere. -/
theorem representative_equation (B D R f : L2)
    (hB : SmoothOrbit B) (hD : SmoothOrbit D) (hR : SmoothOrbit R) (hf : SmoothOrbit f)
    (M : Field) (heq : D+multiplier M B+R=f) (x : Space) :
    representative D hD x+M x (representative B hB x)+representative R hR x =
      representative f hf x := by
  have hae : (fun y => representative D hD y+M y (representative B hB y)+representative R hR y)
      =ᵐ[volume] representative f hf := by
    filter_upwards [representative_ae B hB, representative_ae D hD, representative_ae R hR,
      representative_ae f hf, multiplier_ae M B, Lp.coeFn_add D (multiplier M B),
      Lp.coeFn_add (D+multiplier M B) R] with y hby hdy hry hfy hmy hsum hsum2
    have hy := congrArg (fun z : L2 => z y) heq
    rw [hsum2] at hy
    simp only [Pi.add_apply] at hy
    rw [hsum] at hy
    simpa only [Pi.add_apply, hmy, hby, hdy, hry, hfy] using hy
  exact congrFun (Measure.eq_of_ae_eq hae
    (((representative_smooth D hD).continuous.add
      (M.continuous.clm_apply (representative_smooth B hB).continuous)).add
        (representative_smooth R hR).continuous)
    (representative_smooth f hf).continuous) x

theorem pathRepresentative_equation (T : ℝ)
    (B D R f : C(Icc (0 : ℝ) T,L2))
    (hB : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a B))
    (hD : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a D))
    (hR : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a R))
    (hf : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a f))
    (M : C(Icc (0 : ℝ) T,Field))
    (heq : ∀ t, D t+multiplier (M t) (B t)+R t=f t)
    (t : Icc (0 : ℝ) T) (x : Space) :
    pathRepresentative T D hD t x+M t x (pathRepresentative T B hB t x)+
      pathRepresentative T R hR t x = pathRepresentative T f hf t x :=
  representative_equation (B t) (D t) (R t) (f t)
    (pathTranslation_evaluation_contDiff T B hB t) (pathTranslation_evaluation_contDiff T D hD t)
    (pathTranslation_evaluation_contDiff T R hR t) (pathTranslation_evaluation_contDiff T f hf t)
    (M t) (heq t) x

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (FInv : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2))
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv (operatorPath T F.field) (operatorPath T F₁.field) A L u f)
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T (operatorPath T F.field) t v‖^2)
  (fC : C(Icc (0 : ℝ) T,L2))
  (hR : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a (s.pressurePath c hc hLower fC)))

/-- The concrete normalized scalar mean pressure, constructed by a radial integral. -/
def pressureScalar (t : Icc (0 : ℝ) T) : Space → ℝ :=
  radialPotential (fun x => (F.field t x).adjoint
    (pathRepresentative T (s.pressurePath c hc hLower fC) hR t x))

/-- Spatial smoothness, normalization, and exact gradient of the constructed pressure. -/
theorem pressureScalar_spec (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (pressureScalar T hT F F₁ FInv s c hc hLower fC hR t) ∧
    pressureScalar T hT F F₁ FInv s c hc hLower fC hR t 0 = 0 ∧
    ∀ x, gradient (pressureScalar T hT F F₁ FInv s c hc hLower fC hR t) x =
      (F.field t x).adjoint (pathRepresentative T (s.pressurePath c hc hLower fC) hR t x) := by
  have hAdj : ContDiff ℝ ∞ (fun x : Space => (F.field t x).adjoint) :=
    (EulerTransverseGramInverse.realAdjoint (U := Space) (E := Space)).contDiff.comp (F.smooth t)
  exact weighted_pressure_has_potential (F.field t) (adjointField (F.field t)) (fun _ => rfl)
    (s.pressurePath c hc hLower fC t) (s.pressurePath_gradient c hc hLower fC t)
    (pathRepresentative T (s.pressurePath c hc hLower fC) hR t)
    (pathRepresentative_ae T _ hR t) (hAdj.clm_apply (pathRepresentative_smooth T _ hR t))

/-- The source mean pressure has no angular dependence. -/
def pressureProfile (t : Icc (0 : ℝ) T) (x : Space) (_θ : ℝ) : ℝ :=
  pressureScalar T hT F F₁ FInv s c hc hLower fC hR t x

theorem pressureProfile_angle_derivative (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    HasDerivAt (pressureProfile T hT F F₁ FInv s c hc hLower fC hR t x) 0 θ :=
  hasDerivAt_const θ _

/-- The physical pressure force is exactly the actual residual, because the
inverse-transpose cancels the transpose of the given frame. -/
theorem pressureScalar_physicalGradient
    (Finv : C(Icc (0 : ℝ) T,Field))
    (hFinv : ∀ t x v, F.field t x (Finv t x v) = v)
    (t : Icc (0 : ℝ) T) (x : Space) :
    (Finv t x).adjoint (gradient (pressureScalar T hT F F₁ FInv s c hc hLower fC hR t) x) =
      pathRepresentative T (s.pressurePath c hc hLower fC) hR t x := by
  rw [(pressureScalar_spec T hT F F₁ FInv s c hc hLower fC hR t).2.2 x]
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left, adjoint_inner_left, hFinv]

/-- The constructed pressure gives the literal pointwise source equation. -/
theorem pressureScalar_equation
    (hTpos : 0 < T)
    (hFTime : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT (operatorPath T F.field))
        (operatorPath T F₁.field t) (Icc (0 : ℝ) T) t)
    (M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
    (hMF : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v))
    (Finv : C(Icc (0 : ℝ) T,Field)) (hFinv : ∀ t x v, F.field t x (Finv t x v) = v)
    (hB : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a s.continuousVelocity))
    (hD : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a (s.classicalPhysicalDerivative c hc hLower fC)))
    (hfC : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a fC))
    (t : Icc (0 : ℝ) T) (x : Space) :
    pathRepresentative T (s.classicalPhysicalDerivative c hc hLower fC) hD t x+
      M.field t x (pathRepresentative T s.continuousVelocity hB t x)+
      (Finv t x).adjoint (gradient (pressureScalar T hT F F₁ FInv s c hc hLower fC hR t) x) =
        pathRepresentative T fC hfC t x := by
  rw [pressureScalar_physicalGradient T hT F F₁ FInv s c hc hLower fC hR Finv hFinv t x]
  exact pathRepresentative_equation T s.continuousVelocity
    (s.classicalPhysicalDerivative c hc hLower fC) (s.pressurePath c hc hLower fC) fC
    hB hD hR hfC M.field
    (s.pressurePath_equation c hc hLower fC hTpos hFTime (operatorPath T M.field)
      (operatorPath_comp T M.field F.field F₁.field hMF)) t x

end EulerMeanScalarPressure
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual spatial derivatives in the uniform norm on continuous paths

A family of continuous paths whose pointwise spatial derivatives are actual
continuous paths, with uniform bounds, is smooth in the uniform path norm.
The proof uses a quadratic Taylor remainder and loses no derivative-bound
constant. No uniform-path differentiability is assumed.
-/

noncomputable section

namespace EulerContinuousSpatialFamily

open ContinuousLinearMap EulerSmoothLimit Filter
open scoped ContDiff Topology

universe u v

section Bundling

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (Space →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(K,V) := inferInstance
private local instance : NormedSpace ℝ C(K,V) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup (Space →L[ℝ] C(K,V)) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] C(K,V)) := inferInstance

def direction (D : C(K,Space →L[ℝ] V)) (a : Space) : C(K,V) :=
  ⟨fun t => D t a, D.continuous.clm_apply continuous_const⟩

theorem direction_norm_le (D : C(K,Space →L[ℝ] V)) (a : Space) :
    ‖direction D a‖ ≤ ‖D‖*‖a‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg D) (norm_nonneg a))).2
  intro t
  exact ((D t).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm t) (norm_nonneg a))

def derivativeLinear (D : C(K,Space →L[ℝ] V)) : Space →ₗ[ℝ] C(K,V) where
  toFun := direction D
  map_add' a b := by ext t; exact (D t).map_add a b
  map_smul' c a := by ext t; exact (D t).map_smul c a

def derivativeMap (D : C(K,Space →L[ℝ] V)) : Space →L[ℝ] C(K,V) where
  toLinearMap := derivativeLinear D
  cont := AddMonoidHomClass.continuous_of_bound (derivativeLinear D) ‖D‖
    (direction_norm_le D)

@[simp] theorem derivativeMap_apply (D : C(K,Space →L[ℝ] V)) (a : Space) (t : K) :
    derivativeMap D a t = D t a := rfl

theorem derivativeMap_norm_le (D : C(K,Space →L[ℝ] V)) : ‖derivativeMap D‖ ≤ ‖D‖ :=
  (derivativeMap D).opNorm_le_bound (norm_nonneg D) (direction_norm_le D)

def derivativeBundlingLinear : C(K,Space →L[ℝ] V) →ₗ[ℝ] (Space →L[ℝ] C(K,V)) where
  toFun := derivativeMap
  map_add' D E := by ext a t; rfl
  map_smul' c D := by ext a t; rfl

def derivativeBundling : C(K,Space →L[ℝ] V) →L[ℝ] (Space →L[ℝ] C(K,V)) where
  toLinearMap := derivativeBundlingLinear
  cont := AddMonoidHomClass.continuous_of_bound (derivativeBundlingLinear (K := K) (V := V)) 1
    (fun D => by
      change ‖derivativeMap D‖ ≤ 1*‖D‖
      simpa only [one_mul] using derivativeMap_norm_le D)

theorem derivativeBundling_norm_le_one : ‖derivativeBundling (K := K) (V := V)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro D
  change ‖derivativeMap D‖ ≤ 1*‖D‖
  simpa only [one_mul] using derivativeMap_norm_le D

end Bundling

/-- Actual continuous spatial derivative paths and finite uniform bounds.
The `jet_eq` field identifies every supplied jet with the ordinary derivative. -/
structure SpatialFamily (K : Type u) [TopologicalSpace K] [CompactSpace K]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : Space → C(K,V)
  smooth : ∀ t, ContDiff ℝ ∞ (fun a => field a t)
  jet : (n : ℕ) → Space → C(K,Space [×n]→L[ℝ] V)
  jet_eq : ∀ n a t, jet n a t = iteratedFDeriv ℝ n (fun b => field b t) a
  bound : ℕ → ℝ
  bound_nonneg : ∀ n, 0 ≤ bound n
  bounded : ∀ n a t, ‖iteratedFDeriv ℝ n (fun b => field b t) a‖ ≤ bound n

namespace SpatialFamily

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (Space →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(K,V) := inferInstance
private local instance : NormedSpace ℝ C(K,V) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup (Space →L[ℝ] C(K,V)) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] C(K,V)) := inferInstance

def derivativeField (A : SpatialFamily K V) (a : Space) : C(K,Space →L[ℝ] V) :=
  (continuousMultilinearCurryFin1 ℝ Space V).toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous ℝ K
    (A.jet 1 a)

theorem derivativeField_eq (A : SpatialFamily K V) (a : Space) (t : K) :
    A.derivativeField a t = fderiv ℝ (fun b => A.field b t) a := by
  change continuousMultilinearCurryFin1 ℝ Space V (A.jet 1 a t) = _
  rw [A.jet_eq]
  apply ContinuousLinearMap.ext
  intro v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simp

def derivativeJet (A : SpatialFamily K V) (n : ℕ) (a : Space) :
    C(K,Space [×n]→L[ℝ] (Space →L[ℝ] V)) :=
  (continuousMultilinearCurryRightEquiv' ℝ n Space V).toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous ℝ K
    (A.jet (n+1) a)

theorem derivativeJet_eq (A : SpatialFamily K V) (n : ℕ) (a : Space) (t : K) :
    A.derivativeJet n a t = iteratedFDeriv ℝ n (fderiv ℝ (fun b => A.field b t)) a := by
  change continuousMultilinearCurryRightEquiv' ℝ n Space V (A.jet (n+1) a t) = _
  rw [A.jet_eq, iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ n Space V).apply_symm_apply _

def derivative (A : SpatialFamily K V) : SpatialFamily K (Space →L[ℝ] V) where
  field := A.derivativeField
  smooth t := by
    have he : (fun a => A.derivativeField a t) = fderiv ℝ (fun a => A.field a t) :=
      funext (fun a => A.derivativeField_eq a t)
    rw [he]
    exact (A.smooth t).fderiv_right (m := ∞) (by simp)
  jet := A.derivativeJet
  jet_eq n a t := by
    have he : (fun b => A.derivativeField b t) = fderiv ℝ (fun b => A.field b t) :=
      funext (fun b => A.derivativeField_eq b t)
    rw [he]
    exact A.derivativeJet_eq n a t
  bound n := A.bound (n+1)
  bound_nonneg n := A.bound_nonneg (n+1)
  bounded n a t := by
    have he : (fun b => A.derivativeField b t) = fderiv ℝ (fun b => A.field b t) :=
      funext (fun b => A.derivativeField_eq b t)
    rw [he, norm_iteratedFDeriv_fderiv]
    exact A.bounded (n+1) a t

@[simp] theorem derivative_bound (A : SpatialFamily K V) (n : ℕ) :
    A.derivative.bound n = A.bound (n+1) := rfl

theorem taylor_bound (A : SpatialFamily K V) (a b : Space) :
    ‖A.field b-A.field a-derivativeMap (A.derivative.field a) (b-a)‖ ≤
      A.bound 2*‖b-a‖^2 := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (A.bound_nonneg 2) (sq_nonneg _))).2
  intro t
  change ‖A.field b t-A.field a t-A.derivativeField a t (b-a)‖ ≤ _
  rw [A.derivativeField_eq]
  have hD (x : Space) : ‖fderiv ℝ (fderiv ℝ (fun y => A.field y t)) x‖ ≤ A.bound 2 := by
    simpa only [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] using A.bounded 2 x t
  have h := EulerMeanBoundary.norm_linearization_remainder_le
    (fun x => A.field x t) (A.smooth t) (A.bound 2) (A.bound_nonneg 2) hD a (b-a)
  simpa only [add_sub_cancel] using h

/-- Genuine differentiability in the uniform path norm, from the pointwise Taylor estimate. -/
theorem hasFDerivAt_field (A : SpatialFamily K V) (a : Space) :
    HasFDerivAt A.field (derivativeMap (A.derivative.field a)) a := by
  apply hasFDerivAt_iff_tendsto.mpr
  apply squeeze_zero (fun b => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (g := fun b : Space => A.bound 2*‖b-a‖)
  · intro b
    calc
      _ ≤ ‖b-a‖⁻¹*(A.bound 2*‖b-a‖^2) := mul_le_mul_of_nonneg_left
        (A.taylor_bound a b) (inv_nonneg.mpr (norm_nonneg _))
      _ = A.bound 2*‖b-a‖ := by
        by_cases h : ‖b-a‖ = 0
        · simp only [h, inv_zero, zero_mul, mul_zero]
        · field_simp
  · have hc : Continuous (fun b : Space => A.bound 2*‖b-a‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto a

theorem fderiv_field (A : SpatialFamily K V) :
    fderiv ℝ A.field = fun a => derivativeBundling (A.derivative.field a) :=
  funext (fun a => (A.hasFDerivAt_field a).fderiv)

private theorem contDiff_field_aux (n : ℕ) :
    ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SpatialFamily K V),
      ContDiff ℝ n A.field := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun a => (A.hasFDerivAt_field a).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a => (A.hasFDerivAt_field a).differentiableAt, by simp, ?_⟩
    rw [A.fderiv_field]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : ℕ∞ω))
      (E := C(K,Space →L[ℝ] V)) (F := Space →L[ℝ] C(K,V))
      (derivativeBundling (K := K) (V := V))).comp (ih (Space →L[ℝ] V) A.derivative)

/-- All ordinary pointwise derivatives produce genuine uniform-path smoothness. -/
theorem contDiff_field (A : SpatialFamily K V) : ContDiff ℝ ∞ A.field :=
  contDiff_infty.mpr (fun n => contDiff_field_aux n V A)

private theorem norm_iteratedFDeriv_field_aux (n : ℕ) :
    ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SpatialFamily K V) (a : Space),
      ‖iteratedFDeriv ℝ n A.field a‖ ≤ A.bound n := by
  induction n with
  | zero =>
    intro V _ _ A a
    rw [norm_iteratedFDeriv_zero]
    apply (ContinuousMap.norm_le _ (A.bound_nonneg 0)).2
    intro t
    simpa only [norm_iteratedFDeriv_zero] using A.bounded 0 a t
  | succ n ih =>
    intro V _ _ A a
    rw [← norm_iteratedFDeriv_fderiv, A.fderiv_field]
    have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := Space)
      (F := C(K,Space →L[ℝ] V)) (G := Space →L[ℝ] C(K,V))
      (derivativeBundling (K := K) (V := V))
      (A.derivative.contDiff_field.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
    exact h.trans ((mul_le_mul_of_nonneg_right
      (derivativeBundling_norm_le_one (K := K) (V := V)) (norm_nonneg _)).trans
      (by simpa only [one_mul, derivative_bound] using ih (Space →L[ℝ] V) A.derivative a))

/-- The original pointwise uniform derivative bound holds without any additional factor. -/
theorem norm_iteratedFDeriv_field_le (A : SpatialFamily K V) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n A.field a‖ ≤ A.bound n :=
  norm_iteratedFDeriv_field_aux n V A a

end SpatialFamily

end EulerContinuousSpatialFamily
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual forcing derivatives in the uniform time norm

Continuous paths of the literal ordinary spatial L² jets give genuine
smoothness of the forcing translation orbit in C(time,L²). The derivative
norm is bounded by the original uniform-time spatial jet norm, with no loss.
-/

noncomputable section

namespace EulerContinuousForcing

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpDerivative EulerContinuousSpatialFamily
open scoped ContDiff

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ordinary translation applied to every value of an actual continuous L² path. -/
def translate (a : Space) (f : C(K,L2Space V)) : C(K,L2Space V) :=
  (EulerLpTranslation.translation a).toContinuousLinearMap.compLeftContinuous ℝ K f

omit [CompactSpace K] in
@[simp] theorem translate_apply (a : Space) (f : C(K,L2Space V)) (t : K) :
    translate a f t = EulerLpTranslation.translation a (f t) := rfl

variable (A : K → SmoothL2Field V)
  (hA : ∀ n, Continuous (fun t => (A t).jetLp n))
  (f : C(K,L2Space V)) (hf : ∀ t, f t = (A t).toLp)

/-- The original ordinary spatial jet, as a genuine continuous L² path. -/
def spatialJetPath (n : ℕ) : C(K,L2Space (Space [×n]→L[ℝ] V)) :=
  ⟨fun t => (A t).jetLp n, hA n⟩

/-- The actual translation jets form a continuous path because they are
bounded linear images of the original ordinary L² spatial jets. -/
def orbitJetPath (n : ℕ) (a : Space) : C(K,Space [×n]→L[ℝ] L2Space V) :=
  (multilinearBundling (P := Space) (V := V) volume n).compLeftContinuous ℝ K
    (translate a (spatialJetPath A hA n))

include hf in
omit [CompactSpace K] in
theorem orbitJetPath_eq (n : ℕ) (a : Space) (t : K) :
    orbitJetPath A hA n a t = iteratedFDeriv ℝ n (fun b : Space => translate b f t) a := by
  change multilinearBundling (P := Space) (V := V) volume n
      (EulerLpTranslation.translation a ((A t).jetLp n)) =
    iteratedFDeriv ℝ n (fun b : Space => EulerLpTranslation.translation b (f t)) a
  rw [hf t]
  exact ((A t).iteratedFDeriv_translation_eq n a).symm

/-- This package contains only actual pointwise spatial derivatives and their
original uniform-time L² bounds. -/
def forcingFamily : SpatialFamily K (L2Space V) where
  field a := translate a f
  smooth t := by
    change ContDiff ℝ ∞ (fun a : Space => EulerLpTranslation.translation a (f t))
    rw [hf t]
    exact (A t).translation_contDiff
  jet := orbitJetPath A hA
  jet_eq := orbitJetPath_eq A hA f hf
  bound n := ‖spatialJetPath A hA n‖
  bound_nonneg n := norm_nonneg _
  bounded n a t := by
    change ‖iteratedFDeriv ℝ n (fun b : Space => EulerLpTranslation.translation b (f t)) a‖ ≤ _
    rw [hf t]
    exact ((A t).norm_iteratedFDeriv_translation_le n a).trans
      ((spatialJetPath A hA n).norm_coe_le_norm t)

include hA hf

/-- Literal smooth forcing slices with continuous spatial L² jets have a
genuinely smooth translation orbit in the uniform time norm. -/
theorem forcing_translation_contDiff : ContDiff ℝ ∞ (fun a : Space => translate a f) :=
  (forcingFamily A hA f hf).contDiff_field

/-- Every actual orbit derivative is controlled by the original uniform-time
ordinary L² spatial derivative with constant one. -/
theorem forcing_translation_jet_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => translate b f) a‖ ≤ ‖spatialJetPath A hA n‖ :=
  (forcingFamily A hA f hf).norm_iteratedFDeriv_field_le n a

end EulerContinuousForcing
end
end EulerChunkUnit


