-- Prove2me | Definitions.hex_ae.hex_fc.Def_EulerChunk3641_012ea2
-- name    : EulerChunk3641_012ea2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:26:49.299835+00:00
-- url     : https://prove2.me/theorems/aefc4dc4-a0be-566a-9681-0305ce45a797
-- title:
--   EulerChunk3641_012ea2
-- statement:
--   EulerChunk3641_012ea2 is the next chunk in the Euler comparator development, following the published chunk 012db2. It continues the analytic construction involving slopes, derivatives, and manifold structure used in the Euler chunk sequence, with the same statements and proofs as the staged chunk 012ea apart from the updated predecessor import.
-- source:
--   Local v4.33.1 port; see handoffs/euler/012ea2/chunk_012ea2.lean (gate run165).

import Definitions.hex_54.hex_b8.Def_EulerChunk3641_012db2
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

/-!
# Actual uniform-time acceleration in fixed Sobolev word blocks

The genuine continuous Gram solve incurs one factorial shift at the original
radius. Time endpoint values are included in the continuous-path norm.
-/

noncomputable section

namespace EulerContinuousAccelerationSobolev

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousPathCalculus
  EulerContinuousPathComposition EulerContinuousGramPath EulerContinuousGramAcceleration
  EulerContinuousAccelerationForcing EulerContinuousAccelerationGevrey
  EulerTimeLpGramSobolev EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {P U E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

theorem forcing_block_bound (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (T : ℝ) (Q Q₁ : P → C(Icc (0 : ℝ) T,U →L[ℝ] E))
    (f : P → C(Icc (0 : ℝ) T,E)) (v : P → C(Icc (0 : ℝ) T,U))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (Rc R C₀ C₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n x, block directions q f n x ≤ Cf*majorant R d n)
    (hbv : ∀ n x, block directions q v n x ≤ Cv*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (forcing Q Q₁ f v) n x ≤
      accelerationBlockAmplitude ι q Rc C₀ C₁ Cf Cv*majorant R d n := by
  have hAdj := contDiff_adjoint Q hQ
  exact block_acceleration_forcing_of_tensor directions hd q
    (fun y => multiplier (adjointMap (Q y))) (fun y => multiplier (Q₁ y)) f v
    (contDiff_multiplier (fun y => adjointMap (Q y)) hAdj)
    (contDiff_multiplier Q₁ hQ₁) hf hv Rc R C₀ C₁ Cf Cv hRc hRcR hC₀ hC₁ hCf hCv
    (multiplier_bound (fun y => adjointMap (Q y)) hAdj Rc C₀ hRc hC₀ 0
      (EulerContinuousPathComposition.adjoint_bound Q hQ Rc C₀ hRc hC₀ 0 hbQ))
    (multiplier_bound Q₁ hQ₁ Rc C₁ hRc hC₁ 0 hbQ₁) d hbf hbv n x

/-- The actual acceleration path has one more grade in the same fixed
Sobolev order; there is no additional conversion of external words. -/
theorem acceleration_block_bound (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (T : ℝ) (Q Q₁ : P → C(Icc (0 : ℝ) T,U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x t w, c*‖w‖^2 ≤ ‖Q x t w‖^2)
    (v : P → C(Icc (0 : ℝ) T,U)) (f : P → C(Icc (0 : ℝ) T,E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f)
    (Rc R C₀ C₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hR : 2*gramBlockCost ι q c Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf Cv)*
      (sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n x, block directions q f n x ≤ Cf*majorant R d n)
    (hbv : ∀ n x, block directions q v n x ≤ Cv*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q
      (fun y => accelerationPath T (Q y) (Q₁ y) c hc (hLower y) (v y) (f y)) n x ≤
      majorant R (d+1) n := by
  have hs := EulerContinuousGramSobolev.solution_block_gevrey directions hd q T Q c hc hLower
    hQ Rc C₀ hRc hC₀ hbQ (forcing Q Q₁ f v) (forcing_contDiff Q Q₁ f v hQ hQ₁ hf hv)
    (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf Cv) R
    (accelerationBlockAmplitude_nonneg q Rc C₀ C₁ Cf Cv hRc hC₀ hC₁ hCf hCv) hR d
    (forcing_block_bound directions hd q T Q Q₁ f v hQ hQ₁ hf hv
      Rc R C₀ C₁ Cf Cv hRc hRcR hC₀ hC₁ hCf hCv hbQ hbQ₁ d hbf hbv) n x
  exact (congrArg (fun g : P → C(Icc (0 : ℝ) T,U) => block directions q g n x)
    (acceleration_eq_solve T Q Q₁ c hc hLower v f)).trans_le hs

end EulerContinuousAccelerationSobolev
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual spatial orbits of continuous mean acceleration

The ordinary solenoidal Gram inverse commutes with simultaneous translation
of its data. This identifies the parameterized continuous solve with the
genuine spatial orbit of the acceleration, including endpoint times.
-/

noncomputable section

namespace EulerMeanContinuousSobolev

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanVariationalInverse
  EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath EulerMeanGramTranslation
  EulerMeanFixedCoefficientRegularity EulerMeanFixedCoefficientGevrey
  EulerContinuousGramAcceleration EulerContinuousAccelerationGevrey
  EulerTimeLpGramGevrey EulerGevrey EulerMeanContinuousAcceleration
  EulerParameterWordGevrey EulerTimeLpGramSobolev
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance

variable (T : ℝ) (F F₁ : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2))
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
  (v : C(Icc (0 : ℝ) T,solenoidalSpace)) (f : C(Icc (0 : ℝ) T,L2))

theorem meanAccelerationPath_translation_block_gevrey
    {ι : Type*} [Fintype ι] (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a v))
    (hf : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a f))
    (Rc R CF CF₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hstrong : 2*gramBlockCost ι q c Rc CF (accelerationBlockAmplitude ι q Rc CF CF₁ Cf Cv)*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    (d : ℕ)
    (hfb : ∀ n a, block directions q (fun b : Space => pathTranslation T b f) n a ≤ Cf*majorant R d n)
    (hvb : ∀ n a, block directions q (fun b : Space => coordinatePathTranslation T b v) n a ≤ Cv*majorant R d n)
    (n : ℕ) (a : Space) :
    block directions q (fun b : Space =>
      coordinatePathTranslation T b (meanAccelerationPath T F F₁ c hc hLower v f)) n a ≤
      majorant R (d+1) n := by
  have hs := EulerContinuousAccelerationSobolev.acceleration_block_bound directions hd q T
    (fun a : Space => solenoidalFrame T (translatePath T a F))
    (fun a : Space => solenoidalFrame T (translatePath T a F₁))
    c hc (translatedFrame_lower T F c hLower)
    (fun a : Space => coordinatePathTranslation T a v) (fun a : Space => pathTranslation T a f)
    (contDiff_solenoidalFrame T (fun a => translatePath T a F) hF)
    (contDiff_solenoidalFrame T (fun a => translatePath T a F₁) hF₁) hv hf
    Rc R CF CF₁ Cf Cv hRc hRcR hCF hCF₁ hCf hCv hstrong
    (solenoidalFrame_bound T (fun b => translatePath T b F) hF Rc CF hRc hCF 0 hFb)
    (solenoidalFrame_bound T (fun b => translatePath T b F₁) hF₁ Rc CF₁ hRc hCF₁ 0 hF₁b)
    d hfb hvb n a
  exact (congrArg (fun g : Space → C(Icc (0 : ℝ) T,solenoidalSpace) => block directions q g n a)
    (meanAccelerationPath_orbit_eq T F F₁ c hc hLower v f)).trans_le hs

end EulerMeanContinuousSobolev
end
end EulerChunkUnit

section EulerChunkUnit

/-! Direct two-input linear bounds for genuine fixed Sobolev word blocks. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E F G ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem wordDerivative_pair (directions : ι → P) (f : P → E) (g : P → F)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {n : ℕ} (w : Fin n → ι) (x : P) :
    wordDerivative directions (fun y => (f y,g y)) w x =
      (wordDerivative directions f w x,wordDerivative directions g w x) := by
  apply Prod.ext
  · exact (wordDerivative_comp_clm directions (fst ℝ E F)
      (fun y => (f y,g y)) (hf.prodMk hg) w x).symm
  · exact (wordDerivative_comp_clm directions (snd ℝ E F)
      (fun y => (f y,g y)) (hf.prodMk hg) w x).symm

theorem wordDerivative_linear_pair (directions : ι → P) (L : (E × F) →L[ℝ] G)
    (f : P → E) (g : P → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {n : ℕ} (w : Fin n → ι) (x : P) :
    wordDerivative directions (fun y => L (f y,g y)) w x =
      L (wordDerivative directions f w x,wordDerivative directions g w x) :=
  (wordDerivative_comp_clm directions L (fun y => (f y,g y)) (hf.prodMk hg) w x).trans
    (congrArg L (wordDerivative_pair directions f g hf hg w x))

variable [Fintype ι]

theorem wordSum_linear_pair_le (directions : ι → P) (L : (E × F) →L[ℝ] G)
    (a b : ℝ) (hL : ∀ p q, ‖L (p,q)‖ ≤ a*‖p‖+b*‖q‖)
    (f : P → E) (g : P → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : P) :
    wordSum directions (fun y => L (f y,g y)) n x ≤
      a*wordSum directions f n x+b*wordSum directions g n x := by
  unfold wordSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [wordDerivative_linear_pair directions L f g hf hg w x]
  exact hL _ _

theorem baseSize_linear_pair_le (directions : ι → P) (q : ℕ) (L : (E × F) →L[ℝ] G)
    (a b : ℝ) (hL : ∀ p r, ‖L (p,r)‖ ≤ a*‖p‖+b*‖r‖)
    (f : P → E) (g : P → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : P) :
    baseSize directions q (fun y => L (f y,g y)) x ≤
      a*baseSize directions q f x+b*baseSize directions q g x := by
  unfold baseSize
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun k _ => wordSum_linear_pair_le directions L a b hL f g hf hg k x)

theorem block_linear_pair_le (directions : ι → P) (q : ℕ) (L : (E × F) →L[ℝ] G)
    (a b : ℝ) (hL : ∀ p r, ‖L (p,r)‖ ≤ a*‖p‖+b*‖r‖)
    (f : P → E) (g : P → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : P) :
    block directions q (fun y => L (f y,g y)) n x ≤
      a*block directions q f n x+b*block directions q g n x := by
  unfold block
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have he : wordDerivative directions (fun y => L (f y,g y)) w =
      fun y => L (wordDerivative directions f w y,wordDerivative directions g w y) :=
    funext (wordDerivative_linear_pair directions L f g hf hg w)
  rw [he]
  exact baseSize_linear_pair_le directions q L a b hL
    (wordDerivative directions f w) (wordDerivative directions g w)
    (wordDerivative_contDiff directions f hf w) (wordDerivative_contDiff directions g hg w) x

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Uniform-time reconstruction preserves fixed Sobolev word blocks

Time reconstruction is a fixed bounded linear map. Therefore it commutes
with every external and base spatial word and costs no derivative shift.
-/

noncomputable section

namespace EulerTimeH1SobolevReconstruction

open Set ContinuousLinearMap EulerTimeLp EulerTimeH1Reconstruction
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T E) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ (TimeLp T E) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,E) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,E) := inferInstance

/-- The exact finite Sobolev block is bounded by the blocks of the L² value
and its genuine L² time derivative. -/
theorem reconstruction_block_le (directions : ι → P) (q : ℕ)
    (T : ℝ) (hT : 0 < T) (p v : P → TimeLp T E)
    (hp : ContDiff ℝ ∞ p) (hv : ContDiff ℝ ∞ v) (n : ℕ) (x : P) :
    block directions q (fun y => reconstruction T hT.le (p y,v y)) n x ≤
      (T⁻¹*Real.sqrt T)*block directions q p n x+
        (2*Real.sqrt T)*block directions q v n x :=
  block_linear_pair_le (P := P) (E := TimeLp T E) (F := TimeLp T E)
    (G := C(Icc (0 : ℝ) T,E)) directions q (reconstruction (E := E) T hT.le)
    (T⁻¹*Real.sqrt T) (2*Real.sqrt T) (reconstruction_norm_le (E := E) T hT) p v hp hv n x

/-- Uniform time evaluation spends neither a spatial derivative nor an
external factorial shift and preserves the original radius. -/
theorem reconstruction_block_gevrey (directions : ι → P) (q : ℕ)
    (T : ℝ) (hT : 0 < T) (p v : P → TimeLp T E)
    (hp : ContDiff ℝ ∞ p) (hv : ContDiff ℝ ∞ v)
    (R C D : ℝ) (d : ℕ)
    (hbp : ∀ n x, block directions q p n x ≤ C*majorant R d n)
    (hbv : ∀ n x, block directions q v n x ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (fun y => reconstruction T hT.le (p y,v y)) n x ≤
      (T⁻¹*Real.sqrt T*C+2*Real.sqrt T*D)*majorant R d n := by
  have hp0 : 0 ≤ T⁻¹*Real.sqrt T := by positivity
  have hv0 : 0 ≤ 2*Real.sqrt T := by positivity
  exact (reconstruction_block_le directions q T hT p v hp hv n x).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (hbp n x) hp0)
      (mul_le_mul_of_nonneg_left (hbv n x) hv0)).trans_eq (by ring))

end EulerTimeH1SobolevReconstruction
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine mean time traces and physical fields in fixed Sobolev word blocks

The fixed time reconstruction and actual frame products preserve the input
radius. No conversion of forcing or solution tensors is used.
-/

noncomputable section

namespace EulerMeanTimeSobolev

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanOperatorTranslation EulerMeanVariationalInverse
  EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath EulerMeanContinuousPhysical
  EulerMeanFixedCoefficientRegularity EulerMeanFixedCoefficientGevrey
  EulerContinuousTimeIntegral EulerContinuousPathCalculus EulerGevrey
  EulerParameterWordGevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance

/-- Multiplication by the genuine mean frame preserves the fixed base order
and the external radius. Its coefficient cost is paid once. -/
theorem framePathApply_translation_block_gevrey {ι : Type*} [Fintype ι]
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (T : ℝ) (F : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2))
    (v : C(Icc (0 : ℝ) T,solenoidalSpace))
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hv : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a v))
    (Rc R CF Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCv : 0 ≤ Cv) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hvb : ∀ n a, block directions q (fun b : Space => coordinatePathTranslation T b v) n a ≤ Cv*majorant R d n)
    (n : ℕ) (a : Space) :
    block directions q (fun b : Space => pathTranslation T b (multiplier (solenoidalFrame T F) v)) n a ≤
      (3*sobolevCoefficientAmplitude ι q Rc CF*Cv)*majorant R d n := by
  let Q := fun b : Space => solenoidalFrame T (translatePath T b F)
  let A := fun b : Space => multiplier (Q b)
  have hQ : ContDiff ℝ ∞ Q := contDiff_solenoidalFrame T (fun b => translatePath T b F) hF
  have hA : ContDiff ℝ ∞ A := contDiff_multiplier Q hQ
  have hbA := multiplier_bound Q hQ Rc CF hRc hCF 0
    (solenoidalFrame_bound T (fun b => translatePath T b F) hF Rc CF hRc hCF 0 hFb)
  have hcA := coefficientBlock_of_tensor_bound directions hd q A hA Rc CF hRc hCF hbA
  have hs := block_clm_apply_gevrey directions q A (fun b => coordinatePathTranslation T b v)
    hA hv (sobolevCoefficientRadius ι Rc) R (sobolevCoefficientAmplitude ι q Rc CF) Cv
    (sobolevCoefficientRadius_nonneg Rc hRc) hRcR
    (sobolevCoefficientAmplitude_nonneg q Rc CF hRc hCF) hCv hcA d hvb n a
  exact (congrArg (fun g : Space → C(Icc (0 : ℝ) T,L2) => block directions q g n a)
    (framePathApply_orbit_eq T F v)).trans_le hs

end EulerMeanTimeSobolev

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanTimeTranslation
  EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath
  EulerMeanContinuousPhysical EulerMeanContinuousAcceleration EulerMeanTimeSobolev
  EulerContinuousTimeIntegral EulerTimeH1SobolevReconstruction EulerTimeLp EulerVolterraConvolution
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The actual H¹ coordinate trace preserves all external/base spatial words. -/
theorem coordinateVelocityPath_translation_block_gevrey {ι : Type*} [Fintype ι]
    (directions : ι → Space) (q : ℕ) (hTpos : 0 < T)
    (hv : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.acceleration))
    (R Cv Ca : ℝ) (d : ℕ)
    (hvb : ∀ n a, block directions q (fun b : Space => timeSolenoidalTranslation T b s.velocityLp) n a ≤ Cv*majorant R d n)
    (hab : ∀ n a, block directions q (fun b : Space => timeSolenoidalTranslation T b s.acceleration) n a ≤ Ca*majorant R d n)
    (n : ℕ) (a : Space) :
    block directions q (fun b : Space => coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤
      (T⁻¹*Real.sqrt T*Cv+2*Real.sqrt T*Ca)*majorant R d n :=
  (congrArg (fun g : Space → C(Icc (0 : ℝ) T,solenoidalSpace) => block directions q g n a)
    (s.coordinateVelocityPath_orbit_eq hTpos)).trans_le
      (reconstruction_block_gevrey directions q T hTpos
        (fun b : Space => timeSolenoidalTranslation T b s.velocityLp)
        (fun b : Space => timeSolenoidalTranslation T b s.acceleration) hv ha R Cv Ca d hvb hab n a)

/-- The continuous physical velocity is the literal frame product at every time. -/
theorem continuousVelocity_eq_frame (hTpos : 0 < T)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t) :
    s.continuousVelocity = multiplier (solenoidalFrame T F) s.coordinateVelocityPath := by
  apply ContinuousMap.ext
  intro t
  exact (s.continuousVelocity_eq_physicalPath hTpos hF t).trans
    (congrArg (fun r : Icc (0 : ℝ) T => F r (s.velocity t : L2))
      (projIcc_of_mem hT t.property))

/-- The actual physical time derivative is bounded by its two real frame
products, in exactly the same fixed Sobolev blocks. -/
theorem classicalPhysicalDerivative_translation_block_gevrey {ι : Type*} [Fintype ι]
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (c : ℝ) (hc : 0 < c) (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    (fC : C(Icc (0 : ℝ) T,L2))
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a s.coordinateVelocityPath))
    (ha : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)))
    (Rc R CF CF₁ Cv Ca : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    (hvb : ∀ n a, block directions q (fun b : Space => coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤ Cv*majorant R d n)
    (hab : ∀ n a, block directions q (fun b : Space => coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) n a ≤ Ca*majorant R d n)
    (n : ℕ) (a : Space) :
    block directions q (fun b : Space => pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) n a ≤
      (3*(sobolevCoefficientAmplitude ι q Rc CF₁*Cv+
        sobolevCoefficientAmplitude ι q Rc CF*Ca))*majorant R d n := by
  have he : (fun b : Space => pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) =
      (fun b : Space => pathTranslation T b (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath)) +
      (fun b : Space => pathTranslation T b (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC))) := by
    funext b
    exact (congrArg (pathTranslation T b) (s.classicalPhysicalDerivative_eq_products c hc hLower fC)).trans
      ((pathTranslation T b).map_add _ _)
  have hb := block_add_gevrey directions q
    (fun b : Space => pathTranslation T b (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath))
    (fun b : Space => pathTranslation T b (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC)))
    (framePathApply_translation_contDiff T F₁ s.coordinateVelocityPath hF₁ hv)
    (framePathApply_translation_contDiff T F (s.classicalAcceleration c hc hLower fC) hF ha)
    R (3*sobolevCoefficientAmplitude ι q Rc CF₁*Cv) (3*sobolevCoefficientAmplitude ι q Rc CF*Ca) d
    (framePathApply_translation_block_gevrey directions hd q T F₁ s.coordinateVelocityPath
      hF₁ hv Rc R CF₁ Cv hRc hRcR hCF₁ hCv d hF₁b hvb)
    (framePathApply_translation_block_gevrey directions hd q T F (s.classicalAcceleration c hc hLower fC)
      hF ha Rc R CF Ca hRc hRcR hCF hCa d hFb hab) n a
  rw [he]
  exact hb.trans_eq (by ring)

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual continuous mean pressure residual

The residual is constructed from the genuine continuous Gram acceleration.
Its F-adjoint lies in the ordinary closed gradient space at every time.
The true physical equation and fixed-Sobolev estimates hold in the same
continuous path space, including the interval endpoints.
-/

noncomputable section

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanTimeTranslation EulerMeanOperatorTranslation
  EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath EulerMeanContinuousPhysical
  EulerMeanTimeSobolev EulerContinuousTimeIntegral EulerContinuousGramAcceleration
  EulerTransverseGramInverse EulerTimeLp EulerVolterraConvolution
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)
  (c : ℝ) (hc : 0 < c) (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
  (fC : C(Icc (0 : ℝ) T,L2))

/-- The physical pressure force in the actual continuous strong equation. -/
def pressurePath : C(Icc (0 : ℝ) T,L2) :=
  fC-multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC)-
    (2 : ℝ) • multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath

/-- The projected equation forces the actual pullback residual to be a gradient
at every time, not just almost everywhere in time. -/
theorem pressurePath_gradient (t : Icc (0 : ℝ) T) :
    (F t).adjoint (s.pressurePath c hc hLower fC t) ∈ gradientSpace := by
  have hg := accelerationPath_equation T (solenoidalFrame T F) (solenoidalFrame T F₁)
    c hc hLower s.coordinateVelocityPath fC t
  have hz : (solenoidalFrame T F t).adjoint (s.pressurePath c hc hLower fC t) = 0 := by
    have he : s.pressurePath c hc hLower fC t =
        fC t-(2 : ℝ) • solenoidalFrame T F₁ t (s.coordinateVelocityPath t)-
          solenoidalFrame T F t (s.classicalAcceleration c hc hLower fC t) := by
      change fC t-solenoidalFrame T F t (s.classicalAcceleration c hc hLower fC t)-
        (2 : ℝ) • solenoidalFrame T F₁ t (s.coordinateVelocityPath t) = _
      abel
    exact (congrArg (solenoidalFrame T F t).adjoint he).trans
      (((solenoidalFrame T F t).adjoint.map_sub _ _).trans (sub_eq_zero.mpr hg.symm))
  apply (solenoidalProjection_eq_zero_iff _).1
  have hh := congrArg (fun z : solenoidalSpace => (z : L2)) hz
  exact (congrArg (fun G : L2 →L[ℝ] solenoidalSpace =>
    (G (s.pressurePath c hc hLower fC t) : L2)) (solenoidalFrame_adjoint T F t)).symm.trans hh

/-- The physical pressure force is exactly f-B_t-MB for the given actual
coefficient relation F_t=MF. -/
theorem pressurePath_equation (hTpos : 0 < T)
    (hFTime : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (M : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2))
    (hMF : ∀ t v, F₁ t v = M t (F t v)) (t : Icc (0 : ℝ) T) :
    s.classicalPhysicalDerivative c hc hLower fC t+M t (s.continuousVelocity t)+
      s.pressurePath c hc hLower fC t = fC t := by
  rw [s.continuousVelocity_eq_frame hTpos hFTime]
  change F₁ t (s.coordinateVelocityPath t : L2)+
    F t (s.classicalAcceleration c hc hLower fC t : L2)+
    M t (F t (s.coordinateVelocityPath t : L2))+
    (fC t-F t (s.classicalAcceleration c hc hLower fC t : L2)-
      (2 : ℝ) • F₁ t (s.coordinateVelocityPath t : L2)) = fC t
  rw [← hMF]
  simp only [two_smul]
  abel

/-- The actual spatial orbit of the pressure force has the literal residual formula. -/
theorem pressurePath_orbit_eq :
    (fun a : Space => pathTranslation T a (s.pressurePath c hc hLower fC)) =
      (fun a : Space => pathTranslation T a fC)-
      (fun a : Space => pathTranslation T a (multiplier (solenoidalFrame T F)
        (s.classicalAcceleration c hc hLower fC)))-
      (fun a : Space => (2 : ℝ) • pathTranslation T a
        (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath)) := by
  funext a
  simp only [pressurePath, map_sub, map_smul, Pi.sub_apply]

/-- Known actual field and coefficient orbits imply pressure-force regularity. -/
theorem pressurePath_translation_contDiff
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a s.coordinateVelocityPath))
    (ha : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)))
    (hfC : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a fC)) :
    ContDiff ℝ ∞ (fun a : Space => pathTranslation T a (s.pressurePath c hc hLower fC)) := by
  rw [s.pressurePath_orbit_eq c hc hLower fC]
  exact (hfC.sub (framePathApply_translation_contDiff T F _ hF ha)).sub
    ((framePathApply_translation_contDiff T F₁ _ hF₁ hv).const_smul 2)

/-- The actual physical pressure gradient costs no further factorial shift. -/
theorem pressurePath_translation_block_gevrey {ι : Type*} [Fintype ι]
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a s.coordinateVelocityPath))
    (ha : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)))
    (hfC : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a fC))
    (Rc R CF CF₁ Cf Cv Ca : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    (hfb : ∀ n a, block directions q (fun b : Space => pathTranslation T b fC) n a ≤ Cf*majorant R d n)
    (hvb : ∀ n a, block directions q (fun b : Space => coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤ Cv*majorant R d n)
    (hab : ∀ n a, block directions q (fun b : Space => coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) n a ≤ Ca*majorant R d n)
    (n : ℕ) (a : Space) :
    block directions q (fun b : Space => pathTranslation T b (s.pressurePath c hc hLower fC)) n a ≤
      (Cf+3*sobolevCoefficientAmplitude ι q Rc CF*Ca+
        6*sobolevCoefficientAmplitude ι q Rc CF₁*Cv)*majorant R d n := by
  have hbA := framePathApply_translation_block_gevrey directions hd q T F _ hF ha
    Rc R CF Ca hRc hRcR hCF hCa d hFb hab
  have hbV := framePathApply_translation_block_gevrey directions hd q T F₁ _ hF₁ hv
    Rc R CF₁ Cv hRc hRcR hCF₁ hCv d hF₁b hvb
  have hb2V (k b) : block directions q (fun x : Space => (2 : ℝ) • pathTranslation T x
      (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath)) k b ≤
        (6*sobolevCoefficientAmplitude ι q Rc CF₁*Cv)*majorant R d k := by
    have hh := block_smul_gevrey directions q 2 _
      (framePathApply_translation_contDiff T F₁ _ hF₁ hv) R
      (3*sobolevCoefficientAmplitude ι q Rc CF₁*Cv) d hbV k b
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    convert hh using 1
    ring
  have hbsub := block_sub_gevrey directions q _ _ hfC
    (framePathApply_translation_contDiff T F _ hF ha)
    R Cf (3*sobolevCoefficientAmplitude ι q Rc CF*Ca) d hfb hbA
  rw [s.pressurePath_orbit_eq c hc hLower fC]
  exact block_sub_gevrey directions q _ _
    (hfC.sub (framePathApply_translation_contDiff T F _ hF ha))
    ((framePathApply_translation_contDiff T F₁ _ hF₁ hv).const_smul 2)
    R (Cf+3*sobolevCoefficientAmplitude ι q Rc CF*Ca)
    (6*sobolevCoefficientAmplitude ι q Rc CF₁*Cv) d hbsub hb2V n a

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit


