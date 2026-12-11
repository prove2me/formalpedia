-- Prove2me | Definitions.hex_36.hex_9d.Def_EulerChunk3641_015fbu
-- name    : EulerChunk3641_015fbu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:14:31.985682+00:00
-- url     : https://prove2.me/theorems/369daa7a-74b7-52f5-8999-ce6bcd203044
-- title:
--   EulerChunk3641_015fbu
-- statement:
--   EulerChunk3641_015fbu is a chunk in the Euler development, the 015fb successor importing only the published Def_EulerChunk3641_015fau module. It develops the same-radius fixed-Sobolev estimates for the actual transverse history, gathering the quantitative orbit bounds needed for the cylinder field argument.

import Definitions.hex_77.hex_a4.Def_EulerChunk3641_015fau
section EulerChunkUnit

/-!
# Same-radius fixed-Sobolev estimates for the actual transverse history

The finite base order stays inside each external word. Only coefficient
tensor bounds are converted to word sums; forcing and solution use the same
external radius and base order. The recurrence is applied to the actual
coercive inverse, with its proved polynomial norm bound.
-/

noncomputable section

namespace EulerTransverseFixedSobolev

open Set ContinuousLinearMap InnerProductSpace EulerTimeLp EulerVolterraConvolution
  EulerTimeH1FrameTransport EulerTransverseFixedSpaceInverse EulerTransverseParameterRegularity
  EulerTransverseCoefficientGevrey EulerTransverseGevreyInverse EulerCoerciveProjection
  EulerTransverseGramInverse EulerOperatorGevreyCalculus EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

def forcingBlockAmplitude (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ Cf : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q Rc (T*derivativeCost T C₀ C₁)*Cf

def blockCost (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ CH c Cf : ℝ) : ℝ :=
  inverseBlockCost ι q (inverseCost T C₀ C₁ c) Rc (formCost T C₀ C₁ CH)
    (forcingBlockAmplitude ι q T Rc C₀ C₁ Cf)

theorem forcingBlockAmplitude_nonneg (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ Cf : ℝ)
    (hT : 0 ≤ T) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf) :
    0 ≤ forcingBlockAmplitude ι q T Rc C₀ C₁ Cf := by
  have hb := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc (T*derivativeCost T C₀ C₁)
    hRc (by unfold derivativeCost; positivity)
  unfold forcingBlockAmplitude
  positivity

theorem blockCost_one_le (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ CH c Cf : ℝ)
    (hT : 0 ≤ T) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf) : 1 ≤ blockCost ι q T Rc C₀ C₁ CH c Cf := by
  have hI : 0 ≤ inverseCost T C₀ C₁ c := by unfold inverseCost; positivity
  have hC : 0 ≤ formCost T C₀ C₁ CH := by unfold formCost; positivity
  have hA := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc _ hRc hC
  have hB := forcingBlockAmplitude_nonneg ι q T Rc C₀ C₁ Cf hT hRc hC₀ hC₁ hCf
  have hS := sobolevInverseCost_nonneg (inverseCost T C₀ C₁ c)
    (sobolevCoefficientAmplitude ι q Rc (formCost T C₀ C₁ CH)) hI hA q
  unfold blockCost inverseBlockCost
  linarith [mul_nonneg hS (add_nonneg hA hB)]

variable {X U E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

/-- The actual weak forcing pullback has coefficient-only tensor bounds. -/
theorem forcingOperator_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : X → C(Icc (0 : ℝ) T,U →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (Rc C₀ C₁ : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)
    (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (fun y => -(fixedFramePrimitive T hT (Q y) (Q₁ y)).adjoint) x‖ ≤
      (T*derivativeCost T C₀ C₁)*majorant Rc 0 n :=
  neg_bound (fun y => (fixedFramePrimitive T hT (Q y) (Q₁ y)).adjoint)
    Rc (T*derivativeCost T C₀ C₁) 0
    (adjoint_bound (fun y => fixedFramePrimitive T hT (Q y) (Q₁ y))
      (contDiff_fixedFramePrimitive T hT Q Q₁ hQ hQ₁)
      Rc (T*derivativeCost T C₀ C₁) hRc (by unfold derivativeCost; positivity) 0
      (fixedFramePrimitive_bound T hT Q Q₁ hQ hQ₁ Rc C₀ C₁ hRc hC₀ hC₁ hbQ hbQ₁)) n x

variable (directions : ι → X) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : X → C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (H : X → C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hPotential : ∀ x t v, ⟪H x t v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2)
  (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁) (hH : ContDiff ℝ ∞ H)
  (Rc C₀ C₁ CH Cf R : ℝ) (hRc : 0 ≤ Rc)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)
  (hbH : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH*majorant Rc 0 n)
  (hR : 2*blockCost ι q T Rc C₀ C₁ CH c Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R)

include hdir hQ hQ₁ hH hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hR

/-- The genuine zero-trace coordinate solver gains one factorial shift at
the identical external radius and fixed base Sobolev order. -/
theorem solver_block_gevrey (f : X → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y => fixedFrameSolver T hT (Q y) (Q₁ y) (H y)
      c hc (hLower y) (hd y) K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d+1) n := by
  let A := fun y => fixedFrameOperator T hT (Q y) (Q₁ y) (H y)
  let δ := fun y => fixedCoercivity T (Q y) (Q₁ y) c
  let J := fun y => -(fixedFramePrimitive T hT (Q y) (Q₁ y)).adjoint
  let v := fun y => fixedFrameSolver T hT (Q y) (Q₁ y) (H y)
    c hc (hLower y) (hd y) K hK (hPotential y) hsmall (f y)
  let rhs := fun y => J y (f y)
  have hδ (y : X) : 0 < δ y := fixedCoercivity_pos T hT (Q y) (Q₁ y) c hc
  have hco (y : X) (u : zeroTraceDerivatives (U := U) T hT) :
      δ y*‖u‖^2 ≤ ⟪A y u,u⟫_ℝ :=
    fixedFrameOperator_coercive T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall u
  let inv := fun y => coerciveInverse (A y) (δ y) (hδ y) (hco y)
  have hA : ContDiff ℝ ∞ A := contDiff_fixedFrameOperator T hT Q Q₁ H hQ hQ₁ hH
  have hJ : ContDiff ℝ ∞ J :=
    (contDiff_adjoint (contDiff_fixedFramePrimitive T hT Q Q₁ hQ hQ₁)).neg
  have hv : ContDiff ℝ ∞ v := contDiff_fixedFrameSolution T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ hH f hf
  have hrhs : ContDiff ℝ ∞ rhs := hJ.clm_apply hf
  have heq (y : X) : A y (v y) = rhs y :=
    operator_inverse_apply (A y) (δ y) (hδ y) (hco y) (rhs y)
  have hinv (y : X) : ‖inv y‖ ≤ inverseCost T C₀ C₁ c := by
    apply (coerciveInverse_norm_le (A y) (δ y) (hδ y) (hco y)).trans
    apply fixedCoercivity_inv_le T hT (Q y) (Q₁ y) c hc C₀ C₁
    · simpa only [norm_iteratedFDeriv_zero,majorant,Nat.add_zero,pow_zero,
        Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using hbQ 0 y
    · simpa only [norm_iteratedFDeriv_zero,majorant,Nat.add_zero,pow_zero,
        Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using hbQ₁ 0 y
  have hCA : 0 ≤ formCost T C₀ C₁ CH := by unfold formCost; positivity
  have hCJ : 0 ≤ T*derivativeCost T C₀ C₁ := by unfold derivativeCost; positivity
  have hJA : 0 ≤ sobolevCoefficientAmplitude ι q Rc (T*derivativeCost T C₀ C₁) :=
    sobolevCoefficientAmplitude_nonneg q Rc _ hRc hCJ
  have hM := blockCost_one_le ι q T Rc C₀ C₁ CH c Cf hT hRc hC₀ hC₁ hCH hCf
  have hr0 := sobolevCoefficientRadius_nonneg (ι := ι) Rc hRc
  have hrR : sobolevCoefficientRadius ι Rc ≤ R := by nlinarith
  have hAb (k y) : ‖iteratedFDeriv ℝ k A y‖ ≤ formCost T C₀ C₁ CH*majorant Rc 0 k :=
    fixedFrameOperator_bound T hT Q Q₁ H hQ hQ₁ hH Rc C₀ C₁ CH hRc hC₀ hC₁ hCH hbQ hbQ₁ hbH k y
  have hJb (k y) : ‖iteratedFDeriv ℝ k J y‖ ≤ (T*derivativeCost T C₀ C₁)*majorant Rc 0 k :=
    forcingOperator_bound T hT Q Q₁ hQ hQ₁ Rc C₀ C₁ hRc hC₀ hC₁ hbQ hbQ₁ k y
  have hJB (k y) : coefficientBlock directions q J k y ≤
      sobolevCoefficientAmplitude ι q Rc (T*derivativeCost T C₀ C₁)*
        majorant (sobolevCoefficientRadius ι Rc) 0 k :=
    coefficientBlock_of_tensor_bound directions hdir q J hJ Rc _ hRc hCJ hJb k y
  have hrhsb (k y) : block directions q rhs k y ≤
      forcingBlockAmplitude ι q T Rc C₀ C₁ Cf*majorant R d k :=
    block_clm_apply_gevrey directions q J f hJ hf (sobolevCoefficientRadius ι Rc) R
      (sobolevCoefficientAmplitude ι q Rc (T*derivativeCost T C₀ C₁)) Cf
      hr0 hrR hJA hCf hJB d hfb k y
  exact inverse_block_gevrey_of_tensor directions hdir q A v rhs hA hv hrhs heq inv
    (fun y u => inverse_operator_apply (A y) (δ y) (hδ y) (hco y) u)
    (inverseCost T C₀ C₁ c) Rc (formCost T C₀ C₁ CH) (forcingBlockAmplitude ι q T Rc C₀ C₁ Cf) R
    hRc hCA (forcingBlockAmplitude_nonneg ι q T Rc C₀ C₁ Cf hT hRc hC₀ hC₁ hCf)
    hinv hAb hR d hrhsb n x

/-- Forgetting the zero-trace subtype is a contraction, so the actual
coordinate L² velocity has the identical word estimate. -/
theorem velocityLp_block_gevrey (f : X → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y => EulerTransverseFixedEvolution.velocityLp T hT (Q y) (Q₁ y) (H y)
      c hc (hLower y) (hd y) K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d+1) n := by
  let v := fun y => fixedFrameSolver T hT (Q y) (Q₁ y) (H y)
    c hc (hLower y) (hd y) K hK (hPotential y) hsmall (f y)
  have hv : ContDiff ℝ ∞ v := contDiff_fixedFrameSolution T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ hH f hf
  have hb := solver_block_gevrey directions hdir q T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
    hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hR f hf d hfb n x
  have h := block_comp_clm_le directions q (zeroTraceDerivatives (U := U) T hT).subtypeL v hv n x
  apply h.trans
  exact (mul_le_mul_of_nonneg_right (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le
    (block_nonneg directions q v n x)).trans (by simpa only [one_mul] using hb)

end EulerTransverseFixedSobolev
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual projected acceleration in the same fixed Sobolev word blocks. -/

noncomputable section

namespace EulerTimeLpAccelerationSobolev

open Set ContinuousLinearMap EulerTimeLp EulerTimeLpAccelerationForcing
  EulerTimeLpGramInverse EulerTimeLpGramSobolev EulerVolterraConvolution
  EulerTransverseGramInverse EulerTimeLpCoefficientMap EulerTimeLpCoefficientGevrey
  EulerOperatorGevreyCalculus EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {P U E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

/-- The actual acceleration forcing retains the forcing/velocity grade and radius. -/
theorem forcing_block_bound (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (f : P → TimeLp T E) (v : P → TimeLp T U)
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
    block directions q (forcing T hT Q Q₁ f v) n x ≤
      accelerationBlockAmplitude ι q Rc C₀ C₁ Cf Cv*majorant R d n :=
  block_acceleration_forcing_of_tensor directions hd q
    (fun y => (timeMultiplier T hT (Q y)).adjoint)
    (fun y => timeMultiplier T hT (Q₁ y)) f v
    ((realAdjoint (U := TimeLp T U) (E := TimeLp T E)).contDiff.comp
      (contDiff_timeMultiplier T hT Q hQ))
    (contDiff_timeMultiplier T hT Q₁ hQ₁) hf hv Rc R C₀ C₁ Cf Cv hRc hRcR hC₀ hC₁ hCf hCv
    (adjoint_bound (fun y => timeMultiplier T hT (Q y)) (contDiff_timeMultiplier T hT Q hQ)
      Rc C₀ hRc hC₀ 0 (timeMultiplier_bound T hT Q hQ Rc C₀ hRc hC₀ 0 hbQ))
    (timeMultiplier_bound T hT Q₁ hQ₁ Rc C₁ hRc hC₁ 0 hbQ₁) d hbf hbv n x

/-- The genuine Gram solution adds one shift, with no change of radius or
fixed Sobolev order and no assumption about solution derivatives. -/
theorem solution_block_bound (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x t w, c*‖w‖^2 ≤ ‖Q x t w‖^2)
    (f : P → TimeLp T E) (v : P → TimeLp T U)
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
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
    block directions q (fun y => gramSolver T hT (Q y) c hc (hLower y)
      (forcing T hT Q Q₁ f v y)) n x ≤ majorant R (d+1) n :=
  gramSolution_block_gevrey directions hd q T hT Q c hc hLower hQ Rc C₀ hRc hC₀ hbQ
    (forcing T hT Q Q₁ f v) (forcing_contDiff T hT Q Q₁ f v hQ hQ₁ hf hv)
    (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf Cv) R
    (accelerationBlockAmplitude_nonneg q Rc C₀ C₁ Cf Cv hRc hC₀ hC₁ hCf hCv) hR d
    (forcing_block_bound directions hd q T hT Q Q₁ f v hQ hQ₁ hf hv Rc R C₀ C₁ Cf Cv
      hRc hRcR hC₀ hC₁ hCf hCv hbQ hbQ₁ d hbf hbv) n x

end EulerTimeLpAccelerationSobolev
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Same-radius history acceleration and time trace

The true fixed-Sobolev inverse estimate passes through the actual Gram
acceleration and bounded H¹ reconstruction. For continuous forcing the
continuous Gram formula gives the time-uniform acceleration as well.
All input and output external radii are identical.
-/

noncomputable section

namespace EulerFixedEvolutionSobolev

open Set ContinuousLinearMap InnerProductSpace EulerTimeLp EulerVolterraConvolution
  EulerTransverseFixedSobolev EulerTransverseFixedEvolution EulerTimeLpAccelerationSobolev
  EulerTimeLpGramSobolev EulerTimeH1Reconstruction EulerTimeH1SobolevReconstruction
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

def traceCost (T : ℝ) : ℝ := T⁻¹*Real.sqrt T+2*Real.sqrt T

theorem traceCost_nonneg (T : ℝ) (hT : 0 ≤ T) : 0 ≤ traceCost T := by
  unfold traceCost
  positivity

theorem weak_radius_bounds (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ CH c Cf R : ℝ)
    (hT : 0 ≤ T) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
    (hR : 2*blockCost ι q T Rc C₀ C₁ CH c Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R) :
    1 ≤ R ∧ sobolevCoefficientRadius ι Rc ≤ R := by
  have hM := blockCost_one_le ι q T Rc C₀ C₁ CH c Cf hT hRc hC₀ hC₁ hCH hCf
  have hRc0 := sobolevCoefficientRadius_nonneg (ι := ι) Rc hRc
  constructor <;> nlinarith

variable {X U E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (directions : ι → X) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : X → C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (H : X → C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hPotential : ∀ x t v, ⟪H x t v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2)
  (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁) (hH : ContDiff ℝ ∞ H)
  (Rc C₀ C₁ CH Cf R : ℝ) (hRc : 0 ≤ Rc)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)
  (hbH : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH*majorant Rc 0 n)
  (hRweak : 2*blockCost ι q T Rc C₀ C₁ CH c Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R)
  (hRstrong : 2*gramBlockCost ι q c Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1)*
    (sobolevCoefficientRadius ι Rc+1) ≤ R)

include hdir hQ hQ₁ hH hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong

/-- Actual L² acceleration has the second shift, in the same fixed Hq block. -/
theorem accelerationLp_block_gevrey (f : X → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y => accelerationLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d+2) n := by
  let v := fun y => velocityLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  have hv : ContDiff ℝ ∞ v := velocityLp_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ hH f hf
  obtain ⟨hR1,hRcR⟩ := weak_radius_bounds ι q T Rc C₀ C₁ CH c Cf R hT hRc hC₀ hC₁ hCH hCf hRweak
  have hbv (k y) : block directions q v k y ≤ 1*majorant R (d+1) k := by
    simpa only [one_mul] using velocityLp_block_gevrey directions hdir q T hT Q Q₁ H
      c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
      hbQ hbQ₁ hbH hRweak f hf d hfb k y
  have hbf (k y) : block directions q f k y ≤ Cf*majorant R (d+1) k :=
    (hfb k y).trans (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR1 d (d+1) k (by omega)) hCf)
  exact solution_block_bound directions hdir q T hT Q Q₁ c hc hLower f v hQ hQ₁ hf hv
    Rc R C₀ C₁ Cf 1 hRc hRcR hC₀ hC₁ hCf zero_le_one hRstrong hbQ hbQ₁ (d+1) hbf hbv n x

/-- The actual H¹ representative has a uniform-time block estimate with
the explicit time-trace cost, and no new external-radius factor. -/
theorem velocityPath_block_gevrey (hTpos : 0 < T)
    (f : X → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y => velocityPath T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (f y)) n x ≤ traceCost T*majorant R (d+2) n := by
  let v := fun y => velocityLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  let a := fun y => accelerationLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  have hv : ContDiff ℝ ∞ v := velocityLp_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ hH f hf
  have ha : ContDiff ℝ ∞ a := accelerationLp_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ hH f hf
  have hR1 := (weak_radius_bounds ι q T Rc C₀ C₁ CH c Cf R hT hRc hC₀ hC₁ hCH hCf hRweak).1
  have hbv (k y) : block directions q v k y ≤ 1*majorant R (d+2) k := by
    have hb := velocityLp_block_gevrey directions hdir q T hT Q Q₁ H
      c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
      hbQ hbQ₁ hbH hRweak f hf d hfb k y
    simpa only [one_mul] using hb.trans (majorant_mono_shift R hR1 (d+1) (d+2) k (by omega))
  have hba (k y) : block directions q a k y ≤ 1*majorant R (d+2) k := by
    simpa only [one_mul] using accelerationLp_block_gevrey directions hdir q T hT Q Q₁ H
      c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
      hbQ hbQ₁ hbH hRweak hRstrong f hf d hfb k y
  have h := reconstruction_block_gevrey directions q T hTpos v a hv ha R 1 1 (d+2) hbv hba n x
  change block directions q (fun y => reconstruction T hTpos.le (v y,a y)) n x ≤
    traceCost T*majorant R (d+2) n
  simpa only [mul_one,traceCost] using h

/-- A bounded continuous-time forcing family enters the actual time-L² space
with no amplitude loss on a source interval of length at most one. -/
theorem continuousVelocity_block_gevrey (hTpos : 0 < T) (hT1 : T ≤ 1)
    (f : X → C(Icc (0 : ℝ) T,E)) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y => velocityPath T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (pathLp T hT (f y))) n x ≤ traceCost T*majorant R (d+2) n := by
  have hsqrt : Real.sqrt T ≤ 1 := by simpa using Real.sqrt_le_sqrt hT1
  have hn : ‖pathLpOperator (E := E) T hT‖ ≤ 1 :=
    (EulerMeanTimeContinuousTranslation.pathLpOperator_norm_sqrt T hT).trans hsqrt
  let flp := fun y => pathLp T hT (f y)
  have hflp : ContDiff ℝ ∞ flp := (pathLpOperator (E := E) T hT).contDiff.comp hf
  have hb (k y) : block directions q flp k y ≤ Cf*majorant R d k :=
    (block_comp_clm_le directions q (pathLpOperator (E := E) T hT) f hf k y).trans
      ((mul_le_mul_of_nonneg_right hn (block_nonneg directions q f k y)).trans
        (by simpa only [one_mul] using hfb k y))
  exact velocityPath_block_gevrey directions hdir q T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
    hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong hTpos flp hflp d hb n x

/-- The genuine continuous Gram acceleration has the third shift; its norm
includes the endpoint needed for gluing the first-order evolution. -/
theorem classicalAcceleration_block_gevrey (hTpos : 0 < T) (hT1 : T ≤ 1)
    (hRuniform : 2*gramBlockCost ι q c Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf (traceCost T))*
      (sobolevCoefficientRadius ι Rc+1) ≤ R)
    (f : X → C(Icc (0 : ℝ) T,E)) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y => classicalAcceleration T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d+3) n := by
  let v := fun y => velocityPath T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (pathLp T hT (f y))
  have hv : ContDiff ℝ ∞ v := continuousVelocity_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ hH f hf
  obtain ⟨hR1,hRcR⟩ := weak_radius_bounds ι q T Rc C₀ C₁ CH c Cf R hT hRc hC₀ hC₁ hCH hCf hRweak
  have hbv (k y) : block directions q v k y ≤ traceCost T*majorant R (d+2) k :=
    continuousVelocity_block_gevrey directions hdir q T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
      hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong hTpos hT1 f hf d hfb k y
  have hbf (k y) : block directions q f k y ≤ Cf*majorant R (d+2) k :=
    (hfb k y).trans (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR1 d (d+2) k (by omega)) hCf)
  exact EulerContinuousAccelerationSobolev.acceleration_block_bound directions hdir q T Q Q₁ c hc hLower v f
    hQ hQ₁ hv hf Rc R C₀ C₁ Cf (traceCost T) hRc hRcR hC₀ hC₁ hCf (traceCost_nonneg T hT)
    hRuniform hbQ hbQ₁ (d+2) hbf hbv n x

end EulerFixedEvolutionSobolev
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine fixed-Sobolev bounds for the cylinder history inverse

The actual mixed translation orbit has identical fixed-base word norms at
every translation. Thus the forcing needs a bound only at zero. Coefficient
jets lift to L² operator paths with constant one, and the true fixed-space
inverse adds one shift while preserving the external radius.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerTimeLpBoundedMap EulerMeanCoefficients EulerTransverseFixedSobolev
  EulerParameterWordGevrey EulerGevrey
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

private local instance : NormedAddCommGroup (CylinderL2 P U) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P U) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance

omit [CompleteSpace U] [CompleteSpace E] in
theorem frameOrbit_bound (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent => (D.shifted b.1).frame P) a‖ ≤ C :=
  mixedOperatorPath_bound P D.Q hQ n C hb a

omit [CompleteSpace U] [CompleteSpace E] in
theorem frameDerivativeOrbit_bound (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q₁) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent => (D.shifted b.1).frameDerivative P) a‖ ≤ C :=
  mixedOperatorPath_bound P D.Q₁ hQ₁ n C hb a

omit [CompleteSpace U] [CompleteSpace E] in
theorem hessianOrbit_bound (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.H) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent => (D.shifted b.1).hessian P) a‖ ≤ C :=
  mixedOperatorPath_bound P D.H hH n C hb a

variable {ι : Type*} [Fintype ι]
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q))
  (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁))
  (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H))
  (Rc C₀ C₁ CH Cf R : ℝ) (hRc : 0 ≤ Rc)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
  (hbQ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q) a‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q₁) a‖ ≤ C₁*majorant Rc 0 n)
  (hbH : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.H) a‖ ≤ CH*majorant Rc 0 n)
  (hR : 2*blockCost ι q T Rc C₀ C₁ CH D.lower Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R)

include hdir hQ hQ₁ hH hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hR

/-- Actual cylinder/time L² coordinate velocity: one shift at the original
radius and fixed Sobolev order, from forcing bounds at the base translation. -/
theorem velocityLp_block_bound (f : TimeLp T (CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => timeLift T (translate P a).toContinuousLinearMap f))
    (d : ℕ) (hfb : ∀ n, block directions q
      (fun a => timeLift T (translate P a).toContinuousLinearMap f) n 0 ≤ Cf*majorant R d n)
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => timeLift T (translate P b).toContinuousLinearMap (D.velocityLp P f)) n a ≤
      majorant R (d+1) n := by
  let g : LiftTangent → TimeLp T (CylinderL2 P E) :=
    fun b => timeLift T (translate P b).toContinuousLinearMap f
  change ContDiff ℝ ∞ g at hf
  have he : (fun b : LiftTangent => (D.shifted b.1).velocityLp P
      (timeLift T (translate P b).toContinuousLinearMap f)) =
      fun b => timeLift T (translate P b).toContinuousLinearMap (D.velocityLp P f) :=
    funext (fun b => D.velocityLp_translation P b f)
  rw [← he]
  apply EulerTransverseFixedSobolev.velocityLp_block_gevrey directions hdir q T D.time_pos.le
    (fun b : LiftTangent => (D.shifted b.1).frame P)
    (fun b : LiftTangent => (D.shifted b.1).frameDerivative P)
    (fun b : LiftTangent => (D.shifted b.1).hessian P)
    D.lower D.lower_pos (fun b => (D.shifted b.1).frame_lower P)
    (fun b => (D.shifted b.1).frame_derivative P)
    D.potential D.potential_nonneg (fun b => (D.shifted b.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun k b => D.frameOrbit_bound P hQ k _ (hbQ k) b)
    (fun k b => D.frameDerivativeOrbit_bound P hQ₁ k _ (hbQ₁ k) b)
    (fun k b => D.hessianOrbit_bound P hH k _ (hbH k) b) hR
    g hf d _ n a
  intro k b
  rw [time_block_constant P directions q T f hf k b]
  exact hfb k

/-- For source intervals of length at most one, continuous forcing embeds
with no extra amplitude, and the same history estimate applies. -/
theorem continuous_velocityLp_block_bound (hT1 : T ≤ 1)
    (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f))
    (d : ℕ) (hfb : ∀ n, block directions q (fun a => pathTranslate P a f) n 0 ≤ Cf*majorant R d n)
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => timeLift T (translate P b).toContinuousLinearMap
      (D.velocityLp P (pathLp T D.time_pos.le f))) n a ≤ majorant R (d+1) n := by
  have hsqrt : Real.sqrt T ≤ 1 := by simpa using Real.sqrt_le_sqrt hT1
  apply D.velocityLp_block_bound P directions hdir q hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc
    hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hR (pathLp T D.time_pos.le f)
    (pathLp_orbit_contDiff P T D.time_pos.le f hf) d _ n a
  intro k
  exact (pathLp_block_le P directions q T D.time_pos.le f hf k 0).trans
    ((mul_le_mul_of_nonneg_right hsqrt (block_nonneg directions q _ k 0)).trans
      (by simpa only [one_mul] using hfb k))

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine fixed-Sobolev bounds for the cylinder history inverse

The actual mixed translation orbit has identical fixed-base word norms at
every translation. Thus the forcing needs a bound only at zero. Coefficient
jets lift to L² operator paths with constant one, and the true fixed-space
inverse adds one shift while preserving the external radius.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerTimeLpBoundedMap EulerMeanCoefficients EulerTransverseFixedSobolev
  EulerParameterWordGevrey EulerGevrey EulerFixedEvolutionSobolev
  EulerTimeLpGramSobolev EulerTimeLpAccelerationSobolev
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

private local instance : NormedAddCommGroup (CylinderL2 P U) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P U) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance

variable {ι : Type*} [Fintype ι]
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q))
  (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁))
  (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H))
  (Rc C₀ C₁ CH Cf R : ℝ) (hRc : 0 ≤ Rc)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
  (hbQ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q) a‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q₁) a‖ ≤ C₁*majorant Rc 0 n)
  (hbH : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.H) a‖ ≤ CH*majorant Rc 0 n)
  (hRweak : 2*blockCost ι q T Rc C₀ C₁ CH D.lower Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R)

  (hRstrong : 2*gramBlockCost ι q D.lower Rc C₀
    (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1)*(sobolevCoefficientRadius ι Rc+1) ≤ R)

include hdir hQ hQ₁ hH hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong

/-- The actual cylinder acceleration in time L², with the same external radius. -/
theorem accelerationLp_block_bound (f : TimeLp T (CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => timeLift T (translate P a).toContinuousLinearMap f))
    (d : ℕ) (hfb : ∀ n, block directions q
      (fun a => timeLift T (translate P a).toContinuousLinearMap f) n 0 ≤ Cf*majorant R d n)
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => timeLift T (translate P b).toContinuousLinearMap
      (D.accelerationLp P f)) n a ≤ majorant R (d+2) n := by
  let g : LiftTangent → TimeLp T (CylinderL2 P E) :=
    fun b => timeLift T (translate P b).toContinuousLinearMap f
  change ContDiff ℝ ∞ g at hf
  have he : (fun b : LiftTangent => (D.shifted b.1).accelerationLp P
      (timeLift T (translate P b).toContinuousLinearMap f)) =
      fun b => timeLift T (translate P b).toContinuousLinearMap (D.accelerationLp P f) :=
    funext (fun b => D.accelerationLp_translation P b f)
  rw [← he]
  apply EulerFixedEvolutionSobolev.accelerationLp_block_gevrey directions hdir q T D.time_pos.le
    (fun b : LiftTangent => (D.shifted b.1).frame P)
    (fun b : LiftTangent => (D.shifted b.1).frameDerivative P)
    (fun b : LiftTangent => (D.shifted b.1).hessian P)
    D.lower D.lower_pos (fun b => (D.shifted b.1).frame_lower P)
    (fun b => (D.shifted b.1).frame_derivative P)
    D.potential D.potential_nonneg (fun b => (D.shifted b.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun k b => D.frameOrbit_bound P hQ k _ (hbQ k) b)
    (fun k b => D.frameDerivativeOrbit_bound P hQ₁ k _ (hbQ₁ k) b)
    (fun k b => D.hessianOrbit_bound P hH k _ (hbH k) b) hRweak hRstrong
    g hf d _ n a
  intro k b
  rw [time_block_constant P directions q T f hf k b]
  exact hfb k

/-- The actual continuous velocity trace from cylinder forcing. -/
theorem continuousVelocity_block_bound (hT1 : T ≤ 1)
    (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f))
    (d : ℕ) (hfb : ∀ n, block directions q (fun a => pathTranslate P a f) n 0 ≤ Cf*majorant R d n)
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => pathTranslate P b
      (D.velocityPath P (pathLp T D.time_pos.le f))) n a ≤ traceCost T*majorant R (d+2) n := by
  have he : (fun b : LiftTangent => (D.shifted b.1).velocityPath P
      (pathLp T D.time_pos.le (pathTranslate P b f))) =
      fun b => pathTranslate P b (D.velocityPath P (pathLp T D.time_pos.le f)) := by
    funext b
    apply ContinuousMap.ext
    intro t
    exact D.continuousVelocity_translation P b f t
  rw [← he]
  apply EulerFixedEvolutionSobolev.continuousVelocity_block_gevrey directions hdir q T D.time_pos.le
    (fun b : LiftTangent => (D.shifted b.1).frame P)
    (fun b : LiftTangent => (D.shifted b.1).frameDerivative P)
    (fun b : LiftTangent => (D.shifted b.1).hessian P)
    D.lower D.lower_pos (fun b => (D.shifted b.1).frame_lower P)
    (fun b => (D.shifted b.1).frame_derivative P)
    D.potential D.potential_nonneg (fun b => (D.shifted b.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun k b => D.frameOrbit_bound P hQ k _ (hbQ k) b)
    (fun k b => D.frameDerivativeOrbit_bound P hQ₁ k _ (hbQ₁ k) b)
    (fun k b => D.hessianOrbit_bound P hH k _ (hbH k) b) hRweak hRstrong D.time_pos hT1
    (fun b => pathTranslate P b f) hf d _ n a
  intro k b
  rw [path_block_constant P directions q f hf k b]
  exact hfb k

/-- Time-uniform acceleration of the actual history solution, including both endpoints. -/
theorem accelerationPath_block_bound (hT1 : T ≤ 1)
    (hRuniform : 2*gramBlockCost ι q D.lower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf (traceCost T))*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f))
    (d : ℕ) (hfb : ∀ n, block directions q (fun a => pathTranslate P a f) n 0 ≤ Cf*majorant R d n)
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => pathTranslate P b (D.accelerationPath P f)) n a ≤
      majorant R (d+3) n := by
  have he : (fun b : LiftTangent => (D.shifted b.1).accelerationPath P (pathTranslate P b f)) =
      fun b => pathTranslate P b (D.accelerationPath P f) := by
    funext b
    apply ContinuousMap.ext
    intro t
    exact D.accelerationPath_translation P b f t
  rw [← he]
  apply EulerFixedEvolutionSobolev.classicalAcceleration_block_gevrey directions hdir q T D.time_pos.le
    (fun b : LiftTangent => (D.shifted b.1).frame P)
    (fun b : LiftTangent => (D.shifted b.1).frameDerivative P)
    (fun b : LiftTangent => (D.shifted b.1).hessian P)
    D.lower D.lower_pos (fun b => (D.shifted b.1).frame_lower P)
    (fun b => (D.shifted b.1).frame_derivative P)
    D.potential D.potential_nonneg (fun b => (D.shifted b.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun k b => D.frameOrbit_bound P hQ k _ (hbQ k) b)
    (fun k b => D.frameDerivativeOrbit_bound P hQ₁ k _ (hbQ₁ k) b)
    (fun k b => D.hessianOrbit_bound P hH k _ (hbH k) b) hRweak hRstrong D.time_pos hT1 hRuniform
    (fun b => pathTranslate P b f) hf d _ n a
  intro k b
  rw [path_block_constant P directions q f hf k b]
  exact hfb k

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual physical history fields at the same external radius

The frame products below act on the constructed cylinder coordinate paths.
They retain the fixed spatial/angular Sobolev block and use the true
continuous time derivative, including both endpoints.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerTimeLpBoundedMap EulerMeanCoefficients EulerTransverseFixedSobolev
  EulerParameterWordGevrey EulerGevrey EulerFixedEvolutionSobolev
  EulerTimeLpGramSobolev EulerTimeLpAccelerationSobolev
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

private local instance : NormedAddCommGroup (CylinderL2 P U) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P U) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance

variable {ι : Type*} [Fintype ι]
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q))
  (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁))
  (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H))
  (Rc C₀ C₁ CH Cf R : ℝ) (hRc : 0 ≤ Rc)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
  (hbQ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q) a‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q₁) a‖ ≤ C₁*majorant Rc 0 n)
  (hbH : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.H) a‖ ≤ CH*majorant Rc 0 n)
  (hRweak : 2*blockCost ι q T Rc C₀ C₁ CH D.lower Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R)

  (hRstrong : 2*gramBlockCost ι q D.lower Rc C₀
    (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1)*(sobolevCoefficientRadius ι Rc+1) ≤ R)


include hdir hQ hQ₁ hH hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong

/-- The physical history velocity A=Q ξ_t, as a true cylinder path. -/
theorem physicalVelocity_block_bound (hT1 : T ≤ 1)
    (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f))
    (d : ℕ) (hfb : ∀ n, block directions q (fun a => pathTranslate P a f) n 0 ≤ Cf*majorant R d n)
    (n : ℕ) :
    block directions q (fun a => pathTranslate P a (D.physicalVelocity P f)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C₀*traceCost T)*majorant R (d+2) n := by
  have hRcR := (weak_radius_bounds ι q T Rc C₀ C₁ CH D.lower Cf R
    D.time_pos.le hRc hC₀ hC₁ hCH hCf hRweak).2
  have hv := D.velocityPath_orbit_contDiff P hQ hQ₁ hH f hf
  have hb (k) := D.continuousVelocity_block_bound P directions hdir q hQ hQ₁ hH
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong hT1 f hf d hfb k 0
  have he : D.physicalVelocity P f =
      fullMultiplierMap P D.Q (D.velocityPath P (pathLp T D.time_pos.le f)) := by
    apply ContinuousMap.ext
    intro t
    rfl
  rw [he]
  exact product_orbit_block_bound P D.Q hQ directions hdir q
    (D.velocityPath P (pathLp T D.time_pos.le f)) hv Rc C₀ R (traceCost T)
    hRc hC₀ (traceCost_nonneg T D.time_pos.le) hRcR hbQ (d+2) hb n

/-- The actual derivative A_t=Q_t ξ_t+Q ξ_tt, with no loss of spatial radius. -/
theorem physicalDerivative_block_bound (hT1 : T ≤ 1)
    (hRuniform : 2*gramBlockCost ι q D.lower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf (traceCost T))*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f))
    (d : ℕ) (hfb : ∀ n, block directions q (fun a => pathTranslate P a f) n 0 ≤ Cf*majorant R d n)
    (n : ℕ) :
    block directions q (fun a => pathTranslate P a (D.physicalDerivative P f)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C₁*traceCost T+
        3*sobolevCoefficientAmplitude ι q Rc C₀)*majorant R (d+3) n := by
  obtain ⟨hR1,hRcR⟩ := weak_radius_bounds ι q T Rc C₀ C₁ CH D.lower Cf R
    D.time_pos.le hRc hC₀ hC₁ hCH hCf hRweak
  let v := D.velocityPath P (pathLp T D.time_pos.le f)
  let a := D.accelerationPath P f
  have hv : ContDiff ℝ ∞ (fun b => pathTranslate P b v) :=
    D.velocityPath_orbit_contDiff P hQ hQ₁ hH f hf
  have ha : ContDiff ℝ ∞ (fun b => pathTranslate P b a) :=
    D.accelerationPath_orbit_contDiff P hQ hQ₁ hH f hf
  have hbv (k) : block directions q (fun b => pathTranslate P b v) k 0 ≤
      traceCost T*majorant R (d+3) k := by
    have hb := D.continuousVelocity_block_bound P directions hdir q hQ hQ₁ hH
      Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong hT1 f hf d hfb k 0
    exact hb.trans (mul_le_mul_of_nonneg_left
      (majorant_mono_shift R hR1 (d+2) (d+3) k (by omega)) (traceCost_nonneg T D.time_pos.le))
  have hba (k) : block directions q (fun b => pathTranslate P b a) k 0 ≤
      1*majorant R (d+3) k := by
    simpa only [one_mul] using D.accelerationPath_block_bound P directions hdir q hQ hQ₁ hH
      Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong hT1 hRuniform f hf d hfb k 0
  have h₁ := product_orbit_block_bound P D.Q₁ hQ₁ directions hdir q v hv
    Rc C₁ R (traceCost T) hRc hC₁ (traceCost_nonneg T D.time_pos.le) hRcR hbQ₁ (d+3) hbv n
  have h₂ := product_orbit_block_bound P D.Q hQ directions hdir q a ha
    Rc C₀ R 1 hRc hC₀ zero_le_one hRcR hbQ (d+3) hba n
  have he : D.physicalDerivative P f = fullMultiplierMap P D.Q₁ v+fullMultiplierMap P D.Q a := by
    apply ContinuousMap.ext
    intro t
    rfl
  have he' : (fun b => pathTranslate P b (D.physicalDerivative P f)) =
      fun b => pathTranslate P b (fullMultiplierMap P D.Q₁ v)+
        pathTranslate P b (fullMultiplierMap P D.Q a) := by
    funext b
    rw [he,map_add]
  rw [he']
  exact (block_add_le directions q _ _ (product_orbit_contDiff P D.Q₁ hQ₁ v hv)
    (product_orbit_contDiff P D.Q hQ a ha) n 0).trans
      (by simpa only [mul_one,add_mul] using add_le_add h₁ h₂)

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit


