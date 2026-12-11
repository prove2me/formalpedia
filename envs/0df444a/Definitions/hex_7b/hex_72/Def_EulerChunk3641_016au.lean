-- Prove2me | Definitions.hex_7b.hex_72.Def_EulerChunk3641_016au
-- name    : EulerChunk3641_016au
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:30:44.667277+00:00
-- url     : https://prove2.me/theorems/7b72130d-255a-52b4-a3f7-fb2d672a37d1
-- title:
--   EulerChunk3641_016au
-- statement:
--   EulerChunk3641_016au is a chunk in the Euler development, the 016a successor importing only the published Def_EulerChunk3641_015gbu module. It develops the unit-terminal-data estimates for the actual joined primary, controlling history, actual trace and weighted future.

import Definitions.hex_12.hex_fe.Def_EulerChunk3641_015gbu
section EulerChunkUnit

/-!
Unit-terminal-data estimates for the actual joined primary. The same
external radius controls its history, actual trace, and weighted future.
-/

noncomputable section

namespace EulerTransversePacketPrimary.Budget

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerGevrey EulerParameterWordGevrey EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerContinuousTimeWeight EulerTimeIntervalRestriction
  EulerElapsedTimePathGluing EulerFixedEvolutionSobolev
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  {L : EulerTransversePacketJoin.Budget D τ hτ hτT B ι q}
  (H : Budget L) (Y : InitialData P D)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (d : ℕ)
  (hYb : ∀ n, block directions q (fun a => translate P a (Y.value : CylinderL2 P U)) n 0 ≤
    majorant L.R d n)

include H hdir hYb

theorem terminal_bound (n : ℕ) :
    block directions q (fun a => translate P a
      ((forwardInitial τ hτ hτT B Y).value : CylinderL2 P U)) n 0 ≤
        H.endpointBudget.coordinateCost*majorant L.R (d+2) n :=
  (trace_block_le P directions q
    (B.coefficients.endpointCoordinate P (Y.value : CylinderL2 P U))
    (EulerTransversePacketEndpoint.coordinatePath_orbit B (endpointData τ hτ hτT Y))
    ⟨τ,hτ.le,le_rfl⟩ n 0).trans
      (H.endpointBudget.coordinate_unit_bound P directions hdir Y.value Y.orbit d hYb n)

theorem past_velocity_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a (pastVelocity τ hτ hτT B Y)) n 0 ≤
      H.endpointBudget.velocityCost*majorant L.R (d+2) n :=
  H.endpointBudget.velocity_unit_bound P directions hdir Y.value Y.orbit d hYb n

theorem past_derivative_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a (pastDerivative τ hτ hτT B Y)) n 0 ≤
      H.endpointBudget.derivativeCost*majorant L.R (d+3) n :=
  H.endpointBudget.derivative_unit_bound P directions hdir Y.value Y.orbit d hYb n

theorem future_velocity_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (futureVelocity τ hτ hτT B Y))) n 0 ≤
        (3*sobolevCoefficientAmplitude ι q L.Rc L.C₀)*majorant L.R (d+3) n := by
  have hf (j : ℕ) : block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath (zeroForcing (P := P) (D.tail τ hτ.le hτT)))))
        j 0 ≤ 0*majorant L.R (d+2) j := by
    simp only [HistoryData.forcingPath,zeroForcing,map_zero,zero_mul]
    erw [map_zero]
    simp only [map_zero,block_zero_function,le_refl]
  dsimp only [futureVelocity]
  rw [show d+3=d+2+1 by omega]
  exact
    (zeroForcing (D.tail τ hτ.le hτT)).source_velocity_normalized_bound (forwardInitial τ hτ hτT B Y)
      L.g L.positive directions hdir q L.neighborhood L.neighborhood_measurable L.neighborhood_open
      L.support_subset L.neighborhood_halfball L.initial_one
      L.C H.endpointBudget.coordinateCost 0 L.Rc L.C₀ L.C₁ L.Ri L.R
      L.C_nonneg H.endpointBudget.coordinateCost_nonneg le_rfl L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg
      L.forward_inverse
      (fun j t x => L.frame_bound j (tailInclusion D.T τ hτ.le t) x)
      (fun j t x => L.frameDerivative_bound j (tailInclusion D.T τ hτ.le t) x)
      L.forcing_radius H.forward_radius L.propagator (d+2) hf
      (H.terminal_bound Y directions hdir d hYb) L.radius_bounds.2 n

theorem future_derivative_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (futureDerivative τ hτ hτT B Y))) n 0 ≤
        EulerSourceCylinderTimeBounds.physicalCost ι q L.Ri L.C₀ L.C₁ 0 1*majorant L.R (d+3) n := by
  have hf (j : ℕ) : block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath (zeroForcing (P := P) (D.tail τ hτ.le hτT)))))
        j 0 ≤ 0*majorant L.R (d+2) j := by
    simp only [HistoryData.forcingPath,zeroForcing,map_zero,zero_mul]
    erw [map_zero]
    simp only [map_zero,block_zero_function,le_refl]
  dsimp only [futureDerivative]
  rw [show d+3=d+2+1 by omega]
  exact
    (zeroForcing (D.tail τ hτ.le hτT)).source_derivative_normalized_bound (forwardInitial τ hτ hτT B Y)
      L.g L.positive directions hdir q L.neighborhood L.neighborhood_measurable L.neighborhood_open
      L.support_subset L.neighborhood_halfball L.initial_one
      L.C H.endpointBudget.coordinateCost 0 L.Rc L.C₀ L.C₁ L.Ri L.R
      L.C_nonneg H.endpointBudget.coordinateCost_nonneg le_rfl L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg
      L.forward_inverse
      (fun j t x => L.frame_bound j (tailInclusion D.T τ hτ.le t) x)
      (fun j t x => L.frameDerivative_bound j (tailInclusion D.T τ hτ.le t) x)
      L.forcing_radius H.forward_radius L.propagator (d+2) hf
      (H.terminal_bound Y directions hdir d hYb) L.radius_bounds.1 n

theorem velocity_unit_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y))) n 0 ≤
        H.velocityCost*majorant L.R (d+3) n := by
  have hb := normalized_join_block P D.T τ hτ.le hτT.le L.g L.positive L.initial_one
    (pastVelocity τ hτ hτT B Y) (futureVelocity τ hτ hτT B Y) (velocity_match τ hτ hτT B Y)
    (pastVelocity_orbit τ hτ hτT B Y) (futureVelocity_orbit τ hτ hτT B Y) directions q n 0
  have hC : 0 ≤ H.endpointBudget.velocityCost :=
    mul_nonneg (mul_nonneg (by norm_num)
      (sobolevCoefficientAmplitude_nonneg q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg))
      H.endpointBudget.coordinateCost_nonneg
  have hp := (H.past_velocity_bound Y directions hdir d hYb n).trans
    (mul_le_mul_of_nonneg_left (majorant_mono_shift L.R L.radius_bounds.1 (d+2) (d+3) n (by omega)) hC)
  exact hb.trans (by
    simpa only [velocityCost,add_mul] using
      add_le_add hp (H.future_velocity_bound Y directions hdir d hYb n))

theorem derivative_unit_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B Y))) n 0 ≤
        H.derivativeCost*majorant L.R (d+3) n := by
  have hb := normalized_join_block P D.T τ hτ.le hτT.le L.g L.positive L.initial_one
    (pastDerivative τ hτ hτT B Y) (futureDerivative τ hτ hτT B Y) (derivative_match τ hτ hτT B Y)
    (pastDerivative_orbit τ hτ hτT B Y) (futureDerivative_orbit τ hτ hτT B Y) directions q n 0
  exact hb.trans (by
    simpa only [derivativeCost,add_mul] using
      add_le_add (H.past_derivative_bound Y directions hdir d hYb n)
        (H.future_derivative_bound Y directions hdir d hYb n))

end EulerTransversePacketPrimary.Budget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact scalar homogeneity of the actual compact terminal-data primary. -/

noncomputable section

namespace EulerTransversePacketProvider.InitialData

open EulerLpCylinderTranslation EulerCylinderAngleAverage

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {D : Data U}

def smul (Y : InitialData P D) (a : ℝ) : InitialData P D where
  value := a • Y.value
  orbit := by simpa only [Submodule.coe_smul_of_tower,map_smul] using Y.orbit.const_smul a
  mean_zero := by
    change average P (a • (Y.value : CylinderL2 P U)) = 0
    rw [map_smul,Y.mean_zero,smul_zero]

end EulerTransversePacketProvider.InitialData

namespace EulerTransversePacketPrimary

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerTransversePacketProvider

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y Z : InitialData P D)
  (a : ℝ) (h : Z.value = a • Y.value)

include h

theorem forwardInitial_eq_smul : (forwardInitial τ hτ hτT B Z).value =
    a • (forwardInitial τ hτ hτT B Y).value := by
  apply Subtype.ext
  change B.coefficients.endpointCoordinate P (Z.value : CylinderL2 P U) ⟨τ,hτ.le,le_rfl⟩ =
    a • B.coefficients.endpointCoordinate P (Y.value : CylinderL2 P U) ⟨τ,hτ.le,le_rfl⟩
  have he : (Z.value : CylinderL2 P U) = a • (Y.value : CylinderL2 P U) := congrArg Subtype.val h
  rw [he,map_smul,ContinuousMap.smul_apply]

theorem pastVelocity_eq_smul : pastVelocity τ hτ hτT B Z = a • pastVelocity τ hτ hτT B Y := by
  change B.coefficients.endpointVelocity P (Z.value : CylinderL2 P U) =
    a • B.coefficients.endpointVelocity P (Y.value : CylinderL2 P U)
  have he : (Z.value : CylinderL2 P U) = a • (Y.value : CylinderL2 P U) := congrArg Subtype.val h
  rw [he,map_smul]

theorem pastDerivative_eq_smul : pastDerivative τ hτ hτT B Z = a • pastDerivative τ hτ hτT B Y := by
  change B.coefficients.endpointDerivative P (Z.value : CylinderL2 P U) =
    a • B.coefficients.endpointDerivative P (Y.value : CylinderL2 P U)
  have he : (Z.value : CylinderL2 P U) = a • (Y.value : CylinderL2 P U) := congrArg Subtype.val h
  rw [he,map_smul]

theorem futureVelocity_eq_smul : futureVelocity τ hτ hτT B Z = a • futureVelocity τ hτ hτT B Y := by
  unfold futureVelocity
  rw [(zeroForcing (D.tail τ hτ.le hτT)).velocityPath_eq_smul
    (zeroForcing (D.tail τ hτ.le hτT))
    (forwardInitial τ hτ hτT B Y) (forwardInitial τ hτ hτT B Z) a
    (by
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      change (0 : CylinderL2 P Space) = a • 0
      exact (smul_zero a).symm) (forwardInitial_eq_smul τ hτ hτT B Y Z a h)]
  exact (includePath P D.support D.support_measurable).map_smul a _

theorem futureDerivative_eq_smul : futureDerivative τ hτ hτT B Z = a • futureDerivative τ hτ hτT B Y := by
  unfold futureDerivative
  rw [(zeroForcing (D.tail τ hτ.le hτT)).derivativePath_eq_smul
    (zeroForcing (D.tail τ hτ.le hτT))
    (forwardInitial τ hτ hτT B Y) (forwardInitial τ hτ hτT B Z) a
    (by
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      change (0 : CylinderL2 P Space) = a • 0
      exact (smul_zero a).symm) (forwardInitial_eq_smul τ hτ hτT B Y Z a h)]
  exact (includePath P D.support D.support_measurable).map_smul a _

theorem velocityPath_eq_smul : velocityPath τ hτ hτT B Z = a • velocityPath τ hτ hτT B Y := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.smul_apply]
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [velocityPath_left τ hτ hτT B Z th,velocityPath_left τ hτ hτT B Y th,
      pastVelocity_eq_smul τ hτ hτT B Y Z a h,ContinuousMap.smul_apply]
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [velocityPath_right τ hτ hτT B Z tr,velocityPath_right τ hτ hτT B Y tr,
      futureVelocity_eq_smul τ hτ hτT B Y Z a h,ContinuousMap.smul_apply]

theorem derivativePath_eq_smul : derivativePath τ hτ hτT B Z = a • derivativePath τ hτ hτT B Y := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.smul_apply]
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [derivativePath_left τ hτ hτT B Z th,derivativePath_left τ hτ hτT B Y th,
      pastDerivative_eq_smul τ hτ hτT B Y Z a h,ContinuousMap.smul_apply]
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [derivativePath_right τ hτ hτT B Z tr,derivativePath_right τ hτ hτT B Y tr,
      futureDerivative_eq_smul τ hτ hτT B Y Z a h,ContinuousMap.smul_apply]

end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Unit-data estimates extend to arbitrary actual terminal amplitudes at the same radius. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerContinuousTimeWeight EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Data U} {ι : Type*} [Fintype ι]

theorem initial_amplitude_bound
    (S : InitialData P D → C(Icc (0 : ℝ) D.T,CylinderL2 P V))
    (hs : ∀ Y, ContDiff ℝ ∞ (fun a => pathTranslate P a (S Y)))
    (hm : ∀ Y Z (a : ℝ), Z.value = a • Y.value → S Z = a • S Y)
    (g : C(Icc (0 : ℝ) D.T,ℝ)) (hg : ∀ t, 0 < g t)
    (directions : ι → LiftTangent) (q : ℕ) (R C : ℝ) (d e : ℕ)
    (hunit : ∀ Y : InitialData P D,
      (∀ n, block directions q (fun a => translate P a (Y.value : CylinderL2 P U)) n 0 ≤ majorant R d n) →
      ∀ n, block directions q (fun a => pathTranslate P a (normalize g hg (S Y))) n 0 ≤ C*majorant R e n)
    (Y : InitialData P D) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ n, block directions q (fun a => translate P a (Y.value : CylinderL2 P U)) n 0 ≤ A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a => pathTranslate P a (normalize g hg (S Y))) n 0 ≤
      (C*A)*majorant R e n := by
  by_cases hz : A = 0
  · have hv := value_zero_of_block_zero_bound directions q
      (fun a => translate P a (Y.value : CylinderL2 P U)) 0
      (by simpa only [hz,zero_mul] using hb 0)
    rw [translate_zero] at hv
    have hy : Y.value = 0 := Subtype.ext hv
    have hS : S Y = 0 := by
      have he := hm Y Y 0 (hy.trans (zero_smul ℝ Y.value).symm)
      simpa only [zero_smul] using he
    simp only [hS,map_zero,block_zero_function,hz,mul_zero,zero_mul,le_refl]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
    let Z := Y.smul A⁻¹
    have hZ (j : ℕ) : block directions q
        (fun a => translate P a (Z.value : CylinderL2 P U)) j 0 ≤ majorant R d j := by
      have he : (fun a => translate P a (Z.value : CylinderL2 P U)) =
          fun a => A⁻¹ • translate P a (Y.value : CylinderL2 P U) := by
        funext a
        exact (translate P a).map_smul A⁻¹ (Y.value : CylinderL2 P U)
      rw [he]
      simpa only [one_mul] using block_normalize_bound directions q
        (fun a => translate P a (Y.value : CylinderL2 P U)) Y.orbit
        A hApos R 1 d j 0 (by simpa only [one_mul] using hb j)
    have hrestore : S Y = A • S Z := by
      rw [hm Y Z A⁻¹ rfl,smul_smul,mul_inv_cancel₀ hz,one_smul]
    have hsZ : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (normalize g hg (S Z))) := by
      have he : (fun a : LiftTangent => pathTranslate P a (normalize g hg (S Z))) =
          fun a => normalize g hg (pathTranslate P a (S Z)) := by
        funext a
        apply ContinuousMap.ext
        intro t
        exact (translate P a).map_smul (g t)⁻¹ (S Z t)
      rw [he]
      exact (normalize (E := CylinderL2 P V) g hg).contDiff.comp (hs Z)
    have hr := block_restore_bound directions q
      (fun a => pathTranslate P a (normalize g hg (S Z)))
      (fun a => pathTranslate P a (normalize g hg (S Y)))
      hsZ A hA
      (fun a => by rw [hrestore,map_smul,map_smul]) R C e n 0 (hunit Z hZ n)
    exact hr.trans_eq (by ring)

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The actual primary A/g and A_t/g retain one fixed mixed Sobolev radius.
The constants and guards depend only on source coefficients, the history
length and the genuine propagator bound. Arbitrary terminal amplitude is
restored by the proved exact homogeneity of the constructed solution.
-/

noncomputable section

namespace EulerTransversePacketPrimary.Budget

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerTransversePacketProvider EulerParameterWordGevrey EulerGevrey EulerContinuousTimeWeight
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  {L : EulerTransversePacketJoin.Budget D τ hτ hτT B ι q}
  (H : Budget L) (Y : InitialData P D)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hYb : ∀ n, block directions q (fun a => translate P a (Y.value : CylinderL2 P U)) n 0 ≤
    A*majorant L.R d n)

include hdir hA hYb

theorem velocity_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y))) n 0 ≤
        (H.velocityCost*A)*majorant L.R (d+3) n :=
  initial_amplitude_bound (fun Z => velocityPath τ hτ hτT B Z)
    (velocityPath_orbit τ hτ hτT B) (velocityPath_eq_smul τ hτ hτT B)
    L.fullProfile L.fullProfile_pos directions q L.R H.velocityCost d (d+3)
    (fun Z hb => H.velocity_unit_bound Z directions hdir d hb) Y A hA hYb n

theorem derivative_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B Y))) n 0 ≤
        (H.derivativeCost*A)*majorant L.R (d+3) n :=
  initial_amplitude_bound (fun Z => derivativePath τ hτ hτT B Z)
    (derivativePath_orbit τ hτ hτT B) (derivativePath_eq_smul τ hτ hτT B)
    L.fullProfile L.fullProfile_pos directions q L.R H.derivativeCost d (d+3)
    (fun Z hb => H.derivative_unit_bound Z directions hdir d hb) Y A hA hYb n

end EulerTransversePacketPrimary.Budget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Explicit polynomial coefficient budgets for the actual transverse potential and slow curl. -/

noncomputable section

namespace EulerTransversePacketProvider.Data

open Set EulerSmoothLimit EulerMeanCoefficients EulerGevrey EulerOperatorGevreyCalculus
  EulerSourceNormalCoefficient EulerSourcePotentialCoefficient EulerTransverseBoundedFrame
  EulerTimeLpGramGevrey
open scoped ContDiff BoundedContinuousFunction

def correctorCoefficientRadius (R Ri : ℝ) : ℝ := R+4*Ri+1

def correctorCoefficientAmplitude (C Ri : ℝ) : ℝ :=
  1+C+3*C^2+3*Ri*C+27*(3*Ri*C)^2*(3*C^2)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup PotentialField := inferInstance
private local instance : NormedSpace ℝ PotentialField := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance
private local instance : NormedAddCommGroup (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup NormalField := inferInstance
private local instance : NormedSpace ℝ NormalField := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,NormalField) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,NormalField) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,Space →ᵇ Space) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,Space →ᵇ Space) := inferInstance

/-- All four coefficients used in C and C_t follow from the original F⁻¹ and M bounds. -/
theorem corrector_coefficient_bounds (R C Ri : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hRi : 0 ≤ Ri)
    (hInv : 2*gramCost D.normalLower C 1*(R+1) ≤ Ri)
    (hI : ∀ n t x, ‖iteratedFDeriv ℝ n (D.FInv.field t : Space → Space →L[ℝ] Space) x‖ ≤
      C*majorant R 0 n)
    (hM : ∀ n t x, ‖iteratedFDeriv ℝ n (D.M.field t : Space → Space →L[ℝ] Space) x‖ ≤
      C*majorant R 0 n) :
    0 ≤ correctorCoefficientRadius R Ri ∧ 0 ≤ correctorCoefficientAmplitude C Ri ∧
    ∀ n a,
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n := by
  let Rc := correctorCoefficientRadius R Ri
  let Cc := correctorCoefficientAmplitude C Ri
  have hRc : 0 ≤ Rc := by dsimp [Rc,correctorCoefficientRadius]; positivity
  have hRR : R ≤ Rc := by dsimp [Rc,correctorCoefficientRadius]; linarith
  have hIR : 4*Ri ≤ Rc := by dsimp [Rc,correctorCoefficientRadius]; linarith
  have hN : 0 ≤ 3*Ri*C := by positivity
  have hD : 0 ≤ 3*C^2 := by positivity
  have hDt : 0 ≤ 27*(3*Ri*C)^2*(3*C^2) := by positivity
  have hCc : 0 ≤ Cc := by dsimp [Cc,correctorCoefficientAmplitude]; positivity
  have hC0 : C ≤ Cc := by dsimp [Cc,correctorCoefficientAmplitude]; nlinarith
  have hC1 : 3*C^2 ≤ Cc := by dsimp [Cc,correctorCoefficientAmplitude]; nlinarith
  have hCN : 3*Ri*C ≤ Cc := by dsimp [Cc,correctorCoefficientAmplitude]; nlinarith
  have hCT : 27*(3*Ri*C)^2*(3*C^2) ≤ Cc := by
    dsimp [Cc,correctorCoefficientAmplitude]
    nlinarith
  have hIb (n : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤ C*majorant Rc 0 n :=
    (D.FInv.norm_iteratedFDeriv_translation_le n (C*majorant R 0 n)
      (mul_nonneg hC (majorant_nonneg R hR 0 n)) (hI n) a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono R Rc hR hRR 0 n) hC)
  have hMb (n : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.M.field) a‖ ≤ C*majorant Rc 0 n :=
    (D.M.norm_iteratedFDeriv_translation_le n (C*majorant R 0 n)
      (mul_nonneg hC (majorant_nonneg R hR 0 n)) (hM n) a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono R Rc hR hRR 0 n) hC)
  have hnormal (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : Space) :
      ‖iteratedFDeriv ℝ n (D.normal.field t : Space → Space) x‖ ≤ C*majorant R 0 n :=
    normalCoefficient_derivative_bound D.m₀ D.FInv D.m₀_unit n (C*majorant R 0 n) (hI n) t x
  have hNb (n : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath
        (normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower)) a‖ ≤
          (3*Ri*C)*majorant Rc 0 n :=
    (normalFunctional_translation_bound D.normal D.normalLower D.normalLower_pos D.normal_lower
      R C Ri hR hC hInv hnormal n a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono (4*Ri) Rc (by positivity) hIR 0 n) hN)
  have hKb (n : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
        (3*Ri*C)*majorant Rc 0 n :=
    (potentialCoefficient_translation_bound D.normal D.normalLower D.normalLower_pos D.normal_lower
      R C Ri hR hC hInv hnormal n a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono (4*Ri) Rc (by positivity) hIR 0 n) hN)
  have hIt (n : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤ (3*C^2)*majorant Rc 0 n := by
    simpa only [pow_two, mul_assoc] using D.inverseDerivative_bound Rc C C hRc hC hC hIb hMb n a
  have hmt (n : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.normalDerivative) a‖ ≤ (3*C^2)*majorant Rc 0 n := by
    simpa only [pow_two, mul_assoc] using D.normalDerivative_bound Rc C C hRc hC hC hIb hMb n a
  have hKt (n : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
        (27*(3*Ri*C)^2*(3*C^2))*majorant Rc 0 n :=
    potentialTimePath_bound D.normal D.normalDerivative D.normalLower D.normalLower_pos D.normal_lower
      D.normalDerivative_orbit Rc (3*Ri*C) (3*C^2) hRc hN hD hNb hmt n a
  refine ⟨hRc,hCc,fun n a => ?_⟩
  have hmj := majorant_nonneg Rc hRc 0 n
  exact ⟨(hIb n a).trans (mul_le_mul_of_nonneg_right hC0 hmj),
    (hIt n a).trans (mul_le_mul_of_nonneg_right hC1 hmj),
    (hKb n a).trans (mul_le_mul_of_nonneg_right hCN hmj),
    (hKt n a).trans (mul_le_mul_of_nonneg_right hCT hmj)⟩

end EulerTransversePacketProvider.Data
end
end EulerChunkUnit

section EulerChunkUnit

/-! Source-only coefficient budgets for the joined pressure, potential and corrector. -/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerTransversePacketProvider
  EulerTransversePacketProvider.Data EulerGevrey EulerParameterWordGevrey EulerTimeLpGramGevrey
  EulerTransverseBoundedFrame EulerTransverseForwardCoefficientGevrey EulerSourceCylinderTimeBounds
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Original inverse-deformation and strain jets, with one fixed inverse radius. -/
structure NormalBudget (D : Data U) (q : ℕ) (R : ℝ) where
  Rc : ℝ
  C : ℝ
  Ri : ℝ
  Rc_nonneg : 0 ≤ Rc
  C_nonneg : 0 ≤ C
  inverse_radius : 2*gramCost D.normalLower C 1*(Rc+1) ≤ Ri
  inverse_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.FInv.field t : Space → Space →L[ℝ] Space) x‖ ≤ C*majorant Rc 0 n
  strain_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.M.field t : Space → Space →L[ℝ] Space) x‖ ≤ C*majorant Rc 0 n
  radius : sobolevCoefficientRadius (Fin 4) (correctorCoefficientRadius Rc Ri) ≤ R

namespace NormalBudget

variable {D : Data U} {q : ℕ} {R : ℝ} (N : NormalBudget D q R)

theorem Ri_nonneg : 0 ≤ N.Ri :=
  (inverseRadius_bounds D.normalLower N.C N.Rc N.Ri D.normalLower_pos N.Rc_nonneg N.inverse_radius).1

def coefficientRadius : ℝ := correctorCoefficientRadius N.Rc N.Ri
def coefficientAmplitude : ℝ := correctorCoefficientAmplitude N.C N.Ri
def blockAmplitude : ℝ := sobolevCoefficientAmplitude (Fin 4) q N.coefficientRadius N.coefficientAmplitude

theorem coefficient_bounds :
    0 ≤ N.coefficientRadius ∧ 0 ≤ N.coefficientAmplitude ∧
    ∀ n a,
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n :=
  D.corrector_coefficient_bounds N.Rc N.C N.Ri N.Rc_nonneg N.C_nonneg N.Ri_nonneg
    N.inverse_radius N.inverse_bound N.strain_bound

theorem blockAmplitude_nonneg : 0 ≤ N.blockAmplitude :=
  sobolevCoefficientAmplitude_nonneg q N.coefficientRadius N.coefficientAmplitude
    N.coefficient_bounds.1 N.coefficient_bounds.2.1

theorem normal_bound (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : Space) :
    ‖iteratedFDeriv ℝ n (D.normal.field t : Space → Space) x‖ ≤ N.C*majorant N.Rc 0 n :=
  normalCoefficient_derivative_bound D.m₀ D.FInv D.m₀_unit n _ (N.inverse_bound n) t x

theorem pressure_radius : sobolevCoefficientRadius (Fin 4) (4*N.Ri) ≤ R := by
  apply le_trans _ N.radius
  unfold sobolevCoefficientRadius correctorCoefficientRadius
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (le_max_left _ _))
  linarith [N.Rc_nonneg]

end NormalBudget

namespace Budget

variable [CompleteSpace U] {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : Budget D τ hτ hτT B ι q)

theorem velocityCost_nonneg : 0 ≤ L.velocityCost := by
  have hC := sobolevCoefficientAmplitude_nonneg (ι := ι) q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg
  have ht := EulerFixedEvolutionSobolev.traceCost_nonneg τ hτ.le
  unfold velocityCost
  positivity

theorem derivativeCost_nonneg : 0 ≤ L.derivativeCost := by
  have hRi := (inverseRadius_bounds (D.tail τ hτ.le hτT).frameLower L.C₀ L.Rc L.Ri
    (D.tail τ hτ.le hτT).frameLower_pos L.Rc_nonneg L.forward_inverse).1
  have h0 := sobolevCoefficientAmplitude_nonneg (ι := ι) q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg
  have h1 := sobolevCoefficientAmplitude_nonneg (ι := ι) q L.Rc L.C₁ L.Rc_nonneg L.C₁_nonneg
  have ht := EulerFixedEvolutionSobolev.traceCost_nonneg τ hτ.le
  have hb0 := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) L.C₀ (by positivity) L.C₀_nonneg
  have hb1 := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) L.C₁ (by positivity) L.C₁_nonneg
  have hC₀ := L.C₀_nonneg
  have hC₁ := L.C₁_nonneg
  have hbb := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) (18*L.Ri*L.C₀*L.C₁)
    (by positivity) (by positivity)
  have hbf := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) (3*L.Ri*L.C₀)
    (by positivity) (by positivity)
  unfold derivativeCost physicalCost coordinateCost
  positivity

def commonCost : ℝ := L.velocityCost+L.derivativeCost

theorem commonCost_nonneg : 0 ≤ L.commonCost := add_nonneg L.velocityCost_nonneg L.derivativeCost_nonneg
theorem velocityCost_le_common : L.velocityCost ≤ L.commonCost := le_add_of_nonneg_right L.derivativeCost_nonneg
theorem derivativeCost_le_common : L.derivativeCost ≤ L.commonCost := le_add_of_nonneg_left L.velocityCost_nonneg

end Budget
end EulerTransversePacketJoin
end
end EulerChunkUnit


