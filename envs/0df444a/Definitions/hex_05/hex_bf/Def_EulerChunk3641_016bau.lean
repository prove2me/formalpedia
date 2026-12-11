-- Prove2me | Definitions.hex_05.hex_bf.Def_EulerChunk3641_016bau
-- name    : EulerChunk3641_016bau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:41:53.080573+00:00
-- url     : https://prove2.me/theorems/05bf6bb6-c20f-5ec7-abb8-eac6e80591f7
-- title:
--   EulerChunk3641_016bau
-- statement:
--   EulerChunk3641_016bau is a chunk in the Euler development, the 016ba successor importing only the published Def_EulerChunk3641_016bu module. It develops the same-radius estimates for the actual corrector, divided by the prescribed time profile, in the cylinder field argument.

import Definitions.hex_c3.hex_f6.Def_EulerChunk3641_016bu
section EulerChunkUnit

/-! Same-radius estimates for the actual corrector, divided by the prescribed time profile. -/

noncomputable section

namespace EulerTransversePacketJoin

open Set EulerTransversePacketProvider EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients EulerGevrey
  EulerPacketProfileRecursion EulerCylinderSobolev EulerParameterWordGevrey
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerContinuousTimeWeight
open scoped ContDiff

private theorem direction_norm_bound (i : Fin 4) : ‖standardDirection i‖ ≤ 1 := by
  cases i using Fin.cases <;> simp [Prod.norm_def]

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)
  (g : C(Icc (0 : ℝ) D.T,ℝ)) (hg : ∀ t, 0 < g t)
  (q : ℕ) (Rc C R A : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
  (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R) (d : ℕ)
  (hbA : ∀ n, block standardDirection q
    (fun a : LiftTangent => pathTranslate P a (normalize g hg (velocityPath τ hτ hτT B G))) n 0 ≤
      A*majorant R d n)
  (hbAt : ∀ n, block standardDirection q
    (fun a : LiftTangent => pathTranslate P a (normalize g hg (derivativePath τ hτ hτT B G))) n 0 ≤
      A*majorant R d n)
  (hbK : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
    C*majorant Rc 0 n)
  (hbKt : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
    C*majorant Rc 0 n)
  (hbI : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤ C*majorant Rc 0 n)
  (hbIt : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤
    C*majorant Rc 0 n)

include hRc hC hA hR hbA hbK in
theorem potentialPath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (potentialPath τ hτ hτT B G))) n 0 ≤
      (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A))*majorant R d n :=
  EulerCylinderPotential.normalized_potentialPath_block_bound P g (velocityPath τ hτ hτT B G)
    D.potentialCoefficientPath hg D.potentialCoefficientPath_orbit
    (EulerCylinderPotential.weighted_orbit P (reciprocal g hg) (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G))
    standardDirection direction_norm_bound q Rc C R A hRc hC hA hR hbK d hbA n

include hRc hC hA hR hbA hbAt hbK hbKt in
theorem potentialTimePath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (potentialTimePath τ hτ hτT B G))) n 0 ≤
      (6*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A))*majorant R d n :=
  EulerCylinderPotential.normalized_potentialDerivative_block_bound P D.T
    D.potentialCoefficientPath D.potentialDerivative D.potentialCoefficientPath_orbit D.potentialDerivative_orbit
    (velocityPath τ hτ hτT B G) (derivativePath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    g hg standardDirection direction_norm_bound q Rc C R A hRc hC hA hR hbK hbKt d hbA hbAt n

include hRc hC hA hR hbA hbK hbI in
theorem correctorPath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (correctorPath τ hτ hτT B G))) n 0 ≤
      (27*(sobolevCoefficientAmplitude (Fin 4) q Rc C)^2*(P*A))*majorant R (d+1) n := by
  have hp : 0 ≤ P := (Fact.out : 0 < P).le
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q Rc C hRc hC
  have h := EulerCylinderSlowCurl.normalized_path_block_bound P g D.FInv.field
    (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G) hg D.FInv.translation_contDiff
    q Rc C R (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A)) hRc hC (by positivity) hR hbI d
    (potentialPath_normalized_bound τ hτ hτT B G g hg q Rc C R A hRc hC hA hR d hbA hbK) n
  exact h.trans_eq (by ring)

include hRc hC hA hR hbA hbAt hbK hbKt hbI hbIt in
theorem correctorTimePath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (correctorTimePath τ hτ hτT B G))) n 0 ≤
      (108*(sobolevCoefficientAmplitude (Fin 4) q Rc C)^2*(P*A))*majorant R (d+1) n := by
  have hp : 0 ≤ P := (Fact.out : 0 < P).le
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q Rc C hRc hC
  have hRn : 0 ≤ R := (sobolevCoefficientRadius_nonneg (ι := Fin 4) Rc hRc).trans hR
  have hQ (j : ℕ) : block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (potentialPath τ hτ hτT B G))) j 0 ≤
        (6*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A))*majorant R d j := by
    apply (potentialPath_normalized_bound τ hτ hτT B G g hg q Rc C R A hRc hC hA hR d hbA hbK j).trans
    have hn := mul_nonneg
      (show 0 ≤ sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A) by positivity)
      (majorant_nonneg R hRn d j)
    nlinarith
  have h := EulerCylinderSlowCurl.normalized_derivative_block_bound P D.T g hg
    D.FInv.field D.inverseDerivative (potentialPath τ hτ hτT B G) (potentialTimePath τ hτ hτT B G)
    (potentialPath_orbit τ hτ hτT B G) (potentialTimePath_orbit τ hτ hτT B G) D.FInv.translation_contDiff D.inverseDerivative_orbit
    q Rc C R (6*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A)) hRc hC (by positivity) hR
    hbI hbIt d hQ (potentialTimePath_normalized_bound τ hτ hτT B G g hg q Rc C R A hRc hC hA hR d hbA hbAt hbK hbKt) n
  exact h.trans_eq (by ring)

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The complete quantitative forced transverse provider

Source-only budgets fixed before the forcing give actual A, A_t, π, dπ,
Q, Q_t, C and C_t bounds linear in its amplitude. All eight outputs use the
same external radius and fixed mixed Sobolev order. They spend at most four
derivative shifts, within the manuscript's ten-shift allowance.
-/

noncomputable section

namespace EulerTransversePacketJoin.Budget

open Set ContinuousLinearMap EulerSmoothLimit EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerPacketProfileRecursion
  EulerParameterWordGevrey EulerGevrey EulerContinuousTimeWeight EulerCylinderSobolev
  EulerSourceNormalResidualBounds
open scoped ContDiff

private theorem standard_norm (i : Fin 4) : ‖standardDirection i‖ ≤ 1 := by
  cases i using Fin.cases <;> simp [Prod.norm_def]

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {q : ℕ}
  (L : Budget D τ hτ hτT B (Fin 4) q) (N : NormalBudget D q L.R)

def pressureAmplitude : ℝ := P*pressureCost (Fin 4) q N.Ri N.C N.C 1 L.commonCost
def potentialAmplitude : ℝ := 3*N.blockAmplitude*(P*L.commonCost)
def potentialTimeAmplitude : ℝ := 6*N.blockAmplitude*(P*L.commonCost)
def correctorAmplitude : ℝ := 27*N.blockAmplitude^2*(P*L.commonCost)
def correctorTimeAmplitude : ℝ := 108*N.blockAmplitude^2*(P*L.commonCost)

variable {raw : VectorField} (G : Forcing P D raw) (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hforce : ∀ n, block standardDirection q (fun a => pathTranslate P a
    (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G))) n 0 ≤ A*majorant L.R d n)

include hA hforce

theorem velocity_common_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B G))) n 0 ≤
        (L.commonCost*A)*majorant L.R (d+3) n :=
  (L.velocity_bound G standardDirection standard_norm A hA d hforce n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L.velocityCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_bounds.1) (d+3) n))

theorem derivative_common_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B G))) n 0 ≤
        (L.commonCost*A)*majorant L.R (d+3) n :=
  (L.derivative_bound G standardDirection standard_norm A hA d hforce n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L.derivativeCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_bounds.1) (d+3) n))

theorem pressure_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (pressurePath τ hτ hτT B G))) n 0 ≤
        (L.pressureAmplitude (P := P) N*A)*majorant L.R (d+3) n := by
  have hf (j : ℕ) : block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G))) j 0 ≤ A*majorant L.R (d+3) j :=
    (hforce j).trans (mul_le_mul_of_nonneg_left
      (majorant_mono_shift L.R L.radius_bounds.1 d (d+3) j (by omega)) hA)
  have h := source_pressure_bound τ hτ hτT B G L.fullProfile L.fullProfile_pos
    standardDirection standard_norm q N.Rc N.C N.C N.Ri L.R A (L.commonCost*A)
    N.Rc_nonneg N.C_nonneg N.C_nonneg hA (mul_nonneg L.commonCost_nonneg hA)
    N.inverse_radius N.pressure_radius N.normal_bound N.strain_bound (d+3) hf
    (L.velocity_common_bound G A hA d hforce) n
  exact h.trans_eq (by unfold pressureAmplitude pressureCost; ring)

theorem pressure_gradient_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (scalarGradientField τ hτ hτT B G).path)) n 0 ≤
        (3*L.pressureAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have h := scalarGradientField_normalized_bound τ hτ hτT B G L.fullProfile L.fullProfile_pos
    q L.R (L.pressureAmplitude (P := P) N*A) (d+3) (L.pressure_bound N G A hA d hforce) n
  simpa only [show d+3+1=d+4 by omega,mul_assoc] using h

theorem potential_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (potentialPath τ hτ hτT B G))) n 0 ≤
        (L.potentialAmplitude (P := P) N*A)*majorant L.R (d+3) n := by
  have hc := N.coefficient_bounds
  have h := potentialPath_normalized_bound τ hτ hτT B G L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (L.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg L.commonCost_nonneg hA) N.radius (d+3)
    (L.velocity_common_bound G A hA d hforce) (fun j a => (hc.2.2 j a).2.2.1) n
  exact h.trans_eq (by unfold potentialAmplitude NormalBudget.blockAmplitude; ring)

theorem potential_time_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (potentialTimePath τ hτ hτT B G))) n 0 ≤
        (L.potentialTimeAmplitude (P := P) N*A)*majorant L.R (d+3) n := by
  have hc := N.coefficient_bounds
  have h := potentialTimePath_normalized_bound τ hτ hτT B G L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (L.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg L.commonCost_nonneg hA) N.radius (d+3)
    (L.velocity_common_bound G A hA d hforce) (L.derivative_common_bound G A hA d hforce)
    (fun j a => (hc.2.2 j a).2.2.1) (fun j a => (hc.2.2 j a).2.2.2) n
  exact h.trans_eq (by unfold potentialTimeAmplitude NormalBudget.blockAmplitude; ring)

theorem corrector_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (correctorPath τ hτ hτT B G))) n 0 ≤
        (L.correctorAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have hc := N.coefficient_bounds
  have h := correctorPath_normalized_bound τ hτ hτT B G L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (L.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg L.commonCost_nonneg hA) N.radius (d+3)
    (L.velocity_common_bound G A hA d hforce)
    (fun j a => (hc.2.2 j a).2.2.1) (fun j a => (hc.2.2 j a).1) n
  rw [show d+3+1=d+4 by omega] at h
  exact h.trans_eq (by unfold correctorAmplitude NormalBudget.blockAmplitude; ring)

theorem corrector_time_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (correctorTimePath τ hτ hτT B G))) n 0 ≤
        (L.correctorTimeAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have hc := N.coefficient_bounds
  have h := correctorTimePath_normalized_bound τ hτ hτT B G L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (L.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg L.commonCost_nonneg hA) N.radius (d+3)
    (L.velocity_common_bound G A hA d hforce) (L.derivative_common_bound G A hA d hforce)
    (fun j a => (hc.2.2 j a).2.2.1) (fun j a => (hc.2.2 j a).2.2.2)
    (fun j a => (hc.2.2 j a).1) (fun j a => (hc.2.2 j a).2.1) n
  rw [show d+3+1=d+4 by omega] at h
  exact h.trans_eq (by unfold correctorTimeAmplitude NormalBudget.blockAmplitude; ring)

end EulerTransversePacketJoin.Budget
end
end EulerChunkUnit

section EulerChunkUnit

/-! A single spare shift absorbs every fixed linear-operator amplitude at the same radius. -/

namespace EulerGevrey

theorem amplitude_absorbed (A R : ℝ) (hA : 0 ≤ A) (hAR : A ≤ R) (d n : ℕ) :
    A*majorant R d n ≤ majorant R (d+1) n := by
  have hcount : 1 ≤ (d+1)^2 := by
    simpa only [one_pow] using Nat.pow_le_pow_left (by omega : 1 ≤ d+1) 2
  have h := finite_cost_absorbed A R hA hAR 1 (d+1) n (by omega) hcount
  simpa only [Nat.cast_one,mul_one,Nat.add_sub_cancel] using h

end EulerGevrey

namespace EulerPacketCylinderField.Field

open EulerGevrey EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d e : ℕ} {R A : ℝ}

theorem WordBound.absorb_amplitude (hG : G.WordBound q R A d) (hA : 0 ≤ A) (hAR : A ≤ R) :
    G.WordBound q R 1 (d+1) := by
  intro n
  simpa only [one_mul] using (hG n).trans (amplitude_absorbed A R hA hAR d n)

theorem WordBound.absorb_amplitude_to (hG : G.WordBound q R A d)
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hAR : A ≤ R) (hde : d+1 ≤ e) : G.WordBound q R 1 e :=
  (hG.absorb_amplitude hA hAR).mono_shift hR zero_le_one hde

end EulerPacketCylinderField.Field
end EulerChunkUnit

section EulerChunkUnit

/-! A single source budget closes every forced transverse grade.  The actual
profile is retained, its positive scalar factor cancels exactly, and one
spare derivative shift pays the fixed operator constants. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerPacketProfileRecursion

theorem smul_profile_pos {K : Type*} [TopologicalSpace K]
    (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) (c : ℝ) (hc : 0 < c) (t : K) :
    0 < (c • g) t := mul_pos hc (hg t)

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
  (c : ℝ) (hc : 0 < c) {q d : ℕ} {R A : ℝ}

theorem WordBound.unscale_profile
    (hG : (G.normalized hT (c • g) (smul_profile_pos g hg c hc)).WordBound q R A d) :
    (G.normalized hT g hg).WordBound q R (c*A) d :=
  hG.changeProfile hT g hg c hc.le (fun _ => le_rfl)

theorem WordBound.scale_profile
    (hG : (G.normalized hT g hg).WordBound q R (A*c) d) :
    (G.normalized hT (c • g) (smul_profile_pos g hg c hc)).WordBound q R A d := by
  have hh := hG.changeProfile hT (c • g) (smul_profile_pos g hg c hc) c⁻¹
    (inv_nonneg.mpr hc.le) (fun t => by
      change g t ≤ c⁻¹*(c*g t)
      rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul])
  have he : c⁻¹*(A*c) = A := by field_simp
  simpa only [he] using hh

end Field
end EulerPacketCylinderField

namespace EulerTransversePacketJoin.Budget

open Set EulerSmoothLimit EulerTransversePacketProvider EulerPacketCylinderField
  EulerPacketProfileRecursion EulerPacketShiftArithmetic EulerContinuousTimeWeight
  EulerParameterWordGevrey EulerGevrey EulerSourceNormalResidualBounds
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  (L : Budget D τ hτ hτT B (Fin 4) 6) (N : NormalBudget D 6 L.R)

theorem pressureAmplitude_nonneg : 0 ≤ L.pressureAmplitude (P := P) N := by
  have hRi := N.Ri_nonneg
  have hC := N.C_nonneg
  have hL := L.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  have hm := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) 6 (4*N.Ri) (3*N.Ri*N.C)
    (by positivity) (by positivity)
  have hM := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) 6 (4*N.Ri) N.C
    (by positivity) hC
  unfold pressureAmplitude pressureCost
  positivity

theorem correctorAmplitude_nonneg : 0 ≤ L.correctorAmplitude (P := P) N := by
  have hL := L.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  unfold correctorAmplitude
  positivity

theorem correctorTimeAmplitude_nonneg : 0 ≤ L.correctorTimeAmplitude (P := P) N := by
  have hL := L.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  unfold correctorTimeAmplitude
  positivity

/-- These four numerical guards depend only on the source data and the fixed
external radius.  They are chosen before the forcing, its amplitude or grade. -/
structure GradeGuards : Prop where
  common : L.commonCost ≤ L.R
  corrector : L.correctorAmplitude (P := P) N ≤ L.R
  correctorTime : L.correctorTimeAmplitude (P := P) N ≤ L.R
  pressureGradient : 3*L.pressureAmplitude (P := P) N ≤ L.R

private theorem grade_shift_room (p : ℕ) (hp : 2 ≤ p) :
    highForceShift p+3+1 ≤ highShift p ∧ highForceShift p+4+1 ≤ highShift p := by
  simp only [highForceShift,highShift]
  omega

variable (W : GradeGuards (P := P) L N) {raw : VectorField}
  (G : Forcing P D raw) (F : Field P D.T raw) (c : ℝ) (hc : 0 < c)
  (p : ℕ) (hp : 2 ≤ p)
  (hforce : (F.normalized D.T_pos.le (c • L.fullProfile)
    (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highForceShift p))

include N W hp hforce

/-- Actual A, A_t, curl corrector, its time derivative, and the literal scalar
pressure gradient satisfy the unit grade budget with the same time profile. -/
theorem grade_bounds :
    ((vectorField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) ∧
    ((vectorDerivativeField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) ∧
    ((correctorField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) ∧
    ((correctorDerivativeField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) ∧
    ((scalarGradientField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) := by
  have hf : (G.forcingField.normalized D.T_pos.le L.fullProfile L.fullProfile_pos).WordBound
      6 L.R c (highForceShift p) := by
    have hh := hforce.unscale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc
    have hh' : (F.normalized D.T_pos.le L.fullProfile L.fullProfile_pos).WordBound
        6 L.R c (highForceShift p) := by simpa only [mul_one] using hh
    exact hh'.transfer _
  have hv : ((vectorField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.commonCost*c) (highForceShift p+3) :=
    L.velocity_common_bound G c hc.le (highForceShift p) hf
  have ht : ((vectorDerivativeField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.commonCost*c) (highForceShift p+3) :=
    L.derivative_common_bound G c hc.le (highForceShift p) hf
  have hC : ((correctorField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.correctorAmplitude (P := P) N*c) (highForceShift p+4) :=
    L.corrector_bound N G c hc.le (highForceShift p) hf
  have hCt : ((correctorDerivativeField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.correctorTimeAmplitude (P := P) N*c) (highForceShift p+4) :=
    L.corrector_time_bound N G c hc.le (highForceShift p) hf
  have hπ : ((scalarGradientField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((3*L.pressureAmplitude (P := P) N)*c) (highForceShift p+4) :=
    L.pressure_gradient_bound N G c hc.le (highForceShift p) hf
  have hroom := grade_shift_room p hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (hv.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1 L.commonCost_nonneg W.common hroom.1
  · exact (ht.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1 L.commonCost_nonneg W.common hroom.1
  · exact (hC.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1 (L.correctorAmplitude_nonneg N) W.corrector hroom.2
  · exact (hCt.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1 (L.correctorTimeAmplitude_nonneg N) W.correctorTime hroom.2
  · exact (hπ.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg (by norm_num) (L.pressureAmplitude_nonneg N)) W.pressureGradient hroom.2

theorem vector_grade_bound :
    ((vectorField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) :=
  (L.grade_bounds N W G F c hc p hp hforce).1

theorem derivative_grade_bound :
    ((vectorDerivativeField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) :=
  (L.grade_bounds N W G F c hc p hp hforce).2.1

theorem corrector_grade_bound :
    ((correctorField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) :=
  (L.grade_bounds N W G F c hc p hp hforce).2.2.1

theorem corrector_derivative_grade_bound :
    ((correctorDerivativeField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) :=
  (L.grade_bounds N W G F c hc p hp hforce).2.2.2.1

theorem pressure_gradient_grade_bound :
    ((scalarGradientField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound 6 L.R 1 (highShift p) :=
  (L.grade_bounds N W G F c hc p hp hforce).2.2.2.2

end EulerTransversePacketJoin.Budget
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Compact smooth fields have actual smooth mixed L² translation orbits

This is a full Fréchet derivative in the four-dimensional covering space.
The compact support argument controls every small covering translation,
including its angular component, before dominated L² differentiation.
-/

noncomputable section

namespace EulerCylinderCompact

open Set MeasureTheory ContinuousLinearMap Filter EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerMetricTransport
  EulerLiftedWeakDerivative EulerPressureSpatialRegularity EulerLpDerivative
  EulerTransportDerivatives
open scoped ContDiff Topology

universe u

variable (P : ℝ) [Fact (0 < P)]

structure CompactField (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : LiftDomain P → V
  compact : HasCompactSupport field
  smooth : ∀ x, ContDiff ℝ ∞ (localFieldLift P field x)

namespace CompactField

variable {P} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fact (0 < P)] in
theorem continuous (A : CompactField P V) : Continuous A.field :=
  smoothField_continuous P A.field A.smooth

def toLp (A : CompactField P V) : CylinderL2 P V :=
  (A.continuous.memLp_of_hasCompactSupport A.compact).toLp A.field

theorem toLp_ae (A : CompactField P V) : A.toLp =ᵐ[liftMeasure P] A.field :=
  (A.continuous.memLp_of_hasCompactSupport A.compact).coeFn_toLp

def derivative (A : CompactField P V) : CompactField P (LiftTangent →L[ℝ] V) where
  field := fieldFDeriv P A.field
  compact := fieldFDeriv_compact P A.field A.compact
  smooth := fieldFDeriv_smooth P A.field A.smooth

omit [Fact (0 < P)] in
theorem derivative_bound (A : CompactField P V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x a, ‖fderiv ℝ (localFieldLift P A.field x) a‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := (A.derivative.compact.isCompact_range A.derivative.continuous).isBounded.exists_pos_norm_le
  refine ⟨C,hC.le,fun x a => ?_⟩
  have hx := hb (A.derivative.field (x.1+a.1,x.2+(a.2 : AddCircle P))) (mem_range_self _)
  change ‖fieldFDeriv P A.field (x.1+a.1,x.2+(a.2 : AddCircle P))‖ ≤ C at hx
  rw [fieldFDeriv,fderiv_localFieldLift_shift] at hx
  exact hx

omit [Fact (0 < P)] in
/-- One compact set contains every translate by a covering vector of norm at most one. -/
theorem translation_support (A : CompactField P V) :
    ∃ K : Set (LiftDomain P), IsCompact K ∧ tsupport A.field ⊆ K ∧
      ∀ a : LiftTangent, ‖a‖ ≤ 1 → ∀ x ∉ K, A.field (x+coveringMap P a) = 0 := by
  let K := (fun p : LiftDomain P × LiftTangent => p.1-coveringMap P p.2) ''
    (tsupport A.field ×ˢ Metric.closedBall (0 : LiftTangent) 1)
  have hK : IsCompact K := (A.compact.isCompact.prod (isCompact_closedBall _ _)).image
    (continuous_fst.sub ((coveringMap_isOpenQuotient P).continuous.comp continuous_snd))
  refine ⟨K,hK,?_,?_⟩
  · intro x hx
    refine ⟨(x,0),⟨hx,by simp⟩,?_⟩
    simp [coveringMap]
  · intro a ha x hx
    by_contra hn
    apply hx
    refine ⟨(x+coveringMap P a,a),⟨subset_tsupport A.field hn,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using ha
    · exact add_sub_cancel_right x (coveringMap P a)

theorem increment_bound (A : CompactField P V) :
    ∃ M : LiftDomain P → ℝ, MemLp M 2 (liftMeasure P) ∧ (∀ x, 0 ≤ M x) ∧
      ∀ a : LiftTangent, ‖a‖ ≤ 1 → ∀ x,
        ‖A.field (x+coveringMap P a)-A.field x‖ ≤ M x*‖a‖ := by
  obtain ⟨C,hC,hb⟩ := A.derivative_bound
  obtain ⟨K,hK,hsub,hshift⟩ := A.translation_support
  refine ⟨K.indicator (fun _ => C),memLp_indicator_const 2 hK.isClosed.measurableSet C
    (Or.inr hK.measure_ne_top),fun x => Set.indicator_nonneg (fun _ _ => hC) x,?_⟩
  intro a ha x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := localFieldLift P A.field x) (s := Set.univ)
      (fun b _ => (A.smooth x).differentiable (by simp) b) (fun b _ => hb x b)
      (convex_univ : Convex ℝ (Set.univ : Set LiftTangent)) (Set.mem_univ 0) (Set.mem_univ a)
    change ‖A.field (x.1+a.1,x.2+(a.2 : AddCircle P))-A.field x‖ ≤ C*‖a‖
    simpa only [localFieldLift,Prod.fst_zero,Prod.snd_zero,AddCircle.coe_zero,
      add_zero,sub_zero] using hh
  · have hzero : A.field x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hsub hs))
    simp only [hshift a ha x hx,hzero,sub_zero,norm_zero,Set.indicator_of_notMem hx,zero_mul,le_refl]

theorem hasFDerivAt_zero (A : CompactField P V) :
    HasFDerivAt (fun a : LiftTangent => translate P a A.toLp)
      (derivativeMap (liftMeasure P) A.derivative.toLp) 0 := by
  obtain ⟨M,hM,hM0,hb⟩ := A.increment_bound
  refine hasFDerivAt_of_dominated (liftMeasure P)
    (fun a : LiftTangent => translate P a A.toLp)
    (fun a x => A.field (x+coveringMap P a)) ?_ A.derivative.toLp ?_ M hM (Eventually.of_forall hM0) ?_
  · intro a
    filter_upwards [translate_ae P a A.toLp,
      (measurePreserving_translation P (coveringMap P a)).quasiMeasurePreserving.ae A.toLp_ae]
      with x ht hx
    exact ht.trans hx
  · filter_upwards [A.derivative.toLp_ae] with x hx
    rw [hx]
    exact ((A.smooth x).differentiable (by simp) 0).hasFDerivAt
  · filter_upwards [Metric.ball_mem_nhds (0 : LiftTangent) zero_lt_one] with a ha
    apply Eventually.of_forall
    intro x
    simpa only [coveringMap,Prod.fst_zero,Prod.snd_zero,AddCircle.coe_zero,Prod.mk_zero_zero,add_zero] using
      hb a ((by simpa only [Metric.mem_ball,dist_zero_right] using ha : ‖a‖ < 1).le) x

theorem derivativeMap_translation (D : CylinderL2 P (LiftTangent →L[ℝ] V)) (a : LiftTangent) :
    derivativeMap (liftMeasure P) (translate P a D) =
      (translate P a).toContinuousLinearMap.comp (derivativeMap (liftMeasure P) D) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [derivativeMap_ae (liftMeasure P) (translate P a D) v,translate_ae P a D,
    translate_ae P a (derivativeMap (liftMeasure P) D v),
    (measurePreserving_translation P (coveringMap P a)).quasiMeasurePreserving.ae
      (derivativeMap_ae (liftMeasure P) D v)] with x hm ht hv hd
  change derivativeMap (liftMeasure P) (translate P a D) v x = translate P a (derivativeMap (liftMeasure P) D v) x
  rw [hm,ht,hv,hd]

theorem translation_hasFDerivAt (A : CompactField P V) (a : LiftTangent) :
    HasFDerivAt (fun b : LiftTangent => translate P b A.toLp)
      (derivativeMap (liftMeasure P) (translate P a A.derivative.toLp)) a := by
  rw [derivativeMap_translation]
  exact EulerIsometricAction.hasFDerivAt_all (translate P) (translate_add P)
    A.toLp _ A.hasFDerivAt_zero a

theorem translation_fderiv (A : CompactField P V) :
    fderiv ℝ (fun a : LiftTangent => translate P a A.toLp) =
      fun a => derivativeBundling (liftMeasure P) (translate P a A.derivative.toLp) :=
  funext (fun a => (A.translation_hasFDerivAt a).fderiv)

private theorem translation_contDiff_aux (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : CompactField P V),
      ContDiff ℝ n (fun a : LiftTangent => translate P a A.toLp) := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (translate_continuous P A.toLp)
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv]
    refine ⟨fun a => (A.translation_hasFDerivAt a).differentiableAt,by simp,?_⟩
    rw [A.translation_fderiv]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : ℕ∞ω))
      (E := CylinderL2 P (LiftTangent →L[ℝ] V)) (F := LiftTangent →L[ℝ] CylinderL2 P V)
      (derivativeBundling (liftMeasure P))).comp (ih (LiftTangent →L[ℝ] V) A.derivative)

/-- All four covering directions are differentiated in the actual L² norm. -/
theorem translation_contDiff (A : CompactField P V) :
    ContDiff ℝ ∞ (fun a : LiftTangent => translate P a A.toLp) :=
  contDiff_infty.mpr (fun n => translation_contDiff_aux n V A)

end CompactField
end EulerCylinderCompact
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The literal compact terminal datum χ₁(y) fδ(θ) ξT.  The periodic variable
has period 2π.  The constant vector is multiplied by the spatial cutoff
before it is placed in the genuine cylinder L² space.
-/

noncomputable section

namespace EulerPacketTerminalDatum

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerSpatialCutoffs EulerPeriodicProfile
  EulerCylinderCompact EulerLpCylinderTranslation
open scoped ContDiff

abbrev period : ℝ := 2 * Real.pi

instance period_pos : Fact (0 < period) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

def scalarField (δ : ℝ) (x : LiftDomain period) : ℝ :=
  innerCutoff x.1 * (profile_periodic δ).lift x.2

def field {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) (x : LiftDomain period) : U := scalarField δ x • ξ

@[simp] theorem scalarField_coe (δ : ℝ) (y : Space) (θ : ℝ) :
    scalarField δ (y,(θ : AddCircle period)) = innerCutoff y * profile δ θ := by
  simp only [scalarField,Function.Periodic.lift_coe]

@[simp] theorem field_coe {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) (y : Space) (θ : ℝ) :
    field δ ξ (y,(θ : AddCircle period)) = (innerCutoff y * profile δ θ) • ξ := by
  rw [field,scalarField_coe]

theorem local_scalarField (δ : ℝ) (y : Space) (θ : ℝ) :
    localFieldLift period (scalarField δ) (y,(θ : AddCircle period)) =
      fun a : LiftTangent => innerCutoff (y+a.1) * profile δ (θ+a.2) := by
  funext a
  change scalarField δ (y+a.1,(θ : AddCircle period)+(a.2 : AddCircle period)) = _
  rw [← AddCircle.coe_add,scalarField_coe]

theorem scalarField_smooth (δ : ℝ) (hδ : 0 < δ) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (scalarField δ) x) := by
  rcases x with ⟨y,θ⟩
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk_surjective θ
  rw [← hs,local_scalarField]
  exact (innerCutoff_contDiff.comp (contDiff_const.add contDiff_fst)).mul
    ((profile_contDiff δ hδ).comp (contDiff_const.add contDiff_snd))

theorem field_smooth {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (field δ ξ) x) :=
  (scalarField_smooth δ hδ x).smul contDiff_const

def supportSet : Set (LiftDomain period) := tsupport innerCutoff ×ˢ Set.univ

theorem supportSet_compact : IsCompact supportSet :=
  innerCutoff_compactSupport.prod isCompact_univ

theorem field_zero_outside {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) (x : LiftDomain period) (hx : x.1 ∉ tsupport innerCutoff) :
    field δ ξ x = 0 := by
  simp only [field,scalarField,image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_smul]

theorem field_support {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) : tsupport (field δ ξ) ⊆ supportSet := by
  apply closure_minimal _ supportSet_compact.isClosed
  intro x hx
  refine ⟨?_,Set.mem_univ _⟩
  by_contra hn
  exact hx (field_zero_outside δ ξ x hn)

theorem field_compact {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) : HasCompactSupport (field δ ξ) :=
  supportSet_compact.of_isClosed_subset (isClosed_tsupport _) (field_support δ ξ)

def compactField {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) : CompactField period U where
  field := field δ ξ
  compact := field_compact δ ξ
  smooth := field_smooth δ hδ ξ

def terminal {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) : CylinderL2 period U := (compactField δ hδ ξ).toLp

theorem terminal_ae {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) : terminal δ hδ ξ =ᵐ[liftMeasure period] field δ ξ :=
  (compactField δ hδ ξ).toLp_ae

theorem terminal_orbit_contDiff {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) :
    ContDiff ℝ ∞ (fun a : LiftTangent => translate period a (terminal δ hδ ξ)) :=
  (compactField δ hδ ξ).translation_contDiff

theorem field_odd {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) (x : LiftDomain period) : field δ ξ (-x) = -field δ ξ x := by
  rcases x with ⟨y,θ⟩
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk_surjective θ
  rw [← hs]
  change field δ ξ (-y,-(s : AddCircle period)) = -field δ ξ (y,(s : AddCircle period))
  rw [← AddCircle.coe_neg,field_coe,field_coe,innerCutoff_even,profile_odd,mul_neg,neg_smul]

theorem profile_integral_zero (δ : ℝ) :
    (∫ θ in (0 : ℝ)..period, profile δ θ) = 0 := by
  have h := (profile_periodic δ).intervalIntegral_add_eq 0 (-Real.pi)
  have he : -Real.pi + period = Real.pi := by ring
  simpa only [zero_add,he,profile_mean_zero] using h

theorem field_integral_zero {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (δ : ℝ) (ξ : U) (y : Space) :
    (∫ θ in (0 : ℝ)..period, field δ ξ (y,(θ : AddCircle period))) = 0 := by
  simp only [field_coe,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul,profile_integral_zero,mul_zero,zero_smul]

end EulerPacketTerminalDatum
end
end EulerChunkUnit


