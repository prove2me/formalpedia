-- Prove2me | solution 1 for GlobalTheory.ThA.QuotCut.isOrbQuot_withDensity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:09:30.932715+00:00
-- url     : https://prove2.me/submissions/31726e22-9787-4b7e-8f1e-de4371a33af3

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_16.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrbQuotWithDensity
import Theorems.hex_c2.hex_de.Thm_GlobalTheory_ThA_QuotCut_weil
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P.Dx2.OrbJ
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.QuotCut
namespace GlobalTheory.ThA.QuotCut
theorem _root_.solution : ∀ (k r : ℕ) (L : LocBessel k r) (x : B.Mat k r) (μR : Measure (Mt k r)) (θ : PairSp k r → ℝ) (cN : ℝ), IsRatioN k r cN → L.κN ≠ ⊤ → x ∈ B.GV k r → B.IsHaarOn (RStab k r x) μR → Measurable θ → (∀ p, 0 ≤ θ p) → (∀ p : PairSp k r, Matrix.of p.1.2 ∈ Nset k r → Matrix.of p.2.2 ∈ Nset k r → Matrix.of p.1.1 ∈ UWset k r L.z → Matrix.of p.2.1 ∈ UWset k r L.z' → ∫ a, θ (stabAct x (Matrix.of a) p) ∂μR = 1) → IsOrbQuot L x μR ((pairMeas L).withDensity fun p => ENNReal.ofReal (θ p)) := by
  intro k r L x μR θ cN hcN hκ hx hR hθ hθ0 h1
  have hxu : IsUnit x.det := WeylGroupFacts.isUnit_of_uh hx
  have hH : B.IsHaarOn (Nset k r) (Formalism.FourierDecayAlt.D.muN k r) := P.Dx2.MN.haar r
  have : IsFiniteMeasureOnCompacts (Formalism.FourierDecayAlt.D.muN k r) := ⟨fun K hK => hH.finite_compact K hK⟩
  have : SigmaFinite (Formalism.FourierDecayAlt.D.muN k r) := inferInstance
  have hμN : L.μN = (L.κN * ENNReal.ofReal cN) • Formalism.FourierDecayAlt.D.muN k r := by
    have e1 : Formalism.MainNotions.S.haarLie (Nset k r) L.κN = L.κN • Formalism.MainNotions.S.haarLie (Nset k r) 1 := by
      unfold Formalism.MainNotions.S.haarLie
      rw [one_smul]
    show Formalism.MainNotions.S.haarLie (Nset k r) L.κN = _
    rw [e1, hcN.2, smul_smul]
  have : SFinite L.μN := by rw [hμN]; infer_instance
  have : SigmaFinite L.μW := L.hμW.1.1
  have : SigmaFinite L.μW' := L.hμW'.1.1
  have : SFinite (pairMeas L) := by unfold pairMeas; infer_instance
  have hN : ∀ b ∈ Nset k r, MeasurePreserving (fun c : Mt k r => (Matrix.of.symm (b * Matrix.of c) : Mt k r))
      L.μN L.μN := by
    intro b hb
    have hc : Continuous (fun c : Mt k r => Matrix.of c) := continuous_id
    have hbc : Continuous (fun _ : Mt k r => b) := continuous_const
    refine ⟨(continuous_pi fun i => continuous_pi fun j => (hbc.matrix_mul hc).matrix_elem i j).measurable, ?_⟩
    rw [hμN, Measure.map_smul]
    congr 1
    exact hH.left b hb
  have hinv : ∀ a ∈ C6.Rset x, MeasurePreserving (C6.actR x a) (pairMeas L) (pairMeas L) := by
    intro a ha
    have e : C6.actR x a = Prod.map (Prod.map id (fun c : Mt k r => (Matrix.of.symm (a * Matrix.of c) : Mt k r)))
        (Prod.map id (fun c : Mt k r => (Matrix.of.symm (x⁻¹ * a * x * Matrix.of c) : Mt k r))) := rfl
    rw [e]
    exact ((MeasurePreserving.id L.μW).prod (hN a ha.1)).prod ((MeasurePreserving.id L.μW').prod (hN _ ha.2))
  have aW : ∀ᵐ h ∂L.μW, Matrix.of h ∈ UWset k r L.z := ae_iff.mpr L.hμW.1.2.2.1
  have aW' : ∀ᵐ h ∂L.μW', Matrix.of h ∈ UWset k r L.z' := ae_iff.mpr L.hμW'.1.2.2.1
  have aN : ∀ᵐ n ∂L.μN, Matrix.of n ∈ Nset k r := by
    refine ae_iff.mpr ?_
    rw [hμN, Measure.smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _ hH.conc
  have aP : ∀ᵐ p ∂pairMeas L, (Matrix.of p.1.1 ∈ UWset k r L.z ∧ Matrix.of p.1.2 ∈ Nset k r) ∧
      (Matrix.of p.2.1 ∈ UWset k r L.z' ∧ Matrix.of p.2.2 ∈ Nset k r) := by
    show ∀ᵐ p ∂((L.μW.prod L.μN).prod (L.μW'.prod L.μN)), _
    have q1 : ∀ᵐ z ∂(L.μW.prod L.μN), Matrix.of z.1 ∈ UWset k r L.z ∧ Matrix.of z.2 ∈ Nset k r :=
      (Measure.quasiMeasurePreserving_fst.ae aW).and (Measure.quasiMeasurePreserving_snd.ae aN)
    have q2 : ∀ᵐ z ∂(L.μW'.prod L.μN), Matrix.of z.1 ∈ UWset k r L.z' ∧ Matrix.of z.2 ∈ Nset k r :=
      (Measure.quasiMeasurePreserving_fst.ae aW').and (Measure.quasiMeasurePreserving_snd.ae aN)
    exact (Measure.quasiMeasurePreserving_fst.ae q1).and (Measure.quasiMeasurePreserving_snd.ae q2)
  have h1' : ∀ᵐ p ∂pairMeas L, ∫⁻ a, ENNReal.ofReal (θ (C6.actR x (Matrix.of a) p)) ∂μR = 1 := by
    refine aP.mono fun p hp => ?_
    have hI := h1 p hp.1.2 hp.2.2 hp.1.1 hp.2.1
    have hint : Integrable (fun a : Mt k r => θ (stabAct x (Matrix.of a) p)) μR := by
      by_contra hni
      rw [integral_undef hni] at hI
      exact zero_ne_one hI
    have := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun a => hθ0 _)
    rw [hI, ENNReal.ofReal_one] at this
    exact this.symm
  unfold IsOrbQuot
  intro f hf
  exact weil x hxu μR hR (pairMeas L) hinv (fun p => ENNReal.ofReal (θ p)) (ENNReal.measurable_ofReal.comp hθ)
    h1' f hf
end GlobalTheory.ThA.QuotCut
