-- Prove2me | solution 1 for PI.AprimeInfW.constTest_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:15.775585+00:00
-- url     : https://prove2.me/submissions/967421ef-8de4-4794-949b-585645627941

import Mathlib
import Definitions.hex_7e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushCut
import Definitions.hex_b6.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstCut
import Theorems.hex_f7.hex_28.Thm_PI_AprimeInfW_rmulT_one
import Theorems.hex_c5.hex_eb.Thm_PI_AprimeInfW_eq_of_setLIntegral
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (hG : GramMeas) (hO : OrbMeas) (hK : KPos) (hP : PolarLoc) (hC : PushCont) (hL : HermLF) :
    ConstTest := by
  intro D X u' ψ hT μinf νinf fibInf hH
  obtain ⟨Ω, a, KT, hΩ, ha1, hac, hKT, hKc, hPol⟩ := hP X u' ψ hT μinf νinf fibInf hH
  have hK0 : 0 < KVal X u' := hK X u' ψ hT μinf νinf fibInf hH
  obtain ⟨φ, hφc, hφm, hφs, hφU, hφ0, hIpos, hIfin, hIc⟩ := hC X u' ψ hT μinf νinf fibInf hH a ha1 hac
  obtain ⟨V, hV, hVf⟩ := hL X u' ψ hT μinf νinf fibInf hH
  have hfib := hH.2.2.2.2.2.2
  have : νinf.IsAddHaarMeasure := hH.2.2.2.2.2.1.1
  have : BorelSpace (HmI X) := ⟨rfl⟩
  have hΦm : Measurable fun y => ENNReal.ofReal (φ y) := ENNReal.measurable_ofReal.comp hφm

  let Ff : HmI X → ENNReal := fun T => ∫⁻ y, ENNReal.ofReal (φ y) ∂(fibInf T)
  let Fp : HmI X → ENNReal := fun T =>
    (ENNReal.ofReal (KT T))⁻¹ * ∫⁻ g, ENNReal.ofReal (φ (g • rmulT X (a T) (Y0 X u'))) ∂X.measG.μGinf
  have step1 : ∀ S ⊆ Ω, MeasurableSet S → ∫⁻ T in S, Ff T ∂νinf = ∫⁻ T in S, Fp T ∂νinf := by
    intro S hSΩ hS
    have hGS := hG X S hS
    have c2 := hfib.2.1 ((gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' (Subtype.val '' S)).indicator
      fun y => ENNReal.ofReal (φ y)) (hΦm.indicator hGS)
    rw [lintegral_indicator hGS, Measure.restrict_restrict hGS, hPol _ hΦm S hSΩ hS] at c2
    have inner : ∀ b, ∫⁻ v, (gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' (Subtype.val '' S)).indicator
        (fun y => ENNReal.ofReal (φ y)) v ∂(fibInf b) = S.indicator Ff b := by
      intro b
      have hae : ∀ᵐ y ∂(fibInf b), y ∈ gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' {Subtype.val b} ∩ IndI X :=
        ae_iff.2 (hfib.1 b)
      by_cases hb : b ∈ S
      · rw [Set.indicator_of_mem hb Ff]
        apply lintegral_congr_ae
        filter_upwards [hae] with y hy
        have hy1 := Set.mem_singleton_iff.1 (Set.mem_preimage.1 hy.1)
        exact Set.indicator_of_mem (Set.mem_preimage.2 (show gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J y ∈ Subtype.val '' S
          from ⟨b, hb, hy1.symm⟩)) _
      · rw [Set.indicator_of_notMem hb Ff]
        calc _ = ∫⁻ _, (0 : ENNReal) ∂(fibInf b) := by
                apply lintegral_congr_ae
                filter_upwards [hae] with y hy
                have hy1 := Set.mem_singleton_iff.1 (Set.mem_preimage.1 hy.1)
                refine Set.indicator_of_notMem ?_ _
                rintro ⟨c, hc, hcy⟩
                have hcb : c = b := Subtype.val_injective (hcy.trans hy1)
                exact hb (hcb ▸ hc)
          _ = 0 := lintegral_zero
    calc ∫⁻ T in S, Ff T ∂νinf = ∫⁻ T, S.indicator Ff T ∂νinf := (lintegral_indicator hS _).symm
      _ = ∫⁻ b, ∫⁻ v, (gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' (Subtype.val '' S)).indicator
            (fun y => ENNReal.ofReal (φ y)) v ∂(fibInf b) ∂νinf := by
          congr 1; funext b; exact (inner b).symm
      _ = ∫⁻ T in S, Fp T ∂νinf := c2.symm

  have c3 := hfib.2.2 φ hφc hφs hφU
  have hFfeq : Ff = fun T => ENNReal.ofReal (∫ v, φ v ∂(fibInf T)) := by
    funext T
    exact (ofReal_integral_eq_lintegral_ofReal (c3.1 T (Set.mem_univ _))
      (Eventually.of_forall fun y => hφ0 y)).symm
  have hFfc : ContinuousAt Ff (TI X u' hT) := by
    rw [hFfeq]
    exact (ENNReal.continuous_ofReal.comp (continuousOn_univ.1 c3.2)).continuousAt

  have hKinv : (ENNReal.ofReal (KT (TI X u' hT)))⁻¹ ≠ ⊤ := by
    rw [hKT]; exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hK0).ne'
  have hI1 : ∫⁻ g, ENNReal.ofReal (φ (g • rmulT X (a (TI X u' hT)) (Y0 X u'))) ∂X.measG.μGinf ≠ ⊤ := by
    rw [ha1, rmulT_one]; exact hIfin.ne
  have hKc' : ContinuousAt (fun T => (ENNReal.ofReal (KT T))⁻¹) (TI X u' hT) :=
    tendsto_inv_iff.2 (ENNReal.continuous_ofReal.continuousAt.comp hKc)
  have hFpc : ContinuousAt Fp (TI X u' hT) := ENNReal.Tendsto.mul hKc' (Or.inr hI1) hIc (Or.inr hKinv)

  have heq : Ff (TI X u' hT) = Fp (TI X u' hT) := eq_of_setLIntegral νinf hΩ hV hVf hFfc hFpc step1
  have hFp0 : Fp (TI X u' hT) = (ENNReal.ofReal (KVal X u'))⁻¹ *
      ∫⁻ g, ENNReal.ofReal (φ (g • Y0 X u')) ∂X.measG.μGinf := by
    show (ENNReal.ofReal (KT (TI X u' hT)))⁻¹ * _ = _
    rw [hKT, ha1, rmulT_one]
  have hmap : ∫⁻ y, ENNReal.ofReal (φ y) ∂(X.measG.μGinf.map (orbM X u')) =
      ∫⁻ g, ENNReal.ofReal (φ (g • Y0 X u')) ∂X.measG.μGinf :=
    lintegral_map hΦm (hO X u')
  have hk0 : ENNReal.ofReal (KVal X u') ≠ 0 := (ENNReal.ofReal_pos.2 hK0).ne'
  have hkT : ENNReal.ofReal (KVal X u') ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF : ∫⁻ y, ENNReal.ofReal (φ y) ∂(fibInf (TI X u' hT)) = (ENNReal.ofReal (KVal X u'))⁻¹ *
      ∫⁻ g, ENNReal.ofReal (φ (g • Y0 X u')) ∂X.measG.μGinf := heq.trans hFp0
  refine ⟨fun y => ENNReal.ofReal (φ y), hΦm, ?_, ?_, ?_⟩
  · rw [hF]; exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hkT) hIpos.ne'
  · rw [hF]; exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hK0)) hIfin
  · rw [hF, hmap, ← mul_assoc, ENNReal.mul_inv_cancel hk0 hkT, one_mul]
end PI.AprimeInfW
