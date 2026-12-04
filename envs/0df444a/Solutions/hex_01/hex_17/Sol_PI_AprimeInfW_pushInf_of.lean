-- Prove2me | solution 1 for PI.AprimeInfW.pushInf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:07:14.92461+00:00
-- url     : https://prove2.me/submissions/803c1af8-e73e-4240-b877-1387768b56b5

import Mathlib
import Definitions.hex_8a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AinfValueOf
import Definitions.hex_7e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushCut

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
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (h1 : InvPush) (h2 : InvFib) (h3 : LFPush) (h4 : LFFib) (h5 : OrbUniq) (h6 : ConstTest) :
    PushInf := by
  intro D X hb FdN FdN' u u' ψ hX hM hS hG hT μinf νinf fibInf hμ hν hfib
  have hP : PushHyp X u' ψ hT μinf νinf fibInf := ⟨⟨hb, FdN, FdN', u, hX⟩, hM, hS, hG, hμ, hν, hfib⟩
  obtain ⟨φ, hφ, hp, hf, he⟩ := h6 X u' ψ hT μinf νinf fibInf hP
  have hsupp : fibInf (TI X u' hT) (FbI X u' hT)ᶜ = 0 := hfib.1 _
  have hne : fibInf (TI X u' hT) ≠ 0 := by
    intro h; rw [h, lintegral_zero_measure] at hp; exact lt_irrefl _ hp
  obtain ⟨c, hc⟩ := h5 X u' ψ hT μinf νinf fibInf hP _ _ (h1 X u' ψ hT μinf νinf fibInf hP)
    (h2 X u' ψ hT μinf νinf fibInf hP) (h3 X u' ψ hT μinf νinf fibInf hP).1 hsupp
    (h3 X u' ψ hT μinf νinf fibInf hP).2 (h4 X u' ψ hT μinf νinf fibInf hP) hne
  have e2 : ∫⁻ y, φ y ∂(X.measG.μGinf.map (orbM X u')) = c * ∫⁻ y, φ y ∂(fibInf (TI X u' hT)) := by
    rw [hc, lintegral_smul_measure, smul_eq_mul]
  have hcK : c = ENNReal.ofReal (KVal X u') :=
    (ENNReal.mul_left_inj hp.ne' hf.ne).1 (e2.symm.trans he)
  rw [hc, hcK]
  rfl
end PI.AprimeInfW
