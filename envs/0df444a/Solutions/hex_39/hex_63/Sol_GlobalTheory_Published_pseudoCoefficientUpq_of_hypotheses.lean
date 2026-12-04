-- Prove2me | solution 1 for GlobalTheory.Published.pseudoCoefficientUpq_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:12:25.546625+00:00
-- url     : https://prove2.me/submissions/c8dacdd6-ad13-4724-87fa-6c2676052465

import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteCoefficientsAnalytic
import Definitions.hex_8e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CharacterRegularityFiniteLength
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
import Definitions.hex_4a.hex_2e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspidalOrbitalIntegrals
import Definitions.hex_0e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFiniteStatement
import Definitions.hex_f7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleAdmissibleFiniteLengthStatement
import Definitions.hex_f3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TemperedKFiniteCoefficientsStatement
import Definitions.hex_40.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudoCoefficientUnitaryPq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fc.hex_26.Thm_GlobalTheory_T_admissible_unitary_K_finite
import Theorems.hex_01.hex_ad.Thm_GlobalTheory_T_irreducible_admissible_finite_length
import Theorems.hex_5d.hex_23.Thm_GlobalTheory_T_tempered_K_finite_coefficients


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution (hUA : IrreducibleUnitaryAdmissible) (hKA : KFiniteCoefficientsAnalytic)
    (hCR : CharacterRegularityFiniteLength) (hPE : PseudoCoefficientExistence) (hCO : CuspidalOrbitalIntegrals) :
    PseudoCoefficientUpq := by
  intro n ε X _ _ σ h μ _
  haveI := h.1
  obtain ⟨f, hf, hbi, hpt⟩ := hPE n ε X σ h μ
  have hadm : IsAdmRep ε σ := (GlobalTheory.T.admissible_unitary_K_finite.1 hUA) n ε X σ h.2.2.1 h.2.2.2.1
  have hfl : HasFiniteLength ε σ := (GlobalTheory.T.irreducible_admissible_finite_length hKA n ε X σ ⟨h.2.1, hadm, h.2.2.2.1⟩).2
  obtain ⟨Θ, hΘ⟩ := hCR n ε μ X σ hadm hfl
  have hch : IsCharFn (ujMat ε) μ (ujRep h.2.2.1) Θ := hΘ.1
  refine ⟨f, hbi, ⟨hf, hpt.1, ?_, ?_, ⟨Θ, hch, ?_⟩⟩⟩
  · intro U _ _ _ π hu hi ht hne
    exact hpt.2 U π hu hi (GlobalTheory.T.tempered_K_finite_coefficients hUA n ε μ U π hu hi ht) hne
  · intro s hs hnc dt _ _
    exact (hCO n ε X σ h μ f hf hbi hpt Θ hch s hs dt).2 hnc
  · intro s hs hc dt _ _
    exact (hCO n ε X σ h μ f hf hbi hpt Θ hch s hs dt).1 hc
end GlobalTheory.Published
