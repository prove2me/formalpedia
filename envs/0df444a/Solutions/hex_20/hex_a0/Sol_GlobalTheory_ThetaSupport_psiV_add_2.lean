-- Prove2me | solution 2 for GlobalTheory.ThetaSupport.psiV_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:30:21.618479+00:00
-- url     : https://prove2.me/submissions/8591827e-ac5a-424a-9d34-f432d20e0996

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Theorems.hex_5b.hex_07.Thm_GlobalTheory_ThetaSupport_char_trace
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_de.hex_c0.Thm_GlobalTheory_SplitChart_chart_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.ThetaSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke
variable {D : D7}
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
namespace GlobalTheory.ThetaSupport
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (he : SplitAt D v e) (x y : Fv D.host.F v) :
    psiV D.host.F ψ v (x + y) = psiV D.host.F ψ v x * psiV D.host.F ψ v y := by
  obtain ⟨a, rfl⟩ := (GlobalTheory.SplitChart.chart_comp he).1 x
  obtain ⟨b, rfl⟩ := (GlobalTheory.SplitChart.chart_comp he).1 y
  rw [← RingHom.map_add, ← char_trace, ← char_trace, ← char_trace, mul_add, map_add, AddChar.map_add_eq_mul]
end GlobalTheory.ThetaSupport
