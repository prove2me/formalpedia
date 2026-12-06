-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.Afc.orbRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:19.012478+00:00
-- url     : https://prove2.me/submissions/f7882904-a27d-4a68-b5e1-cb6b5ec692d9

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
import Definitions.hex_4e.hex_b7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_GramExtendZeroEmbedded
import Theorems.hex_8a.hex_10.Thm_PositivityTheory_SiegelWeilFormula_Afc_orb_zero
import Theorems.hex_d2.hex_1b.Thm_PositivityTheory_SiegelWeilFormula_Afc_orb_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Afc
theorem _root_.solution : OrbRes := fun _F _E _ _ _ _ _ _σ d =>
  ⟨fun hmn T hT Φ => orb_zero d hmn T hT Φ, fun L T T' hs Φ Φ' hr => orb_res L T T' hs Φ Φ' hr⟩
end PositivityTheory.SiegelWeilFormula.Afc
