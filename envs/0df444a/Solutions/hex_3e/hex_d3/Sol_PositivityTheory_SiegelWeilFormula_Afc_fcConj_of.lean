-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Afc.fcConj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:22:42.630042+00:00
-- url     : https://prove2.me/submissions/7fd50ad5-c802-4cca-8b2d-ab83b19dd759

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_59.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ExistsGlCol
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
import Definitions.hex_75.hex_94.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_CongUnip
import Theorems.hex_5c.hex_96.Thm_PositivityTheory_SiegelWeilFormula_Afc_fc_U
import Theorems.hex_e3.hex_c8.Thm_PositivityTheory_SiegelWeilFormula_Afc_fc_deg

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Afc
theorem _root_.solution : AuxiliaryPrimeFunction → FcConj := fun _ _F _E _ _ _ _ _ _σ d L _nb _lam _𝓖 hc =>
  ⟨fun T hT => fc_deg L hc T hT, fun _uM _ν _𝓤 hU T T' hs φ _ hφ u hu x => fc_U L hc hU T T' hs φ hφ u hu x⟩
end PositivityTheory.SiegelWeilFormula.Afc
