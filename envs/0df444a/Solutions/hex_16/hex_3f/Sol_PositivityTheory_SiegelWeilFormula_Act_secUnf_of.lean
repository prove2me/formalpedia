-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.secUnf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:24:35.146673+00:00
-- url     : https://prove2.me/submissions/1040b347-735a-43fa-8b16-62ec3f031713

import Definitions.hex_f5.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ImportsAlt
import Definitions.hex_10.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContSingle
import Definitions.hex_a8.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ParabolicUnipotents
import Definitions.hex_5a.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_SecUnfOfCLaw
import Theorems.hex_e3.hex_13.Thm_PositivityTheory_SiegelWeilFormula_Act_secUnf_of_cLaw
import Theorems.hex_68.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_Act_cLawEx
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act
namespace PositivityTheory.SiegelWeilFormula.Act
theorem _root_.solution : AbsConv → SecUnf := fun hA => secUnf_of_cLaw hA cLawEx
end PositivityTheory.SiegelWeilFormula.Act
