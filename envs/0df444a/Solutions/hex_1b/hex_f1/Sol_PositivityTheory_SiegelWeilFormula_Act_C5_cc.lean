-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:47:41.018274+00:00
-- url     : https://prove2.me/submissions/52724608-85f5-41a3-bbd4-7a005a131231

import Definitions.hex_3e.hex_43.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_EllA
import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Theorems.hex_eb.hex_f3.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_sig2
import Theorems.hex_50.hex_32.Thm_P2M_PositivityTheory_SiegelWeilFormula_kfour_cA_cA__69a808dedd3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
namespace PositivityTheory.SiegelWeilFormula.Act.C5
theorem _root_.solution (d : SD σ) (z : AE F E) : cA σ (cA σ z) = z := kfour.cA_cA' σ (sig2 d) z
end PositivityTheory.SiegelWeilFormula.Act.C5
