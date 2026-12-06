-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.trA_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:58:38.866729+00:00
-- url     : https://prove2.me/submissions/ce41cb76-6c2e-4d17-a87a-a3a353fc787f

import Definitions.hex_79.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWB
import Definitions.hex_c9.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIdemEx
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Theorems.hex_1e.hex_4c.Thm_PositivityTheory_Rg_Rsw_L_LFixW_trace_map
import Theorems.hex_a1.hex_81.Thm_PositivityTheory_Rg_Rsw_L_LFixW_evInf_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU Filter
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
open Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.StdUnn
variable {D : D7}
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution (z : AE D) (w : InfinitePlace D.host.F) :
    (trA z).1 w = Algebra.trace w.Completion (w.Completion ⊗[D.host.F] D.host.E) (compInf D.host.F D.host.E w z) := by
  rw [← evInf_apply]
  exact (trace_map (evInf D.host.F w) z).symm
end PositivityTheory.Rg.Rsw.L.LFixW
