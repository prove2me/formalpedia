-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KWhit.sdEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:13:14.972517+00:00
-- url     : https://prove2.me/submissions/7fda179b-3c71-40de-8d08-3511f80dbf5d

import Definitions.hex_c7.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_RelAlg
import Definitions.hex_b4.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianAdelesStatement
import Definitions.hex_30.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianTuplesStatement
import Definitions.hex_bf.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_SdEx
import Theorems.hex_71.hex_bf.Thm_GlobalTheory_T_exists_selfdual_measure_hermitian_adeles
import Theorems.hex_23.hex_ed.Thm_GlobalTheory_T_exists_selfdual_measure_hermitian_tuples


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
namespace PositivityTheory.SiegelWeilFormula.KWhit
theorem _root_.solution : SdEx := by
  intro F E _ _ _ _ _ σ hcm M J hJ ψ hψ n
  exact ⟨GlobalTheory.T.exists_selfdual_measure_hermitian_tuples F E σ hcm M J hJ ψ hψ n, GlobalTheory.T.exists_selfdual_measure_hermitian_adeles F E σ hcm ψ hψ n⟩
end PositivityTheory.SiegelWeilFormula.KWhit
