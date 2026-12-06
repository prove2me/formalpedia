-- Prove2me | solution 2 for GlobalTheory.T.integral_hermitian_volume_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T23:25:21.526463+00:00
-- url     : https://prove2.me/submissions/6f62ae17-bcdb-4d07-9db1-870e37d80127

import Mathlib
import Definitions.hex_22.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianVolumeOne
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_02.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianVolumeOneStatement
import Theorems.hex_1a.hex_2d.Thm_GlobalTheory_CompanionTheory_GoodHerm_volume_integral_hermitian_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.HermitianLatticeVolumeOne := by
  first | exact @GlobalTheory.CompanionTheory.GoodHerm.volume_integral_hermitian_one | exact GlobalTheory.CompanionTheory.GoodHerm.volume_integral_hermitian_one | (intros; apply GlobalTheory.CompanionTheory.GoodHerm.volume_integral_hermitian_one <;> assumption)
end _root_.GlobalTheory.T
