-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CM.idealInvariantsOneOrbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:45:20.354425+00:00
-- url     : https://prove2.me/submissions/c3d716e6-33fd-445d-bf06-356334cf4bff

import Mathlib
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_fd.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalikaStatement
import Definitions.hex_e5.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IdealInvariantsOneOrbit
import Theorems.hex_06.hex_af.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_oneOrbit
import Theorems.hex_fe.hex_bb.Thm_GlobalTheory_T_complex_multiplication_jacquet_shalika


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CM
namespace GlobalTheory.CompanionTheory.CM
theorem _root_.solution : GlobalTheory.Published.IdealInvariantsOneOrbitSt :=
  GlobalTheory.Published.ComplexMultiplicationJSt.oneOrbit GlobalTheory.T.complex_multiplication_jacquet_shalika
end GlobalTheory.CompanionTheory.CM
