-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.finConst_of_all_hosts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T02:11:44.569307+00:00
-- url     : https://prove2.me/submissions/cda49e3d-040f-4beb-a2ef-9e48cb3b83de

import Mathlib
import Definitions.hex_c1.hex_77.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
import Definitions.hex_2c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteConstantAllHoldsStatement
import Definitions.hex_42.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteConstantHolds
import Theorems.hex_9e.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FinConstAll_finConst
import Theorems.hex_f8.hex_e0.Thm_GlobalTheory_T_finite_constant_all_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : FinConst :=
  FinConstAll.finConst GlobalTheory.T.finite_constant_all_holds
end GlobalTheory.CompanionTheory.Ar.Flat
