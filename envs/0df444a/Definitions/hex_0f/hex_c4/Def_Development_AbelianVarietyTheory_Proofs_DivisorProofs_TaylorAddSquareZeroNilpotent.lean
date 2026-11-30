-- Prove2me | Definitions.hex_0f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorAddSquareZeroNilpotent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorAddSquareZeroNilpotent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T01:38:48.441327+00:00
-- url     : https://prove2.me/theorems/0fc4551f-4626-557d-a4bc-0837ce443c79
-- title:
--   Taylor Add Square Zero Nilpotent
-- statement:
--   Definitions and structural lemmas for Taylor Add Square Zero Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorAddSquareZeroNilpotent.lean

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_da.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWordEqCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
namespace GlobalTheory.PeriodFamily
section Alg
variable {I R D : Type*} [Fintype I] [DecidableEq I] [CommRing R] [CommRing D] [Algebra R D]
end Alg
end GlobalTheory.PeriodFamily


