-- Prove2me | Definitions.hex_91.hex_0b.Def_Development_AutomorphicArithmetic_EtaleIdempotents_ExistsOrthogonalIdempotentsSubordinateOfEtaleSec
-- name    : Development_AutomorphicArithmetic_EtaleIdempotents_ExistsOrthogonalIdempotentsSubordinateOfEtaleSec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:56:46.309993+00:00
-- url     : https://prove2.me/theorems/910b73d4-d3d5-5b67-8fff-fe9cab5a836b
-- title:
--   Exists Orthogonal Idempotents Subordinate Of Etale Sec
-- statement:
--   Definitions and structural lemmas for Exists Orthogonal Idempotents Subordinate Of Etale Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/ExistsOrthogonalIdempotentsSubordinateOfEtaleSec.lean

import Definitions.hex_19.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineComparison
import Definitions.hex_b1.hex_d3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFactsAlt
import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
import Definitions.hex_06.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSecChart
import Definitions.hex_c8.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PPtChart
import Definitions.hex_cc.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PMatchVal
import Definitions.hex_ed.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSnBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison UpperTheory.Gal.crystallineComparison


