-- Prove2me | Definitions.hex_e4.hex_53.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepOfIsSplitOfRank
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepOfIsSplitOfRank
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:06:56.802028+00:00
-- url     : https://prove2.me/theorems/e4537d5e-1138-5fbc-ad0d-e5c8a4916c86
-- title:
--   Exists Clop Rep Of Is Split Of Rank
-- statement:
--   Definitions and structural lemmas for Exists Clop Rep Of Is Split Of Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsClopRepOfIsSplitOfRank.lean

import Mathlib
import Definitions.hex_85.hex_d8.Def_Development_AutomorphicArithmetic_RepresentationRank_RepOfRank
import Definitions.hex_af.hex_c2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepTrivial
import Definitions.hex_66.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepOfDisjointOpenCover
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory


