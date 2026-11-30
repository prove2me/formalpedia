-- Prove2me | Definitions.hex_a5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartProjectionMatrixMapMulVecOfEigenvector
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartProjectionMatrixMapMulVecOfEigenvector
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T23:03:29.955479+00:00
-- url     : https://prove2.me/theorems/a5b13273-68cd-4eab-b0b1-5ff3a5e8e496
-- title:
--   Eigen Part Projection Matrix Map Mul Vec Of Eigenvector
-- statement:
--   Definitions and structural lemmas for Eigen Part Projection Matrix Map Mul Vec Of Eigenvector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenPartProjectionMatrixMapMulVecOfEigenvector.lean

import Mathlib
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
namespace GlobalTheory.UPel.HT.LieLin.RankIdeal
section Scal
variable {B K : Type} [CommRing B] [CommRing K] {n : ℕ} (g : B →+* K) (v : Fin n → K)
end Scal
end GlobalTheory.UPel.HT.LieLin.RankIdeal


