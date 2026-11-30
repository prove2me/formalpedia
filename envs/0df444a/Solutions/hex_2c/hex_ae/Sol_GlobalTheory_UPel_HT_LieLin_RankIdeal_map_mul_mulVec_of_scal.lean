-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieLin.RankIdeal.map_mul_mulVec_of_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T23:06:45.464398+00:00
-- url     : https://prove2.me/submissions/15001f68-f2e1-4a2a-8fa3-be7023f9704c

import Mathlib
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
import Definitions.hex_a5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartProjectionMatrixMapMulVecOfEigenvector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
variable {B K : Type} [CommRing B] [CommRing K] {n : ℕ} (g : B →+* K) (v : Fin n → K)
namespace GlobalTheory.UPel.HT.LieLin.RankIdeal
theorem _root_.solution {X Y : Matrix (Fin n) (Fin n) B} {c d : K}
    (hX : X.map g *ᵥ v = c • v) (hY : Y.map g *ᵥ v = d • v) : (X * Y).map g *ᵥ v = (c * d) • v := by
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hY, Matrix.mulVec_smul, hX, smul_smul, mul_comm]
end GlobalTheory.UPel.HT.LieLin.RankIdeal
