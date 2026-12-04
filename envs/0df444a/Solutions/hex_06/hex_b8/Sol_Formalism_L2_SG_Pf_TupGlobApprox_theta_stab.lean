-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlobApprox.theta_stab
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T21:17:10.733189+00:00
-- url     : https://prove2.me/submissions/5e3cbbd5-ace0-4731-af85-09109883da50

import Definitions.hex_bc.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobMoveOf
import Definitions.hex_ff.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MapInvMul
import Definitions.hex_d5.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolGrp
import Definitions.hex_5c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxAd
import Definitions.hex_42.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxLoc
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_76.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SignTransposeTwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount ValuativeRel
variable {K : Type*} [CommRing K] {r : ℕ}
theorem solution {a Y b : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (h : a * Y * b = Y) :
    (Sg K r * b.transpose * Sg K r) * (Sg K r * Y.transpose * Sg K r) * (Sg K r * a.transpose * Sg K r) =
      Sg K r * Y.transpose * Sg K r := by
  have hs : Sg K r * Sg K r = 1 := by
    unfold Formalism.L2.SG.Pf.AtPt.Sg
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext b; rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have ht : (Sg K r).transpose = Sg K r := by
    unfold Formalism.L2.SG.Pf.AtPt.Sg; exact Matrix.diagonal_transpose _
  have h' : b.transpose * Y.transpose * a.transpose = Y.transpose := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc, h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Sg K r) (Sg K r), hs, Matrix.one_mul,
    ← Matrix.mul_assoc (Sg K r) (Sg K r), hs, Matrix.one_mul]
  conv_rhs => rw [← h']
  simp only [Matrix.mul_assoc]
