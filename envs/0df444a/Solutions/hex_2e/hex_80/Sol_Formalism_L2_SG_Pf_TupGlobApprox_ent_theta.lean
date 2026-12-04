-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlobApprox.ent_theta
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T21:14:52.862166+00:00
-- url     : https://prove2.me/submissions/f20973ca-2011-4247-b8f9-0a82afb4ee85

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
theorem solution {J : AddSubgroup K} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (h : EntIn J M) :
    EntIn J (Sg K r * M.transpose * Sg K r) := by
  have pm : ∀ (k : ℕ) {x : K}, x ∈ J → (-1 : K) ^ k * x ∈ J := by
    intro k x hx
    rcases neg_one_pow_eq_or K k with h | h
    · rw [h, one_mul]; exact hx
    · rw [h, neg_one_mul]; exact J.neg_mem hx
  intro i j
  unfold Formalism.L2.SG.Pf.AtPt.Sg
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, mul_comm]
  exact pm _ (pm _ (h j i))
