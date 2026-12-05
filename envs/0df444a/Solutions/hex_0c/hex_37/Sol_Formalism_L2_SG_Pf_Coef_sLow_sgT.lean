-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.sLow_sgT
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:07.94857+00:00
-- url     : https://prove2.me/submissions/576a98ef-5ca5-4865-9726-4895f50c62dc

import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL
import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_f6.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Classical ValuativeRel
variable {R : Type} [CommRing R] {r : ℕ}
theorem solution (A : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : Formalism.DoubleCosetMeasures.sLow (Sg R r * A.transpose * Sg R r) = -Formalism.DoubleCosetMeasures.sUp A := by
  unfold Formalism.DoubleCosetMeasures.sLow Formalism.DoubleCosetMeasures.sUp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.val + 1 < r + 1
  · rw [dif_pos h, dif_pos h]
    simp only [Sg, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
    have e : r - j.val = (r - (j.val + 1)) + 1 := by omega
    have hx : (-1 : R) ^ (r - (j.val + 1)) * (-1 : R) ^ (r - (j.val + 1)) = 1 := by
      rw [← mul_pow]; simp
    rw [e, pow_succ]
    linear_combination (-(A j ⟨j.val + 1, h⟩)) * hx
  · rw [dif_neg h, dif_neg h, neg_zero]
