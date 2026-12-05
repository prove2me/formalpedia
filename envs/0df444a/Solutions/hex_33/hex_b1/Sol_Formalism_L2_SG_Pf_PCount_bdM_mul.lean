-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.bdM_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:05:55.442645+00:00
-- url     : https://prove2.me/submissions/c156f559-895c-4e4c-a0b6-bdfcd49e037a

import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Theorems.hex_b5.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
theorem solution {N : ℕ} {R : Type*} [CommRing R] (blk : Fin N → ℕ) (A X : Matrix (Fin N) (Fin N) R)
    (hA : ∀ a c, blk a ≠ blk c → A a c = 0) : bdM blk (A * X) = A * bdM blk X := by
  ext a b
  simp only [bdM, Matrix.of_apply, Matrix.mul_apply]
  by_cases hab : blk a = blk b
  · rw [if_pos hab]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : blk a = blk c
    · rw [if_pos (hc.symm.trans hab)]
    · rw [hA a c hc, zero_mul, zero_mul]
  · rw [if_neg hab]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : blk a = blk c
    · rw [if_neg (fun h => hab (hc.trans h)), mul_zero]
    · rw [hA a c hc, zero_mul]
