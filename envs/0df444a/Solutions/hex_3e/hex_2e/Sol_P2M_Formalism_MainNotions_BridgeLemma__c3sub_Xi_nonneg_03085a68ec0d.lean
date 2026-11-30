-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__c3sub_Xi_nonneg_03085a68ec0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:18.249143+00:00
-- url     : https://prove2.me/submissions/3102277f-9fc8-49ab-a5f8-c60cff8ab674

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Theorems.hex_76.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_NT_ge_677c515f0def

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (HH A1 : ℝ) (hA : 0 ≤ A1) (hH : 0 ≤ HH) (s : ℕ) : 0 ≤ XiS D u HH A1 s := by
  have hNT := c3sub_NT_ge D u
  have hm : ∀ t, 0 ≤ massS D t := by
    intro t
    unfold massS massU Formalism.HermitianLatticesTheory.mass
    split_ifs
    · exact Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    · exact le_rfl
  unfold XiS Xi
  split_ifs
  all_goals first
    | exact div_nonneg (mul_nonneg (hm _) (hm _)) (hm _)
    | exact le_rfl
    | (apply mul_nonneg <;> first
        | (apply pow_nonneg; exact mul_nonneg (by assumption) (by first | positivity | linarith))
        | (apply Real.rpow_nonneg; exact mul_nonneg (by assumption) (by first | positivity | linarith)))
end Formalism.MainNotions.BridgeLemma₂
