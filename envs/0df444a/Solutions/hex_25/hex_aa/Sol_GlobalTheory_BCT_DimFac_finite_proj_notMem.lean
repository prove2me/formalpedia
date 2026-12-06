-- Prove2me | solution 1 for GlobalTheory.BCT.DimFac.finite_proj_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:04:39.70606+00:00
-- url     : https://prove2.me/submissions/a90d8ee8-ea1b-420b-b4a6-208c772db2cc

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompOfSurjective
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_28.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntegralFixedVectorsEqOneAlmostAllStatement
import Definitions.hex_64.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ISupRangeWeightMapsEqTopDefiniteUnitary
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLevelFixedVectorsDefiniteUnitaryEqProd
import Theorems.hex_f3.hex_78.Thm_GlobalTheory_BCT_DimFac_inr_mem_lev
import Theorems.hex_29.hex_b3.Thm_GlobalTheory_BCT_DimFac_eventually_cLoc_mem
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_BlockComplement_AE_and
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.DimFac
open GlobalTheory.DefU GlobalTheory.DefU.LocRet GlobalTheory.BCT.GlobLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {S : Set (Pl E)}
variable {K' : ∀ w : Pl E, Subgroup (UL n w)}
namespace GlobalTheory.BCT.DimFac
theorem _root_.solution (hS : IsSection S) (hK : ∀ᶠ w in cofinite, K' w = KL n w) (g : UA E n) :
    {i | proj n S i g ∉ lev S K'}.Finite := by
  refine Set.finite_preimage_inl_and_inr.1 ⟨Set.toFinite _, ?_⟩
  have h := (Filter.eventually_cofinite.1 (hK.and (eventually_cLoc_mem g))).preimage
    (Subtype.val_injective (p := (· ∈ S))).injOn
  refine h.subset fun w hw h' => hw ((inr_mem_lev hS w g).2 ?_)
  rw [h'.1]
  exact h'.2
end GlobalTheory.BCT.DimFac
