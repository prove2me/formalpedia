-- Prove2me | solution 1 for GlobalTheory.BCT.DimFac.inl_mem_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:17.00909+00:00
-- url     : https://prove2.me/submissions/68a92194-34ce-4196-add7-31c9239f6af0

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompOfSurjective
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_28.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntegralFixedVectorsEqOneAlmostAllStatement
import Definitions.hex_64.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ISupRangeWeightMapsEqTopDefiniteUnitary
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLevelFixedVectorsDefiniteUnitaryEqProd
import Theorems.hex_aa.hex_a8.Thm_GlobalTheory_BCT_DimFac_mem_lev
import Theorems.hex_ef.hex_46.Thm_GlobalTheory_BCT_DimFac_cInf_inl
import Theorems.hex_e1.hex_40.Thm_GlobalTheory_BCT_DimFac_cLoc_inl
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_5f.hex_8b.Thm_GlobalTheory_DefU_gl_ext_evGL
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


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
theorem _root_.solution (v : InfinitePlace E) (g : UA E n) : proj n S (.inl v) g ∈ lev S K' ↔ evGL v (cInf g) = 1 := by
  rw [mem_lev, cInf_inl]
  refine ⟨fun h => ?_, fun h => ⟨gl_ext_evGL fun u => ?_, fun w _ => ?_⟩⟩
  · rw [← evGL_cutGL_self, h.1, map_one]
  · rw [map_one]
    by_cases hu : u = v
    · subst hu
      rw [evGL_cutGL_self, h]
    · exact evGL_cutGL_of_ne hu _
  · convert (K' w).one_mem using 1
    exact Subtype.ext (cLoc_inl v g w)
end GlobalTheory.BCT.DimFac
