-- Prove2me | Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLevelFixedVectorsDefiniteUnitaryEqProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLevelFixedVectorsDefiniteUnitaryEqProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:39:12.56851+00:00
-- url     : https://prove2.me/theorems/678807fe-4eea-56a0-bea1-d46b3bffff0f
-- title:
--   Finrank Level Fixed Vectors Definite Unitary Eq Prod
-- statement:
--   Definitions and structural lemmas for Finrank Level Fixed Vectors Definite Unitary Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLevelFixedVectorsDefiniteUnitaryEqProd.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompOfSurjective
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_28.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntegralFixedVectorsEqOneAlmostAllStatement
import Definitions.hex_64.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ISupRangeWeightMapsEqTopDefiniteUnitary
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
namespace GlobalTheory.BCT.DimFac
open GlobalTheory.DefU GlobalTheory.DefU.LocRet GlobalTheory.BCT.GlobLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (n) in

def proj (S : Set (Pl E)) : InfinitePlace E ⊕ S → UA E n →* UA E n :=
  Sum.elim (fun v => (embU n v.embedding).subtype.comp (embRet v.embedding)) fun w => ret0 w.1 n
def lev (S : Set (Pl E)) (K' : ∀ w : Pl E, Subgroup (UL n w)) : Subgroup (UA E n) :=
  (globLev S K').map (finU E n).subtype
variable {S : Set (Pl E)}
variable {K' : ∀ w : Pl E, Subgroup (UL n w)}
end GlobalTheory.BCT.DimFac


