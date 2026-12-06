-- Prove2me | Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:59:57.913589+00:00
-- url     : https://prove2.me/theorems/cb68af55-7083-5fb2-ad98-fce1d4e26bc6
-- title:
--   Automorphic Forms Le Sm
-- statement:
--   Definitions and structural lemmas for Automorphic Forms Le Sm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/AutomorphicFormsLeSm.lean

import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
import Definitions.hex_d3.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetInterTranslateFinite
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_1a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsCuspidalOfConstantTermEqZero
import Definitions.hex_f8.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetHeightBound
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_b9.hex_c3.Thm_UpperTheory_V_Cm_grpEq_mem_archCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace UpperTheory.V.Cm
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
omit [NumberField E] [IsTotallyComplex E] in
theorem toUnits_mk (y : GL (Fin a) (Cinf E)) (h : y.val ∈ Matrix.unitaryGroup (Fin a) (Cinf E)) :
    Unitary.toUnits (⟨y.val, h⟩ : Kinf E a) = y := Units.ext rfl
def cptEq : Kinf E a ≃* archCompact E a where
  toFun k := ⟨grpEq E a (Unitary.toUnits k), (grpEq_mem_archCompact _).2 k.2⟩
  invFun k := ⟨((grpEq E a).symm k.1).val, (grpEq_mem_archCompact _).1 (by rw [MulEquiv.apply_symm_apply]; exact k.2)⟩
  left_inv k := Subtype.ext (congrArg Units.val ((grpEq E a).symm_apply_apply (Unitary.toUnits k)))
  right_inv k := Subtype.ext ((grpEq E a).eq_symm_apply.1 (toUnits_mk E a _ _))
  map_mul' k l := Subtype.ext (by
    change grpEq E a (Unitary.toUnits (k * l)) = grpEq E a _ * grpEq E a _
    rw [map_mul, map_mul])
variable {E a}
end UpperTheory.V.Cm


