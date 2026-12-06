-- Prove2me | Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:59:48.087505+00:00
-- url     : https://prove2.me/theorems/399490f7-5a3a-58d6-9ece-08646af84abb
-- title:
--   Automorphic Forms Le Sm
-- statement:
--   Definitions and structural lemmas for Automorphic Forms Le Sm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/AutomorphicFormsLeSm.lean

import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_6c.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MemArchMaxCompactIffOrthogonalAtInfinitePlaces
import Definitions.hex_76.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicHeightInfGLLeOpNorm
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_1a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsCuspidalOfConstantTermEqZero
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_24.hex_b7.Thm_UpperTheory_mem_archMaxCompact_iff_orthogonal_at_infinitePlaces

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
namespace UpperTheory.V.Fb
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
omit [NumberField E] [IsTotallyReal E] in
theorem toUnits_mk (y : GL (Fin a) (TR.Rinf E)) (h : y.val ∈ Matrix.unitaryGroup (Fin a) (TR.Rinf E)) :
    Unitary.toUnits (⟨y.val, h⟩ : TR.Kinf E a) = y := Units.ext rfl
def cptEq : TR.Kinf E a ≃* archCompact E a where
  toFun k := ⟨grpEq E a (Unitary.toUnits k), (UpperTheory.mem_archMaxCompact_iff_orthogonal_at_infinitePlaces E a _).2 k.2⟩
  invFun k := ⟨((grpEq E a).symm k.1).val, (UpperTheory.mem_archMaxCompact_iff_orthogonal_at_infinitePlaces E a _).1 (by rw [MulEquiv.apply_symm_apply]; exact k.2)⟩
  left_inv k := Subtype.ext (congrArg Units.val ((grpEq E a).symm_apply_apply (Unitary.toUnits k)))
  right_inv k := Subtype.ext ((grpEq E a).eq_symm_apply.1 (toUnits_mk E a _ _))
  map_mul' k l := Subtype.ext (by
    change grpEq E a (Unitary.toUnits (k * l)) = grpEq E a _ * grpEq E a _
    rw [map_mul, map_mul])
variable {E a}
end UpperTheory.V.Fb


