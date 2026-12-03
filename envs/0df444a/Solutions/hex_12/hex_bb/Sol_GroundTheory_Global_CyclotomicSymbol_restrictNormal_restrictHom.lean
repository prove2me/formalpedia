-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.restrictNormal_restrictHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:27.728556+00:00
-- url     : https://prove2.me/submissions/64ac15af-d235-4218-b367-ac01dbe1e900

import Mathlib
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield
variable (K F : FiniteSubfield)
variable [IsGalois ℚ F.1]
variable [IsMulCommutative (F.1 ≃ₐ[ℚ] F.1)]
omit [IsMulCommutative (F.1 ≃ₐ[ℚ] F.1)]
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (g : K.1.fixingSubgroup) :
    ((restrictHom (E := compositum K F) g).restrictScalars ℚ).restrictNormal F.1 =
      (g : ℚ̄ ≃ₐ[ℚ] ℚ̄).restrictNormal F.1 := by
  ext y
  have h1 := AlgEquiv.restrictNormal_commutes
    ((restrictHom (E := compositum K F) g).restrictScalars ℚ) F.1 y
  have h2 := AlgEquiv.restrictNormal_commutes (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) F.1 y
  exact (congrArg Subtype.val h1).trans h2.symm
end GroundTheory.Global.CyclotomicSymbol
