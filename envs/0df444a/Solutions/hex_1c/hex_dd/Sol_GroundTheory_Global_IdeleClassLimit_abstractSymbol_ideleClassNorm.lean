-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_ideleClassNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:30.345199+00:00
-- url     : https://prove2.me/submissions/9366ea18-bb5c-46a9-b07c-913896c390bc

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Theorems.hex_b1.hex_83.Thm_GroundTheory_Global_IdeleClassLimit_normTateZero_normClass
import Theorems.hex_b1.hex_34.Thm_GroundTheory_Global_FiniteSubfield_quotientGaloisEquiv_mk
import Theorems.hex_6c.hex_b3.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_apply
import Theorems.hex_5e.hex_df.Thm_GroundTheory_Global_IdeleClassLimit_classFieldAxiom
import Theorems.hex_e4.hex_7f.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_symm_normTateZero
import Theorems.hex_72.hex_74.Thm_GroundTheory_LocalField_Abstract_galRestrict_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.FiniteSubfield.quotientGaloisEquiv_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable {K L K' L' : FiniteSubfield} [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [hKL' : Fact (K' ≤ L')]
  [(L'.1.fixingSubgroup.subgroupOf K'.1.fixingSubgroup).Normal]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (hK : K ≤ K') (hL : L ≤ L') (c : IdeleClassGroup K'.1)
    (g : K'.1.fixingSubgroup) (hg : abstractSymbol K' L' c = Abelianization.of (restrictHom g)) :
    abstractSymbol K L (FiniteSubfield.ideleClassNorm hK c) =
      Abelianization.of (restrictHom (⟨g, IntermediateField.fixingSubgroup_le
        (show K.1 ≤ K'.1 from hK) g.2⟩ : K.1.fixingSubgroup)) := by
  set D := classFieldTheory.toClassFieldData
  have e : (reciprocityEquiv K' L').symm (normClass K' L' c) =
      Abelianization.of (QuotientGroup.mk (s := (L'.openSubgroup : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)).subgroupOf
        K'.openSubgroup) g) := by
    apply (quotientGaloisEquiv K' L').abelianizationCongr.injective
    rw [abelianizationCongr_of, quotientGaloisEquiv_mk]
    exact hg
  rw [abstractSymbol_apply, ← normTateZero_normClass hK hL c]
  have h2 := D.reciprocityAbEquiv_symm_normTateZero classFieldTheory.classFieldAxiom
    (openSubgroup_le hKL.out) (openSubgroup_le hKL'.out) (openSubgroup_le hK) (openSubgroup_le hL)
    (normClass K' L' c)
  rw [h2, e, Abelianization.map_of, Abelianization.map_of, galRestrict_mk]
  rfl
end GroundTheory.Global.IdeleClassLimit
