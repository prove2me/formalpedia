-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.range_cycSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:40:11.759716+00:00
-- url     : https://prove2.me/submissions/131a02ce-12df-43d2-aa2a-4702ef7a1088

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_01.hex_1c.Thm_GroundTheory_Global_CyclotomicSymbol_exists_mem_fixingSubgroup_cycRestrict_eq
import Theorems.hex_50.hex_77.Thm_GroundTheory_Global_CyclotomicSymbol_exists_cycSymbol_eq
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution : (cycSymbol K).range = K.1.fixingSubgroup.map cycRestrict := by
  ext τ
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨g, hg, h⟩ := exists_mem_fixingSubgroup_cycRestrict_eq K c
    exact ⟨g, hg, h⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨c, hc⟩ := exists_cycSymbol_eq K hg
    exact ⟨c, hc⟩
end GroundTheory.Global.CyclotomicSymbol
