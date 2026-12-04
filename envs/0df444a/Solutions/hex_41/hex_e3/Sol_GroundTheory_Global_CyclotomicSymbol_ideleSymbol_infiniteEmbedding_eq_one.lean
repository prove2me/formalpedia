-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.ideleSymbol_infiniteEmbedding_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:16:09.312318+00:00
-- url     : https://prove2.me/submissions/dc5d44db-4323-4111-bc10-73ac3b384277

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_d8.hex_e5.Thm_GroundTheory_Global_IdeleNorm_nonempty_infinitePlacesOver
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_fa.hex_ea.Thm_GroundTheory_Global_infiniteLocalSymbol_apply
import Theorems.hex_1e.hex_31.Thm_GroundTheory_Global_infiniteLocalSymbol_of_not_isReal
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)
variable {F : Type*} [Field F] [NumberField F]
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (L : Type*) [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [IsMulCommutative (L ≃ₐ[F] L)] (w : InfinitePlace F) (z : (w.Completion)ˣ)
    (hz : ∀ hw : w.IsReal, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (z : w.Completion)) :
    ideleSymbol F L (infiniteEmbedding w z) = 1 := by
  rw [ideleSymbol_infiniteEmbedding]
  by_cases hw : w.IsReal
  · obtain ⟨w'⟩ := IdeleNorm.nonempty_infinitePlacesOver L w
    rw [infiniteLocalSymbol_apply L w hw w' z, if_neg (not_lt.2 (hz hw).le)]
  · rw [infiniteLocalSymbol_of_not_isReal L w hw, MonoidHom.one_apply]
end GroundTheory.Global.CyclotomicSymbol
