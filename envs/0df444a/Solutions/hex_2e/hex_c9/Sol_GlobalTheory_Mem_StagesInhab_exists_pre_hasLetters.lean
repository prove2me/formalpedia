-- Prove2me | solution 1 for GlobalTheory.Mem.StagesInhab.exists_pre_hasLetters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:36:22.634082+00:00
-- url     : https://prove2.me/submissions/d6ec48fe-7612-4c2c-af4e-99c878f4d471

import Mathlib
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_e2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColsRowsRestPos
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
import Definitions.hex_f6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InhabitedStage
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_4c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocStageInhabited
import Definitions.hex_44.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInnerProductSpace
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatBoundPre
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Theorems.hex_b5.hex_39.Thm_GlobalTheory_Mem_exists_pre_two_words


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.Mem.StagesInhab
namespace GlobalTheory.Mem.StagesInhab
theorem _root_.solution : ∃ P : Pre, HasLetters P ∧ Nonempty (PreX P) ∧ 2 ≤ Fintype.card P.Word := by
  obtain ⟨P, h1, h2, -, -, h3⟩ := exists_pre_two_words
  exact ⟨P, h3, h1, h2⟩
end GlobalTheory.Mem.StagesInhab
