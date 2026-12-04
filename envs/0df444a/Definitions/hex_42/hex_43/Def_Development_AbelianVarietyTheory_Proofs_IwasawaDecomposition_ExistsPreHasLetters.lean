-- Prove2me | Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:11:01.857482+00:00
-- url     : https://prove2.me/theorems/4243bfb5-63c0-560f-b410-270d2cc7e3a1
-- title:
--   Exists Pre Has Letters
-- statement:
--   Definitions and structural lemmas for Exists Pre Has Letters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPreHasLetters.lean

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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace StagesInhab
def HasLetters (P : Pre) : Prop :=
  ∃ (Del : ℚ) (letter : P.Word → Fin (P.R.k - 2) → Bool), 0 < Del ∧ Function.Injective letter ∧
    (∀ w τ (l : ℕ) (h : l + 1 < P.R.k - 1), (P.hcW w τ).v ⟨l, by omega⟩ - (P.hcW w τ).v ⟨l + 1, h⟩ = 4 * Del) ∧
    ∀ w τ (l : ℕ) (h : l < P.R.k - 2), (P.hcW w τ).u ⟨l + 1, by omega⟩ =
      (P.hcW w τ).v ⟨l, by omega⟩ - 1 / 2 - (if letter w ⟨l, h⟩ then Del else 0)
end StagesInhab
end GlobalTheory.Mem
end


