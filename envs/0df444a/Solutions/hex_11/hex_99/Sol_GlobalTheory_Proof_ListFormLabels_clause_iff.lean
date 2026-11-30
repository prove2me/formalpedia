-- Prove2me | solution 1 for GlobalTheory.Proof.ListFormLabels.clause_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:43:40.390267+00:00
-- url     : https://prove2.me/submissions/4044be90-c1a0-4d5f-8143-46748fdac19d

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
import Theorems.hex_89.hex_a5.Thm_GlobalTheory_Proof_ListFormLabels_blocks_iff
import Theorems.hex_51.hex_6e.Thm_GlobalTheory_Proof_ListFormLabels_tameGen_tg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ListFormLabels
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal
namespace GlobalTheory.Proof.ListFormLabels
theorem _root_.solution (D : D7) (σ : D.what₂.FT) (k : Fin 2) (v : D.nd.PlG k) :
    ListFormAt D σ k v ↔
      (BlockRootsAt D σ k v ∧
        (D.ntypes.cuspidal σ → ∀ lam : D.what₂.places.Pl, D.what₂.places.resChar lam ≠ D.host.g k →
          TameAt D σ k v lam)) :=
  and_congr (blocks_iff _ _ _)
    (forall_congr' fun _ => ⟨fun h => h (tameGen_tg D k v), fun h _ => h⟩)
end GlobalTheory.Proof.ListFormLabels
