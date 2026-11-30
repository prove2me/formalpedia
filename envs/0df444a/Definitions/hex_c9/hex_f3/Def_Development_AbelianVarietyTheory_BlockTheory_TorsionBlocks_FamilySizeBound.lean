-- Prove2me | Definitions.hex_c9.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FamilySizeBound
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FamilySizeBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:53:07.563708+00:00
-- url     : https://prove2.me/theorems/c9f36f01-575c-57b9-abc5-2a1f1cee0fc5
-- title:
--   Family Size Bound
-- statement:
--   Definitions and structural lemmas for Family Size Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/FamilySizeBound.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.FamilySizeBound
open Formalism.BasicNotions Formalism.MainNotions
def sizeAt (D : D7) (j : ℕ) (ρ : D.what₂.Tau) : ℝ := wj D (j + 1) ρ
def DataAt {D : D7} (L : SizeData₂ D) (C0 : ℝ) : Prop :=
  ∃ Δ : ℝ, StandardLattice.DataB D L.sc C0 Δ (sizeAt D)
def DataFam {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C0 x0 : ℝ, 0 < C0 ∧ ∀ x : ℝ, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, DataAt (Fm.L x i) C0
def Statement : Prop := ∀ (eps : ℝ) (Fm : FamP eps), DataFam Fm
end GlobalTheory.IndefiniteRowSideFullHecke.FamilySizeBound


