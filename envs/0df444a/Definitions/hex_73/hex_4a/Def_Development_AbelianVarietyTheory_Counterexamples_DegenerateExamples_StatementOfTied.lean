-- Prove2me | Definitions.hex_73.hex_4a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_StatementOfTied
-- name    : Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_StatementOfTied
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:03:02.009695+00:00
-- url     : https://prove2.me/theorems/734a1f5a-7182-5761-981f-0f37de998c10
-- title:
--   Statement Of Tied
-- statement:
--   Definitions and structural lemmas for Statement Of Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/StatementOfTied.lean

import Mathlib
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_c9.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FamilySizeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DataRowsCounterexample
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.FamilySizeBound
def FullFam {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C0 x0 : ℝ, 0 < C0 ∧ ∀ x : ℝ, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
    ∃ Δ : ℝ, StandardLattice.DataA (Fm.D x i) (Fm.L x i).sc C0 C0 Δ (sizeAt (Fm.D x i))
def Tied : Prop := ∃ (c : ℝ → ℝ) (x0 : ℝ), ∀ (eps : ℝ) (Fm : FamP eps), 0 < c Fm.CYL ∧
  ∀ x : ℝ, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, DataAt (Fm.L x i) (c Fm.CYL)
end GlobalTheory.DataRowsCounterexample


