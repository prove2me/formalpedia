-- Prove2me | solution 1 for GlobalTheory.RankCoinv.Decomp.exists_box_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:54:50.534735+00:00
-- url     : https://prove2.me/submissions/62757acb-9d85-4689-b46a-5ea978eb81b3

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Theorems.hex_83.hex_7d.Thm_GlobalTheory_RankCoinv_Decomp_box_mono
import Theorems.hex_49.hex_93.Thm_GlobalTheory_RankCoinv_Decomp_eq_of_forall_mem_box
import Theorems.hex_b4.hex_c3.Thm_GlobalTheory_HCChar_IsCartanSub_isClosed
import Theorems.hex_e8.hex_dd.Thm_GlobalTheory_RankCoinv_isClopen_box
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_RankCoinv_isCompact_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.RankCoinv GlobalTheory.RankCoinv.Decomp
open GlobalTheory.SplitFlip GlobalTheory.RankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type}
variable [Fintype A] [Fintype D]
namespace GlobalTheory.RankCoinv.Decomp
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) {X : Matrix A D k} {U : Set (Matrix A D k)}
    (hU : U ∈ nhds X) : ∃ n : ℕ, box ϖ X (fun _ => n) ⊆ U := by
  refine exists_subset_nhds_of_isCompact' (V := fun n : ℕ => box ϖ X (fun _ => n))
    (Antitone.directed_ge fun a b h => box_mono hϖ X h) (fun n => isCompact_box ϖ X _)
    (fun n => (isClopen_box ϖ X _).isClosed) ?_
  intro Y hY
  rw [eq_of_forall_mem_box hϖ (Set.mem_iInter.1 hY)]
  exact hU
end GlobalTheory.RankCoinv.Decomp
