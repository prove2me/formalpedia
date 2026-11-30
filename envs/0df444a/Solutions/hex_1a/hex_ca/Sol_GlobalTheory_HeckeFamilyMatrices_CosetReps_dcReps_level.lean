-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.dcReps_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:37.255809+00:00
-- url     : https://prove2.me/submissions/7b59e546-d72b-4ea8-9c87-b392284d303d

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_05.hex_a5.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_tq_reps
import Theorems.hex_f1.hex_45.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_ul_reps
import Theorems.hex_0e.hex_50.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diam_reps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution : ∀ (N l : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → (∀ (q : ℕ) (σ : SL(2, ℤ)), q.Prime → ¬ q ∣ N * l → IsDiam N l (q : ZMod N) σ → IsDCReps (Lev N l) (dg 1 q) (tqFam q σ)) ∧ IsDCReps (Lev N l) (dg 1 l) (ulFam l) ∧ ∀ (d : ZMod N) (σ : SL(2, ℤ)), IsDiam N l d σ → IsDCReps (Lev N l) (mat σ) (fun _ : Unit => mat σ) := by
  intro N l _ hl hlN
  exact ⟨fun q σ hq hqNl hσ => tq_reps hq hqNl σ hσ, ul_reps hl hlN, fun d σ hσ => diam_reps d σ hσ⟩
end GlobalTheory.HeckeFamilyMatrices.CosetReps
