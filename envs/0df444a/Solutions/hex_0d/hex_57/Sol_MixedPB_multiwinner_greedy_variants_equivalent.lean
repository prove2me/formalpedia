-- Prove2me | solution 1 for MixedPB.multiwinner_greedy_variants_equivalent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:54:07.478806+00:00
-- url     : https://prove2.me/submissions/edde3c3c-e6be-467a-b10b-e03a790234f0

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner

set_option autoImplicit false

namespace MixedPB.MWGreedyLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma std_to_early (I : Instance n P) (hc : ∀ p, I.cost p = 1) (B_G : ℝ)
    (S T : Finset P) (h : GreedyRun I B_G .standard S T) :
    GreedyRun I B_G .earlyStopping S T := by
  induction h with
  | stop S hstop => exact .stop S hstop
  | stop_early S p hv => exact absurd hv (by decide)
  | step_standard S T p _ hmax _ ih =>
    obtain ⟨⟨hpS, hpaff⟩, hbest⟩ := hmax
    refine .step_early S T p rfl ⟨hpS, fun q hq => hbest q ⟨hq, ?_⟩⟩ hpaff ih
    rw [hc q]; rw [hc p] at hpaff; exact hpaff
  | step_early S T p hv => exact absurd hv (by decide)

lemma early_to_std (I : Instance n P) (hc : ∀ p, I.cost p = 1) (B_G : ℝ)
    (S T : Finset P) (h : GreedyRun I B_G .earlyStopping S T) :
    GreedyRun I B_G .standard S T := by
  induction h with
  | stop S hstop => exact .stop S hstop
  | stop_early S p _ hmax hun =>
    refine .stop S fun q _ => ?_
    rw [hc q]; rw [hc p] at hun; exact hun
  | step_standard S T p hv => exact absurd hv (by decide)
  | step_early S T p _ hmax haff _ ih =>
    exact .step_standard S T p rfl
      ⟨⟨hmax.1, haff⟩, fun q hq => hmax.2 q hq.1⟩ ih

end MixedPB.MWGreedyLemma

open MixedPB MixedPB.MWGreedyLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (B_G : ℝ) (P₀ Pstar : Finset P) :
    IsGreedyOutcome I .standard B_G P₀ Pstar ↔
      IsGreedyOutcome I .earlyStopping B_G P₀ Pstar :=
  ⟨std_to_early I hI.1 B_G P₀ Pstar, early_to_std I hI.1 B_G P₀ Pstar⟩
