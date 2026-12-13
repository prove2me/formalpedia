-- Prove2me | Definitions.hex_7b.hex_1d.Def_VSubmissionRecordOneNinthAssembly
-- name    : VSubmissionRecordOneNinthAssembly
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:12:44.81055+00:00
-- url     : https://prove2.me/theorems/7b1d77e2-bc59-5abf-bce6-4404b600013d
-- title:
--   Van der Waerden module Submission.Record.OneNinthAssembly
-- statement:
--   Module `Submission.Record.OneNinthAssembly` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_7f.hex_21.Def_VSubmissionRecordOneNinthPrimeScale
import Definitions.hex_7a.hex_29.Def_VSubmissionRecordTransfer
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

variable [cfg : FixedCoeff]

open Filter

/-- Interface for the finite-probability construction. The coloring must
exclude *every* nonzero step in the selected cyclic group, not just the
source-dilation affine progressions. -/
theorem cyclicLowerBound_fortySevenOverFourHundred_of_finite_blocks
    (hblocks : ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ C : ZMod (s.q ^ s.D) → Bool, ∀ a d, d ≠ 0 →
        ¬ ∀ j : Fin k, C (a + (j.val : ZMod (s.q ^ s.D)) * d) = C a) :
    CyclicLowerBound (fcC : ℝ) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hblocks
  refine ⟨max K 3, ?_⟩
  intro k hk
  have hk3 : 3 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨s⟩ := exists_oneNinthPrimeScale hk3
  obtain ⟨C, hC⟩ := hK k ((le_max_left _ _).trans hk) s
  have hD : 0 < s.D := by
    rw [s.hD]
    apply Nat.ceil_pos.mpr
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k by omega)) _
  refine ⟨s.q ^ s.D, s.two_le.trans (Nat.le_self_pow hD.ne' s.q), ?_, C, ?_⟩
  · exact s.groupSize_lower
  · intro a d hd hmono
    exact hC a d hd (fun j => hmono j.val j.isLt)

/-- The checked transfer from finite avoiding blocks to the improved uniform
statement uses a single eventual threshold before quantifying over `r`. -/
theorem uniformTarget_fortySevenOverFourHundred_of_finite_blocks
    (hblocks : ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ C : ZMod (s.q ^ s.D) → Bool, ∀ a d, d ≠ 0 →
        ¬ ∀ j : Fin k, C (a + (j.val : ZMod (s.q ^ s.D)) * d) = C a) :
    UniformTarget (fcC : ℝ) :=
  uniformTarget_of_cyclic (cyclicLowerBound_fortySevenOverFourHundred_of_finite_blocks hblocks)

end OAI.QuantitativeVanDerWaerden


