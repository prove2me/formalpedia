-- Prove2me | Definitions.hex_06.hex_c8.Def_VSubmissionOAICombinatoricsProgressionColoringOuterBalanced
-- name    : VSubmissionOAICombinatoricsProgressionColoringOuterBalanced
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:03:35.862185+00:00
-- url     : https://prove2.me/theorems/06c84c63-b2f1-5755-ad45-6a985935de3a
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.OuterBalanced
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.OuterBalanced` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_fe.hex_4f.Def_VSubmissionOAICombinatoricsProgressionColoringAnchoredPatternDefinitions
import Definitions.hex_cd.hex_12.Def_VSubmissionOAICombinatoricsProgressionColoringOuterWordTests

namespace OAI

/-! The exact two balancing properties consumed by the geometric dichotomy.
The existence proof, including actual pattern counts, is in
`EligibleOuterColoring`. -/

namespace QuantitativeVanDerWaerden

/-- The two balancing properties of the selected outer label coloring. -/
structure OuterBalanced {D k : ℕ} (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh)
    (eta : ℝ) (lambda M : ℕ)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label)) (periods : Finset ℕ)
    (color : FullLabel D (Fin n) A.Label → Bool) : Prop where
  global_words : ∀ word ∈ words,
    k ≤ 10 * (OuterWordTests.lightPositions M word).card → ∀ b,
      (OuterWordTests.lightPositions M word).card ≤
        4 * ((OuterWordTests.lightPositions M word).filter
          fun j => color (word j) = b).card
  eligible_patterns : ∀ h ∈ periods, ∀ t : Fin D → Fin h,
    ∀ R : AnchoredPatterns.Realization D,
      AnchoredPatterns.EligibleRealization n hn A eta lambda t R → ∀ b,
        (AnchoredPatterns.regularPositions eta R lambda t).card ≤
          4 * ((AnchoredPatterns.regularPositions eta R lambda t).filter
            fun z => color (AnchoredPatterns.fullLabel n hn A R lambda t z) = b).card

end QuantitativeVanDerWaerden

end OAI


