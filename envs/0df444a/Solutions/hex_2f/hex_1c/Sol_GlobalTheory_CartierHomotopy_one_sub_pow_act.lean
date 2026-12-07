-- Prove2me | solution 1 for GlobalTheory.CartierHomotopy.one_sub_pow_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:02:32.254034+00:00
-- url     : https://prove2.me/submissions/02b3cf3e-a6f7-43a9-98c2-22f70dc982c5

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_49.hex_ab.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EulerContractionCartanFormula
import Definitions.hex_ed.hex_c4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionPthPower
import Definitions.hex_b1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTopStatement
import Definitions.hex_97.hex_4f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionProperties
import Theorems.hex_96.hex_84.Thm_GlobalTheory_CartierHomotopy_pow_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.CartierHomotopy
variable {K : Type} [Field K]
namespace GlobalTheory.CartierHomotopy
theorem _root_.solution (A : AddMonoid.End (abelian₂ K)) (B : AddMonoid.End K) (w : abelian₂ K)
    (h : ∀ c, A (c • w) = B c • w) (k : ℕ) (c : K) :
    (1 - A ^ k) (c • w) = (1 - B ^ k) c • w := by
  change c • w - (A ^ k) (c • w) = (c - (B ^ k) c) • w
  rw [pow_act A B w h, sub_smul]
end GlobalTheory.CartierHomotopy
