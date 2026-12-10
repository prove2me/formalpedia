-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.LL_sub_letters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:34:39.917155+00:00
-- url     : https://prove2.me/submissions/bacbc7a7-5f7a-4745-932e-51f5dc09744c

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
variable {Fr} {L₁ N₁ : ℕ}

theorem frMono_aux (hV : Fr.Valid L₁ N₁) (j : ℤ) : ∀ i, i < r → Fr.fr j 0 ≤ Fr.fr j i := by
  intro i
  induction i with
  | zero => intro _; exact le_refl _
  | succ k ih =>
    intro hk
    exact le_trans (ih (by omega)) (le_of_lt (hV.2.2.1 j k hk))

theorem solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j y : ℤ) (hy : y ∈ Fr.LLset j) :
    y ∈ Fr.letters j ∧ ¬ Fr.IsW j y := by
  unfold Frames.LLset at hy
  rw [Finset.mem_filter, Finset.mem_Ioo] at hy
  obtain ⟨⟨h1, h2⟩, h3⟩ := hy
  have m1 := frMono_aux hV (j - 1) (r - 1) (by omega)
  have m2 := frMono_aux hV j (r - 1) (by omega)
  refine ⟨?_, ?_⟩
  · unfold Frames.letters
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · unfold Frames.IsW; exact not_le.mpr h1
