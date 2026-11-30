-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.Lines.twLine_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:52:42.269985+00:00
-- url     : https://prove2.me/submissions/521d9895-66ce-4d73-8a21-1a3465d94a6f

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_d2.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwLineSmoothConjInvariantGlue
import Theorems.hex_80.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_conjLine_smooth
import Theorems.hex_88.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_twLine_smooth
import Theorems.hex_30.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_twLine_conj
import Theorems.hex_2e.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_twLine_vPlus
import Theorems.hex_be.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_twLine_vMinus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.Lines
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw.Lines
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (p : ℕ) (A : HermLine ι), p ≠ 0 → (IsSmoothHerm A → IsSmoothHerm (twLine p A)) ∧ (IsSmoothHerm A → IsSmoothHerm (conjLine A)) ∧ IsConjInvariantH (twLine p A) ∧ (∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (twLine p A).h (glue z (vPlus p)) = A.h z) ∧ (∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (twLine p A).h (glue z (vMinus p)) = (conjLine A).h z) :=
  fun _ _ _ _ p A hp => ⟨twLine_smooth p A, conjLine_smooth A, twLine_conj p A,
    twLine_vPlus p hp A, twLine_vMinus p hp A⟩
end GlobalTheory.CompanionTheory.Ar.Tw.Lines
