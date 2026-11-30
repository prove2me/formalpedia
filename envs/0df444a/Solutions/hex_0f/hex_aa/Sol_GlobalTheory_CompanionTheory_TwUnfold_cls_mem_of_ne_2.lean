-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TwUnfold.cls_mem_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:29:28.918988+00:00
-- url     : https://prove2.me/submissions/1d1bfc45-69f9-442c-8a24-f6196d7e64a3

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Theorems.hex_fa.hex_d1.Thm_GlobalTheory_CompanionTheory_TwUnfold_twConj_map_mul
import Theorems.hex_45.hex_90.Thm_GlobalTheory_CompanionTheory_TwUnfold_cls_twConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R C : Type*} [Group G] [Group R]
  {ι : R →* G} {θ : Monoid.End G} {θR : Monoid.End R} {cls : R → C} {rep : C → R}
namespace GlobalTheory.CompanionTheory.TwUnfold
theorem _root_.solution {K : Set G} (hθ : ∀ r, ι (θR r) = θ (ι r))
    (hcls : ∀ c d, cls d = c ↔ TwConjugate θR (rep c) d) {χ φ : G → ℂ}
    (hχK : ∀ x, χ x ≠ 0 → ∃ r, ∃ k ∈ K, x = ι r * k) {x : G} {d : R} (h : χ x * φ (twConj θ x (ι d)) ≠ 0) :
    cls d ∈ cls '' {d | ∃ x ∈ K, φ (twConj θ x (ι d)) ≠ 0} := by
  obtain ⟨r, k, hk, rfl⟩ := hχK x (left_ne_zero_of_mul h)
  have h2 := right_ne_zero_of_mul h
  rw [twConj_map_mul ι θ θR hθ] at h2
  exact ⟨_, ⟨k, hk, h2⟩, cls_twConj hcls r d⟩
end GlobalTheory.CompanionTheory.TwUnfold
