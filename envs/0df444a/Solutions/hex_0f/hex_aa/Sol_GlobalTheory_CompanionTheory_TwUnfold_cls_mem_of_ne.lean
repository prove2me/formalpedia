-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwUnfold.cls_mem_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:59:27.959674+00:00
-- url     : https://prove2.me/submissions/1b575d71-e51f-4d30-914d-88b48728bdd1

import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
end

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
theorem _root_.solution {K : Set G} (hθ : ∀ r, ι (θR r) = θ (ι r))
    (hcls : ∀ c d, cls d = c ↔ TwConjugate θR (rep c) d) {χ φ : G → ℂ}
    (hχK : ∀ x, χ x ≠ 0 → ∃ r, ∃ k ∈ K, x = ι r * k) {x : G} {d : R} (h : χ x * φ (twConj θ x (ι d)) ≠ 0) :
    cls d ∈ cls '' {d | ∃ x ∈ K, φ (twConj θ x (ι d)) ≠ 0}  := by
  obtain ⟨hx, hφ⟩ := mul_ne_zero_iff.mp h
  obtain ⟨r, k, hk, rfl⟩ := hχK x hx
  have e : twConj θ (ι r * k) (ι d) = twConj θ k (ι (twConj θR r d)) := by
    unfold PositivityTheory.Rg.Tf.Loc.twConj
    rw [map_mul θ, map_mul ι, map_mul ι, map_inv, hθ, _root_.mul_inv_rev]
    simp only [mul_assoc]
  rw [e] at hφ
  refine ⟨twConj θR r d, ⟨k, hk, hφ⟩, ?_⟩
  obtain ⟨g, hg⟩ := (hcls (cls d) d).mp rfl
  generalize cls d = c at hg ⊢
  refine (hcls c _).mpr ⟨g * r, ?_⟩
  rw [hg]
  unfold PositivityTheory.Rg.Tf.Loc.twConj
  rw [map_mul, _root_.mul_inv_rev]
  simp only [mul_assoc]

