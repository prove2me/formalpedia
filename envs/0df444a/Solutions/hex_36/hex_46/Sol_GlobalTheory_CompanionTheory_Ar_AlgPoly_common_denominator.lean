-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AlgPoly.common_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:39.351627+00:00
-- url     : https://prove2.me/submissions/f8ccb745-674f-4431-ace5-ac9c6c96e5e4

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
import Theorems.hex_69.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_one
import Theorems.hex_e9.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.AlgPoly
theorem _root_.solution {y : (Σ k, ι k) → Ω} (hy : Birational y) (s : Finset Ω) :
    ∃ (b : K → ℕ) (H : MRing ι), IsMultiHomog H b ∧ aeval y H ≠ 0 ∧
      ∀ x ∈ s, ∃ g : MRing ι, IsMultiHomog g b ∧ aeval y g = x * aeval y H := by
  classical
  refine Finset.induction_on s ⟨0, 1, form_one, by simp, fun x hx => by simp at hx⟩ ?_
  intro x s _ ih
  obtain ⟨b, H, hH, hH0, hg⟩ := ih
  obtain ⟨d, g, h, hgd, hhd, hh0, hgh⟩ := hy x
  refine ⟨b + d, H * h, form_mul hH hhd, by rw [map_mul]; exact mul_ne_zero hH0 hh0, fun z hz => ?_⟩
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact ⟨H * g, form_mul hH hgd, by rw [map_mul, map_mul, hgh]; ring⟩
  · obtain ⟨g', hg', hg'e⟩ := hg z hz
    exact ⟨g' * h, form_mul hg' hhd, by rw [map_mul, map_mul, hg'e]; ring⟩
end GlobalTheory.CompanionTheory.Ar.AlgPoly
