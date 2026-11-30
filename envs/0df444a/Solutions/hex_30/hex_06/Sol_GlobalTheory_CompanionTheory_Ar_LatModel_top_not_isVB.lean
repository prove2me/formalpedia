-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.top_not_isVB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:04:29.565409+00:00
-- url     : https://prove2.me/submissions/1c3dc721-fba4-4bce-a813-3fe705bc9a22

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Theorems.hex_59.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_half_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution (r : ℕ) (V : Submodule ℚ ℚ) : ¬ Lat.IsVB (ξ := ξZ) (E := ℚ) (fun _ => ⊤) r V := by
  intro h
  obtain ⟨U, hU, b, -, hb⟩ := h pt2 trivial
  obtain ⟨hli, hsp⟩ := hb pt2 trivial hU
  have hr : r ≤ 1 := by simpa using hli.fintype_card_le_finrank
  have h1 : ∀ x : ℚ, x ∈ Submodule.span (regAt ξZ pt2) (Set.range b) := fun x => by
    rw [← hsp]; trivial
  interval_cases r
  · simpa using h1 1
  · have hb0 : b 0 ≠ 0 := hli.ne_zero 0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h1 (2⁻¹ * b 0))
    simp only [Finset.univ_unique, Finset.sum_singleton] at hc
    have : (c default : ℚ) = 2⁻¹ := mul_right_cancel₀ hb0 hc
    exact half_notMem (this ▸ (c default).2)
end GlobalTheory.CompanionTheory.Ar.LatModel
