-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.exists_matching_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:49.621914+00:00
-- url     : https://prove2.me/submissions/fbb53c74-a03f-4f42-a9a1-3d4eab42f1b3

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_4a.hex_64.Thm_GlobalTheory_CompanionTheory_UnitFL_exists_doubleCoset_reps
import Theorems.hex_21.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_twConj_mul__b9a42e763206

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution {G₁ G₂ : Type*} [Group G₁] [Group G₂] (ι : G₁ →* G₂)
    (θ : Monoid.End G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (γ : G₁) (c w δ : G₂)
    (hι : ∀ g, ι g ∈ K₂ ↔ g ∈ K₁) (hθι : ∀ g, θ (ι g) = ι g)
    (hc : twConj θ w δ = c)
    (hL4 : ∀ g, twConj θ g c ∈ K₂ ↔ (g⁻¹ * θ g ∈ K₂ ∧ g⁻¹ * ι γ * g ∈ K₂))
    (hcent : twCent θ c = (Subgroup.centralizer {γ}).map ι)
    (hH3 : ∀ x, x ∈ twCent θ c ↔ w * x * w⁻¹ ∈ twCent θ δ)
    (hL3 : ∀ g, g⁻¹ * θ g ∈ K₂ → ∃ y, (ι y)⁻¹ * g ∈ K₂)
    (R₁ : Set G₁)
    (hR₁c : ∀ g, ∃ r ∈ R₁, ∃ t ∈ Subgroup.centralizer {γ}, ∃ κ ∈ K₁, g = t * r * κ)
    (hR₁i : ∀ r ∈ R₁, ∀ r' ∈ R₁,
      (∃ t ∈ Subgroup.centralizer {γ}, ∃ κ ∈ K₁, r' = t * r * κ) → r = r') :
    ∃ R₂ : Set G₂,
      (∀ g, ∃ r ∈ R₂, ∃ a ∈ twCent θ δ, ∃ κ ∈ K₂, g = a * r * κ) ∧
      (∀ r ∈ R₂, ∀ r' ∈ R₂, (∃ a ∈ twCent θ δ, ∃ κ ∈ K₂, r' = a * r * κ) → r = r') ∧
      (∀ r ∈ R₁, r⁻¹ * γ * r ∈ K₁ → w * ι r ∈ R₂ ∧ twConj θ (w * ι r) δ ∈ K₂) ∧
      (∀ a ∈ R₂, twConj θ a δ ∈ K₂ → ∃ r ∈ R₁, r⁻¹ * γ * r ∈ K₁ ∧ a = w * ι r) := by
  have hA : ∀ a ∈ (fun r => w * ι r) '' {r | r ∈ R₁ ∧ r⁻¹ * γ * r ∈ K₁},
      ∀ a' ∈ (fun r => w * ι r) '' {r | r ∈ R₁ ∧ r⁻¹ * γ * r ∈ K₁},
      (∃ h ∈ twCent θ δ, ∃ κ ∈ K₂, a' = h * a * κ) → a = a' := by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ ⟨a, ha, κ, hκ, e⟩
    have hx : w⁻¹ * a * w ∈ twCent θ c := (hH3 _).2 (by convert ha using 1; group)
    rw [hcent] at hx
    obtain ⟨t, ht, htw⟩ := hx
    have e1 : ι r' = ι t * ι r * κ := by
      apply mul_left_cancel (a := w)
      have e' : w * ι r' = a * (w * ι r) * κ := e
      rw [e', htw]
      group
    have h1 : (t * r)⁻¹ * r' ∈ K₁ := (hι _).1 (by
      rw [map_mul, map_inv, map_mul, e1]
      convert hκ using 1
      group)
    have h2 := hR₁i r hr.1 r' hr'.1 ⟨t, ht, _, h1, by group⟩
    simp only [h2]
  obtain ⟨R₂, hAR, hc2, hi2⟩ := exists_doubleCoset_reps (twCent θ δ) K₂ _ hA
  refine ⟨R₂, hc2, hi2, ?_, ?_⟩
  · intro r hr hrγ
    refine ⟨hAR ⟨r, ⟨hr, hrγ⟩, rfl⟩, ?_⟩
    rw [twConj_mul', hc, hL4]
    constructor
    · rw [hθι]; simp [K₂.one_mem]
    · have := (hι _).2 hrγ
      simpa [map_mul] using this
  · intro a ha hsupp
    have h1 : twConj θ (w⁻¹ * a) c ∈ K₂ := by
      rw [← hc, ← twConj_mul']
      simpa using hsupp
    obtain ⟨h2, h3⟩ := (hL4 _).1 h1
    obtain ⟨y, hy⟩ := hL3 _ h2
    have hy1 : y⁻¹ * γ * y ∈ K₁ := (hι _).1 (by
      have e : ι (y⁻¹ * γ * y) = ((ι y)⁻¹ * (w⁻¹ * a)) * ((w⁻¹ * a)⁻¹ * ι γ * (w⁻¹ * a)) *
          ((ι y)⁻¹ * (w⁻¹ * a))⁻¹ := by
        simp only [map_mul, map_inv]
        group
      rw [e]
      exact K₂.mul_mem (K₂.mul_mem hy h3) (K₂.inv_mem hy))
    obtain ⟨r, hr, t, ht, κ', hκ', ey⟩ := hR₁c y
    have htγ : t⁻¹ * γ * t = γ := by
      have := Subgroup.mem_centralizer_singleton_iff.1 ht
      rw [mul_assoc, ← this]
      group
    have hr1 : r⁻¹ * γ * r ∈ K₁ := by
      have e : r⁻¹ * γ * r = κ' * (y⁻¹ * γ * y) * κ'⁻¹ := by
        calc r⁻¹ * γ * r = r⁻¹ * (t⁻¹ * γ * t) * r := by rw [htγ]
          _ = κ' * ((t * r * κ')⁻¹ * γ * (t * r * κ')) * κ'⁻¹ := by group
          _ = _ := by rw [← ey]
      rw [e]
      exact K₁.mul_mem (K₁.mul_mem hκ' hy1) (K₁.inv_mem hκ')
    have hm : w * ι t * w⁻¹ ∈ twCent θ δ := (hH3 _).1 (by rw [hcent]; exact ⟨t, ht, rfl⟩)
    have hκ2 : ι κ' * ((ι y)⁻¹ * (w⁻¹ * a)) ∈ K₂ := K₂.mul_mem ((hι _).2 hκ') hy
    have hrm : w * ι r ∈ R₂ := hAR ⟨r, ⟨hr, hr1⟩, rfl⟩
    refine ⟨r, hr, hr1, (hi2 _ hrm _ ha ⟨_, hm, _, hκ2, ?_⟩).symm⟩
    have e : ι y = ι t * ι r * ι κ' := by rw [ey]; simp only [map_mul]
    rw [e]
    group
end GlobalTheory.CompanionTheory.UnitFL
