-- Prove2me | solution 1 for GlobalTheory.TwoLattices.dsum_prop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:21:46.113025+00:00
-- url     : https://prove2.me/submissions/e31fee2a-47b0-4d5d-8ebd-0f2167600b8e

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Theorems.hex_e5.hex_b6.Thm_GlobalTheory_TwoLattices_Cover_of_relIndex
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_TwoLattices_Cover_reps
import Theorems.hex_1b.hex_22.Thm_GlobalTheory_TwoLattices_cj_one
import Theorems.hex_dd.hex_70.Thm_GlobalTheory_TwoLattices_dsum_conj
import Theorems.hex_7b.hex_0e.Thm_GlobalTheory_TwoLattices_dsum_mul
import Theorems.hex_df.hex_56.Thm_GlobalTheory_TwoLattices_dsum_sum
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_TwoLattices_ind_left
import Theorems.hex_99.hex_3d.Thm_GlobalTheory_TwoLattices_ind_right
import Theorems.hex_c0.hex_9c.Thm_GlobalTheory_TwoLattices_mass_pos
import Theorems.hex_26.hex_0d.Thm_GlobalTheory_TwoLattices_mass_refine
import Theorems.hex_5c.hex_04.Thm_GlobalTheory_TwoLattices_relIndex_cj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
namespace GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
end GlobalTheory.TwoLattices
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
theorem solution {Δ Γ Γ' K : Subgroup G} (hK : ∀ x, (cj K x).relIndex K ≠ 0) (hΓ : Γ ≤ Δ) (hΓ' : Γ' ≤ Δ)
    (hc : Cover Γ K) (hc' : Cover Γ' K) (hf : ∀ t, Finite (stabQ Γ K t)) (hf' : ∀ t, Finite (stabQ Γ' K t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ Φ : G → ℂ, (∀ δ ∈ Δ, ∀ g, Φ (δ * g) = Φ g) → (∀ κ ∈ K, ∀ g, Φ (g * κ) = Φ g) →
      dsum Γ K Φ = c * dsum Γ' K Φ := by
  obtain ⟨m, hm, em⟩ := mass_pos hΓ hc hf
  obtain ⟨m', hm', em'⟩ := mass_pos hΓ' hc' hf'
  have key : ∀ x, ∃ q : ℂ, ∀ Γ : Subgroup G, Γ ≤ Δ → Cover Γ K → dsum Γ K (ind Δ K x) = q * dsum Γ K (ind Δ K 1) := by
    intro x
    have h1 : (cj K x ⊓ K).relIndex K ≠ 0 := by rw [Subgroup.inf_relIndex_right]; exact hK x
    have h2 : (cj K x ⊓ K).relIndex (cj K x) ≠ 0 := by rw [Subgroup.inf_relIndex_left]; exact relIndex_cj hK x
    obtain ⟨n, -, en⟩ := mass_refine Δ inf_le_right h1
    obtain ⟨n', hn', en'⟩ := mass_refine Δ inf_le_left h2
    refine ⟨n / n', fun Γ hΓ hc => ?_⟩
    have hn'' : (n' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn'
    rw [div_mul_eq_mul_div, ← en Γ hΓ (hc.of_relIndex h1), en' Γ hΓ (hc.of_relIndex h1), mul_div_cancel_left₀ _ hn'',
      ← dsum_conj hc (fun γ => ind_left (hΓ γ.2)) (fun κ hκ => ind_right hκ) 1 x, cj_one]
    congr 1
    funext g
    unfold ind
    refine if_congr ⟨fun ⟨a, ha, k, hk, e⟩ => ⟨a, ha, x * k * x⁻¹, mem_cj.2 (by simpa [mul_assoc] using hk), ?_⟩,
      fun ⟨a, ha, k, hk, e⟩ => ⟨a, ha, _, mem_cj.1 hk, by rw [e]; group⟩⟩ rfl rfl
    have : g = (1⁻¹ * g * x) * x⁻¹ := by group
    rw [this, e]; group
  choose q hq using key
  have hcΔ : Cover Δ K := by
    obtain ⟨S, hS⟩ := hc
    exact ⟨S, fun g => by obtain ⟨s, hs, γ, e⟩ := hS g; exact ⟨s, hs, ⟨γ, hΓ γ.2⟩, e⟩⟩
  obtain ⟨X, hX⟩ := hcΔ.reps
  refine ⟨m / m', div_pos hm hm', fun Φ hl hr => ?_⟩
  have hΦ : Φ = fun g => ∑ x ∈ X, Φ x * ind Δ K x g := by
    funext g
    obtain ⟨x, ⟨hx, δ, κ, hκ, e⟩, hu⟩ := hX g
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hne => ?_]
    · rw [ind, if_pos ⟨δ, δ.2, κ, hκ, e⟩, mul_one, e, hr κ hκ, hl _ δ.2]
    · rw [ind, if_neg fun ⟨a, ha, k, hk, e'⟩ => hne (hu y ⟨hy, ⟨a, ha⟩, k, hk, e'⟩), mul_zero]
  have hm'' : (m' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm'.ne'
  rw [hΦ, dsum_sum, dsum_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dsum_mul, dsum_mul, hq x Γ hΓ hc, hq x Γ' hΓ' hc', em, em']
  push_cast
  field_simp
