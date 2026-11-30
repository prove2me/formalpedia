-- Prove2me | solution 1 for CrystallineSemistableComparison.D.test_of_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:00:09.134169+00:00
-- url     : https://prove2.me/submissions/b5731a9e-8160-40e6-9b7a-fca286e7f006

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TensCompl
import Definitions.hex_4e.hex_72.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_CechTens
import Theorems.hex_2c.hex_84.Thm_CrystallineSemistableComparison_D_Leaf_compl_aic
import Theorems.hex_09.hex_32.Thm_CrystallineSemistableComparison_D_Leaf_compl_ex
import Theorems.hex_f3.hex_08.Thm_CrystallineSemistableComparison_D_Leaf_compl_pf
import Theorems.hex_40.hex_91.Thm_CrystallineSemistableComparison_D_Leaf_compl_reg
import Theorems.hex_cf.hex_5c.Thm_CrystallineSemistableComparison_D_Leaf_compl_univ
import Theorems.hex_39.hex_1d.Thm_CrystallineSemistableComparison_D_Leaf_compl_val
import Theorems.hex_9a.hex_9a.Thm_CrystallineSemistableComparison_D_Leaf_pf_facts
import Theorems.hex_52.hex_e7.Thm_CrystallineSemistableComparison_D_Leaf_tors_quot
import Theorems.hex_58.hex_57.Thm_GlobalTheory_CompanionTheory_ComplVal_compl_val
import Theorems.hex_3e.hex_a9.Thm_GlobalTheory_CompanionTheory_PerfectRing_pf_facts
import Theorems.hex_40.hex_c0.Thm_GlobalTheory_CompanionTheory_PerfectRing_tors_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.D
namespace CrystallineSemistableComparison.D
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [CommRing B] (r : ℕ → B), Pf p B → IsRt p r → AIC B → VAL (r 0) → ∃ (T : Type) (_ : CommRing T) (g : B →+* T), Pf p T ∧ AIC T ∧ VAL (g (r 0)) ∧ IsAdicComplete (Ideal.span {g (r 0)}) T ∧ g (r 0) ∈ nonZeroDivisors T ∧ (∀ (M : ℕ) (y : T), ∃ x, y - g x ∈ Ideal.span {g (r 0) ^ M}) ∧ (∀ (M : ℕ) (x : B), g x ∈ Ideal.span {g (r 0) ^ M} → ∀ k, r k * x ∈ Ideal.span {r 0 ^ M}) ∧ ∀ (T₁ : Type) [CommRing T₁] (x : B →+* T₁), IsAdicComplete (Ideal.span {x (r 0)}) T₁ → x (r 0) ∈ nonZeroDivisors T₁ → ∃! ψ : T →+* T₁, ψ.comp g = x := by
  intro p _ B _ r hB hr h1 h2
  obtain ⟨B₁, _, q, hq, hB₁, hreg, hker, ha, hv⟩ := Leaf.tors_quot p B (r 0) hB
  obtain ⟨T, _, g, hg⟩ := Leaf.compl_ex B₁ (q (r 0))
  refine ⟨T, inferInstance, g.comp q, Leaf.compl_pf p B₁ T _ g hg hB₁, Leaf.compl_aic B₁ T _ g hg hreg (ha h1) (hv h2),
    Leaf.compl_val B₁ T _ g hg (hv h2), hg.compl, Leaf.compl_reg B₁ T _ g hg hreg, fun M y => ?_, fun M x hx k => ?_,
    fun T₁ _ x hc hx => ?_⟩
  · obtain ⟨x, hx⟩ := hg.surj M y
    obtain ⟨x, rfl⟩ := hq x
    exact ⟨x, hx⟩
  · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hg.inj M (q x) hx)
    obtain ⟨b, rfl⟩ := hq b
    have e : r 0 ^ 1 * (x - b * r 0 ^ M) = 0 := by
      rw [pow_one, ← hker, map_sub, map_mul, map_pow, hb, sub_self]
    have e' := ((Leaf.pf_facts p B hB).2.2.2.2 r hr).2.2 1 _ e k
    exact Ideal.mem_span_singleton'.2 ⟨r k * b, by linear_combination -e'⟩
  · let x₁ : B₁ →+* T₁ := q.liftOfSurjective hq ⟨x, fun a ha => by
      have := congrArg x ((hker a).1 ha)
      rw [map_mul, map_zero] at this
      exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hx).1 this⟩
    have hx₁ : ∀ a, x₁ (q a) = x a := fun a => RingHom.liftOfSurjective_comp_apply _ _ _ a
    obtain ⟨ψ, hψ, hu⟩ := Leaf.compl_univ B₁ T _ g hg T₁ x₁ (by rw [hx₁]; exact hc)
    refine ⟨ψ, RingHom.ext fun a => (RingHom.congr_fun hψ (q a)).trans (hx₁ a), fun ψ' h' => hu ψ' (RingHom.ext fun a => ?_)⟩
    obtain ⟨a, rfl⟩ := hq a
    exact (RingHom.congr_fun h' a).trans (hx₁ a).symm
end CrystallineSemistableComparison.D
