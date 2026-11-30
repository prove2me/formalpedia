-- Prove2me | solution 1 for Hadamard.General.exists_quotient_entire
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:59.672577+00:00
-- url     : https://prove2.me/submissions/8462bd23-008a-4e8f-a2dd-4d072c84ee9f

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_82.hex_28.Thm_Hadamard_General_canonicalProductZeroSetMultiplicityRank_differentiable
import Theorems.hex_f9.hex_19.Thm_Hadamard_General_canonicalProductZeroSetMultiplicityRank_eq_zero_iff
import Theorems.hex_95.hex_b8.Thm_Hadamard_General_analyticOrderNatAt_canonicalProductZeroSetMultiplicityRank
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_30.hex_57.Thm_Hadamard_OrderOne_exists_analyticAt_update_div_of_analyticOrderNatAt_eq
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ) :
    ∃ Q : ℂ → ℂ,
      Differentiable ℂ Q ∧ (∀ z : ℂ, Q z ≠ 0) ∧
      (∀ z : ℂ, f z = canonicalProductZeroSetMultiplicityRank Z p z * Q z) := by
  classical
  set P := canonicalProductZeroSetMultiplicityRank Z p with hP_def
  -- Step 0: Infrastructure about P
  have hP_diff : Differentiable ℂ P :=
    canonicalProductZeroSetMultiplicityRank_differentiable Z hsum h_z_ne_zero
  have hP_zero_iff : ∀ s, P s = 0 ↔ ∃ ρ, s = Z.z ρ :=
    canonicalProductZeroSetMultiplicityRank_eq_zero_iff Z hsum h_inj h_z_ne_zero
  have hP_mult : ∀ ρ, analyticOrderNatAt P (Z.z ρ) = Z.mult ρ :=
    analyticOrderNatAt_canonicalProductZeroSetMultiplicityRank Z hsum h_inj h_z_ne_zero
  -- Analytic orders at zeros are finite (Z.mult ≥ 1 but toNat(⊤) = 0)
  have hP_ord_ne_top : ∀ ρ, analyticOrderAt P (Z.z ρ) ≠ ⊤ := by
    intro ρ htop
    have : analyticOrderNatAt P (Z.z ρ) = 0 := by simp only [analyticOrderNatAt, htop]; rfl
    rw [hP_mult ρ] at this; exact (Nat.pos_iff_ne_zero.mp (Z.mult_pos ρ)) this
  have hf_ord_ne_top : ∀ ρ, analyticOrderAt f (Z.z ρ) ≠ ⊤ := by
    intro ρ htop
    have : analyticOrderNatAt f (Z.z ρ) = 0 := by simp only [analyticOrderNatAt, htop]; rfl
    rw [h_mult ρ] at this; exact (Nat.pos_iff_ne_zero.mp (Z.mult_pos ρ)) this
  -- Step 1: At every z₀, the quotient f/P extends analytically
  have hrem : ∀ z₀ : ℂ, ∃ q : ℂ,
      AnalyticAt ℂ (fun z => if z = z₀ then q else f z / P z) z₀ := by
    intro z₀
    by_cases hPz₀ : P z₀ = 0
    · -- At a zero: use removable singularity (orders match)
      obtain ⟨ρ, rfl⟩ := (hP_zero_iff z₀).mp hPz₀
      exact Hadamard.OrderOne.exists_analyticAt_update_div_of_analyticOrderNatAt_eq
        (hf_entire.analyticAt _) (hP_diff.analyticAt _)
        (hf_ord_ne_top ρ) (hP_ord_ne_top ρ) ((h_mult ρ).trans (hP_mult ρ).symm)
    · -- Away from zeros: f/P is already analytic
      exact ⟨f z₀ / P z₀,
        ((hf_entire.analyticAt z₀).div (hP_diff.analyticAt z₀) hPz₀).congr <|
          by
            filter_upwards with z
            simp only [Pi.div_apply]
            split_ifs with h <;> [rw [h]; rfl]⟩
  -- Step 2: Choose Q from the universal extension
  choose Q hQ_an using hrem
  -- Step 3: Q(z) = f(z)/P(z) whenever P(z) ≠ 0 (by uniqueness of limits)
  have hQ_eq_div : ∀ z, P z ≠ 0 → Q z = f z / P z := by
    intro z hPz
    -- g(w) := if w = z then Q z else f w / P w
    set g : ℂ → ℂ := fun w => if w = z then Q z else f w / P w with hg_def
    -- g is continuous at z (analytic)
    have hg_cont : ContinuousAt g z := (hQ_an z).continuousAt
    -- g = f/P on 𝓝[≠] z
    have hg_fP : g =ᶠ[𝓝[≠] z] fun w => f w / P w :=
      eventually_nhdsWithin_of_forall fun w hw => if_neg hw
    -- f/P is continuous at z
    have hfP_cont : ContinuousAt (fun w => f w / P w) z :=
      hf_entire.continuous.continuousAt.div hP_diff.continuous.continuousAt hPz
    -- g → g(z) along 𝓝[≠] z (from continuity)
    have h1 : Filter.Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
      hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    -- g → f(z)/P(z) along 𝓝[≠] z (g = f/P there, and f/P is continuous)
    have h2 : Filter.Tendsto g (𝓝[≠] z) (𝓝 (f z / P z)) :=
      (tendsto_congr' hg_fP).mpr (hfP_cont.tendsto.mono_left nhdsWithin_le_nhds)
    -- By uniqueness of limits: g(z) = f(z)/P(z), i.e., Q z = f z / P z
    have hgz : g z = Q z := if_pos rfl
    exact hgz ▸ tendsto_nhds_unique h1 h2
  -- Step 4: Zeros of P are isolated
  have hP_isolated : ∀ ρ : Z.Zero, ∀ᶠ z in 𝓝[≠] (Z.z ρ), P z ≠ 0 := by
    intro ρ
    rcases (hP_diff.analyticAt (Z.z ρ)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (analyticOrderAt_eq_top.mpr h) (hP_ord_ne_top ρ)
    · exact h
  -- Step 5: Q is differentiable everywhere
  have hQ_diff : Differentiable ℂ Q := by
    intro z₀
    by_cases hPz₀ : P z₀ = 0
    · -- At a zero: Q agrees with the analytic extension in a neighborhood
      obtain ⟨ρ, rfl⟩ := (hP_zero_iff z₀).mp hPz₀
      have h_imp := eventually_nhdsWithin_iff.mp (hP_isolated ρ)
      have hQ_near : Q =ᶠ[𝓝 (Z.z ρ)]
          fun z => if z = Z.z ρ then Q (Z.z ρ) else f z / P z := by
        filter_upwards [h_imp] with z hz
        by_cases heq : z = Z.z ρ
        · subst heq; simp
        · rw [if_neg heq, hQ_eq_div z (hz heq)]
      exact (hQ_an (Z.z ρ)).differentiableAt.congr_of_eventuallyEq hQ_near
    · -- Away from zeros: Q = f/P in a neighborhood
      have hPne := hP_diff.continuous.continuousAt.eventually_ne hPz₀
      have hQ_near : Q =ᶠ[𝓝 z₀] fun z => f z / P z := by
        filter_upwards [hPne] with z hz; exact hQ_eq_div z hz
      exact (hf_entire.differentiableAt.div hP_diff.differentiableAt hPz₀).congr_of_eventuallyEq
        hQ_near
  -- Step 6: f = P * Q
  have hfact : ∀ z, f z = P z * Q z := by
    intro z
    by_cases hPz : P z = 0
    · rw [hPz, zero_mul]; exact (h_zeros_only z).mpr ((hP_zero_iff z).mp hPz)
    · rw [hQ_eq_div z hPz, mul_comm, div_mul_cancel₀ (f z) hPz]
  -- Step 7: Q is nowhere zero
  have hQ_ne : ∀ z, Q z ≠ 0 := by
    intro z
    by_cases hPz : P z = 0
    · -- At a zero: multiplicity argument
      obtain ⟨ρ, rfl⟩ := (hP_zero_iff z).mp hPz
      intro hQz
      -- Q not identically zero near Z.z ρ (else f ≡ 0 near Z.z ρ, contradicting finite order)
      have hQ_ne_top : analyticOrderAt Q (Z.z ρ) ≠ ⊤ := by
        rw [Ne, analyticOrderAt_eq_top]; intro hev; apply hf_ord_ne_top ρ
        rw [analyticOrderAt_eq_top]
        filter_upwards [hev] with w hw; rw [hfact w, hw, mul_zero]
      -- Product order = sum of orders
      have hmul := analyticOrderNatAt_mul (hP_diff.analyticAt (Z.z ρ))
        (hQ_diff.analyticAt (Z.z ρ)) (hP_ord_ne_top ρ) hQ_ne_top
      rw [← show f = P * Q from funext hfact, h_mult ρ, hP_mult ρ] at hmul
      -- hmul : Z.mult ρ = Z.mult ρ + analyticOrderNatAt Q (Z.z ρ)
      have hQ0 : analyticOrderNatAt Q (Z.z ρ) = 0 := by omega
      -- Convert: analyticOrderNatAt = 0 + order ≠ ⊤ → analyticOrderAt = 0 → Q(Z.z ρ) ≠ 0
      have hord_zero : analyticOrderAt Q (Z.z ρ) = 0 := by
        have h := ENat.natCast_toNat hQ_ne_top
        simp only [analyticOrderNatAt] at hQ0; rw [hQ0, Nat.cast_zero] at h; exact h.symm
      exact absurd hQz ((hQ_diff.analyticAt _).analyticOrderAt_eq_zero.mp hord_zero)
    · -- Away from zeros: Q = f/P, both nonzero
      rw [hQ_eq_div z hPz]
      exact div_ne_zero (by intro h; exact hPz ((hP_zero_iff z).mpr ((h_zeros_only z).mp h))) hPz
  exact ⟨Q, hQ_diff, hQ_ne, hfact⟩
end Hadamard.General
