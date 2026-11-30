-- Prove2me | solution 1 for Formalism.ExponentWindows.levels_mod_const_iff_of_down_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:47:42.485836+00:00
-- url     : https://prove2.me/submissions/2e31f128-bf80-48c4-ac3c-303d841e8b2a

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_a9.hex_df.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_symm
import Theorems.hex_eb.hex_7d.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_pow_pow
import Theorems.hex_16.hex_61.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_prod_right
import Theorems.hex_a2.hex_30.Thm_Formalism_ExponentWindows_TwoDown_satSpan_mul
import Theorems.hex_a9.hex_e1.Thm_Formalism_ExponentWindows_TwoDown_satSpan_prod
import Theorems.hex_dd.hex_a8.Thm_Formalism_ExponentWindows_TwoDown_mem_span_mul_of_coprime
import Theorems.hex_83.hex_41.Thm_Formalism_ExponentWindows_TwoDown_lam_split
import Theorems.hex_d9.hex_5a.Thm_Formalism_ExponentWindows_TwoDown_mem_span_of_levelCond
import Theorems.hex_f5.hex_68.Thm_Formalism_ExponentWindows_TwoDown_down_reduce
import Theorems.hex_43.hex_c8.Thm_Formalism_ExponentWindows_TwoDown_const_reduce
import Theorems.hex_6e.hex_2c.Thm_Formalism_ExponentWindows_TwoDown_two_const_reduce
import Theorems.hex_d3.hex_53.Thm_Formalism_ExponentWindows_map_ne_zero_of_unitDist
import Theorems.hex_95.hex_4c.Thm_Formalism_ExponentWindows_mem_span_pow_of_uniformizer_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open TwoDown PowerSeries
namespace Formalism.ExponentWindows
theorem _root_.solution : MDD := by
  intro O _ _ _ ϖ hϖ ℓ ell r p H b kind V hℓ hPS hsat _hub s₀ s₁ h01 h1 hk1 hk0 hthin ρ fρ
    _hρ hρmin hf1 hf0 y
  have : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  have hs0 : s₀ < ell := by omega
  have hUD : ∀ s < ell, UnitDist ϖ (ℓ ^ s) (p s) := hPS.1
  have hp0 : ∀ s < ell, p s ≠ 0 := fun s hs h0 =>
    map_ne_zero_of_unitDist ϖ _ (p s) (hUD s hs) (by rw [h0, map_zero])
  have hdeg : ∀ s, 1 ≤ ℓ ^ s := fun s => Nat.one_le_pow _ _ (by omega)
  have hcopΛ : ∀ s < ell, ∀ k, CoprimeRat ϖ (lamAway p H ell s) (p s ^ k) := by
    intro s hs k
    apply coprimeRat_symm
    apply coprimeRat_prod_right
    intro t ht
    obtain ⟨hts, htl⟩ := Finset.mem_erase.mp ht
    exact coprimeRat_pow_pow ϖ (hPS.2 s hs t (Finset.mem_range.mp htl) (Ne.symm hts)) k (H t)
  constructor
  · intro hII

    have hstep1 : ∀ s < ell, ∀ i, y i ∈ Ideal.span {p s ^ H s} := by
      intro s hs i
      obtain ⟨d, k, hL⟩ := hII s hs
      have hk : kind s ≠ Kind.up := by
        by_cases e1 : s = s₁
        · rw [e1, hk1]; decide
        by_cases e0 : s = s₀
        · rw [e0, hk0]; decide
        rw [hthin s hs e0 e1]; decide
      obtain ⟨N, hN⟩ := mem_span_of_levelCond ϖ (p s) (H s) (b s) (kind s) hk (V s) _ hL
      have h2 := hN i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cst] at h2
      have hΛ : abelian₂ p H ell * C (d i) ∈ Ideal.span {p s ^ H s} := by
        rw [lam_split p H ell s hs, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      have h3 := add_mem h2 (Ideal.mul_mem_left _ (C (ϖ ^ N)) hΛ)
      have h4 : C (ϖ ^ (N + k)) * y i ∈ Ideal.span {p s ^ H s} := by
        rw [pow_add, map_mul (C : O →+* PowerSeries O)]
        convert h3 using 1
        ring
      exact mem_span_pow_of_uniformizer_mul O ϖ hϖ _ (p s) (hUD s hs) (H s) (N + k) (y i) h4

    have hstep2 : ∀ i, y i ∈ Ideal.span {abelian₂ p H ell} := by
      intro i
      have key : ∀ T ⊆ Finset.range ell, y i ∈ Ideal.span {∏ t ∈ T, p t ^ H t} := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert s T hsT ih =>
          intro hT
          rw [Finset.prod_insert hsT]
          have hs : s < ell := Finset.mem_range.mp (hT (Finset.mem_insert_self _ _))
          have hT' : T ⊆ Finset.range ell := (Finset.subset_insert _ _).trans hT
          apply mem_span_mul_of_coprime ϖ
          · apply coprimeRat_prod_right
            intro t ht
            have hst : s ≠ t := fun e => hsT (e ▸ ht)
            exact coprimeRat_pow_pow ϖ (hPS.2 s hs t (Finset.mem_range.mp (hT' ht)) hst) _ _
          · apply satSpan_mul ϖ
            · exact mem_span_pow_of_uniformizer_mul O ϖ hϖ _ (p s) (hUD s hs) (H s)
            · apply satSpan_prod
              intro t ht
              exact mem_span_pow_of_uniformizer_mul O ϖ hϖ _ (p t) (hUD t (Finset.mem_range.mp (hT' ht))) (H t)
          · exact hstep1 s hs i
          · exact ih hT'
      exact key _ subset_rfl
    choose x hx using fun i => Ideal.mem_span_singleton'.mp (hstep2 i)
    have hy : y = abelian₂ p H ell • x := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← hx i, mul_comm]

    have hdown : ∀ s, s < ell → kind s = Kind.down →
        ∃ lam c z, c ∈ ext (V s) ∧ x - cst lam = c + p s ^ b s • z := by
      intro s hs hks
      obtain ⟨d, k, hL⟩ := hII s hs
      rw [hks, hy, lam_split p H ell s hs] at hL
      exact const_reduce ϖ hϖ (ℓ ^ s) (p s) (hUD s hs) (hdeg s) (b s) (V s) (hsat s hs) x d k
        (down_reduce ϖ (p s) (lamAway p H ell s) (H s) (b s) (V s) (hp0 s hs)
          (hcopΛ s hs (b s)) x d k hL)
    obtain ⟨l₁, c₁, z₁, hc₁, e₁⟩ := hdown s₁ h1 hk1
    obtain ⟨l₀, c₀, z₀, hc₀, e₀⟩ := hdown s₀ hs0 hk0
    obtain ⟨lam, lam', μ, hxμ, ⟨c₀', z₀', hc₀', hμ₀⟩, ⟨c₁', z₁', hc₁', hμ₁⟩⟩ :=
      two_const_reduce ϖ hϖ (p s₀) (p s₁) (b s₀) (b s₁) (V s₀) (V s₁) ρ fρ hρmin hf1 hf0 x
        l₀ l₁ c₀ z₀ c₁ z₁ hc₀ hc₁ e₀ e₁
    refine ⟨lam, lam', abelian₂ p H ell • μ, ?_, ?_⟩
    · intro s hs
      by_cases es1 : s = s₁
      · rw [es1, hk1]
        refine ⟨0, lamAway p H ell s₁ • c₁', lamAway p H ell s₁ • z₁',
          Submodule.smul_mem _ _ hc₁', ?_⟩
        rw [hμ₁, lam_split p H ell s₁ h1]
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, pow_zero, map_one, one_mul]
        rw [pow_add]
        ring
      by_cases es0 : s = s₀
      · rw [es0, hk0]
        refine ⟨0, lamAway p H ell s₀ • c₀', lamAway p H ell s₀ • z₀',
          Submodule.smul_mem _ _ hc₀', ?_⟩
        rw [hμ₀, lam_split p H ell s₀ hs0]
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, pow_zero, map_one, one_mul]
        rw [pow_add]
        ring
      rw [hthin s hs es0 es1]
      refine ⟨0, lamAway p H ell s • μ, ?_⟩
      rw [lam_split p H ell s hs]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, pow_zero, map_one, one_mul]
      ring
    · rw [hy, hxμ]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
  · rintro ⟨lam, lam', ν, hν, rfl⟩ s hs
    by_cases es1 : s = s₁
    · rw [es1]
      refine ⟨lam, 0, ?_⟩
      have hc := hν s₁ h1
      rw [hk1] at hc ⊢
      obtain ⟨N, c, z, hc, hz⟩ := hc
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hf1
      refine ⟨N, c, z + C (ϖ ^ N) • ((lamAway p H ell s₁ * g) • cst lam'), hc, ?_⟩
      funext i
      have e := congrFun hz i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, cst, pow_zero, map_one,
        one_mul] at e ⊢
      rw [lam_split p H ell s₁ h1, ← hg, pow_add]
      rw [pow_add] at e
      linear_combination e
    by_cases es0 : s = s₀
    · rw [es0]
      refine ⟨lam + ϖ ^ ρ • lam', 0, ?_⟩
      have hc := hν s₀ hs0
      rw [hk0] at hc ⊢
      obtain ⟨N, c, z, hc, hz⟩ := hc
      obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp hf0
      refine ⟨N, c, z + C (ϖ ^ N) • ((lamAway p H ell s₀ * h) • cst lam'), hc, ?_⟩
      funext i
      have e := congrFun hz i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, cst, pow_zero, map_one,
        one_mul, map_add, map_mul] at e ⊢
      rw [lam_split p H ell s₀ hs0, pow_add]
      rw [pow_add] at e
      linear_combination e - (C (ϖ ^ N) * p s₀ ^ H s₀ * lamAway p H ell s₀ * C (lam' i)) * hh
    rw [hthin s hs es0 es1]
    refine ⟨lam, 0, ?_⟩
    have hc := hν s hs
    rw [hthin s hs es0 es1] at hc
    obtain ⟨N, z, hz⟩ := hc
    refine ⟨N, z + C (ϖ ^ N) • ((lamAway p H ell s * fρ) • cst lam'), ?_⟩
    funext i
    have e := congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, cst, pow_zero, map_one,
      one_mul] at e ⊢
    rw [lam_split p H ell s hs]
    linear_combination e
end Formalism.ExponentWindows
