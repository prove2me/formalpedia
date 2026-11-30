-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_le_of_pow_idealOfVars_le_tangentIdeal_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:22:05.602129+00:00
-- url     : https://prove2.me/submissions/eb1f4b2f-9b2c-48f7-8e7f-586eb9c17ee3

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Theorems.hex_1f.hex_00.Thm_Nikodym_LowerBound_mem_pow_idealOfVars_of_isHomogeneous
import Theorems.hex_ec.hex_f1.Thm_Nikodym_LowerBound_homogeneousComponent_mem_of_mem_tangentIdeal
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le
import Theorems.hex_c4.hex_33.Thm_Nikodym_LowerBound_coe_quotDim
import Theorems.hex_3c.hex_d0.Thm_Nikodym_LowerBound_height_map_eq_ringKrullDim_of_isMaximal
import Theorems.hex_02.hex_5a.Thm_Nikodym_LowerBound_idealOfVars_isMaximal
import Theorems.hex_30.hex_be.Thm_Nikodym_LowerBound_idealOfVars_ne_top
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K))
    [I.IsPrime] (hI : I ≤ idealOfVars (Fin d) K) {s N : ℕ} {y : Fin s → MvPolynomial (Fin d) K}
    (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin d) K ^ N ≤ tangentIdeal I ⊔ Ideal.span (Set.range y)) :
    quotDim I ≤ s := by
  classical
  have h𝔪max : (idealOfVars (Fin d) K).IsMaximal := idealOfVars_isMaximal
  have hspan : (Ideal.span (Set.range y)).IsHomogeneous (homogeneousSubmodule (Fin d) K) :=
    Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨1, hy i⟩)
  set J₀ : Ideal (MvPolynomial (Fin d) K) := I ⊔ Ideal.span (Set.range y) with hJ₀
  have hIJ₀ : I ≤ J₀ := le_sup_left
  have hJ₀𝔪 : J₀ ≤ idealOfVars (Fin d) K := by
    refine sup_le hI (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    simpa using mem_pow_idealOfVars_of_isHomogeneous (hy i)
  -- Step 1: `𝔪 ^ N ≤ J₀ ⊔ 𝔪 ^ (N + 1)`, by taking homogeneous components.
  have hstep : idealOfVars (Fin d) K ^ N ≤ J₀ ⊔ idealOfVars (Fin d) K ^ (N + 1) := by
    intro F hF
    obtain ⟨G, hG, H, hH, hGH⟩ := Submodule.mem_sup.mp (hN hF)
    rw [← sum_homogeneousComponent F]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rcases lt_or_ge n N with hn | hn
    · rw [homogeneousComponent_eq_zero']
      · exact zero_mem _
      · intro x hx
        have := (mem_pow_idealOfVars_iff N F).mp hF x hx
        omega
    · rw [← hGH, map_add]
      refine add_mem ?_ ?_
      · have hle : I ⊔ idealOfVars (Fin d) K ^ (n + 1) ≤ J₀ ⊔ idealOfVars (Fin d) K ^ (N + 1) :=
          sup_le_sup hIJ₀ (Ideal.pow_le_pow_right (by omega))
        exact hle (homogeneousComponent_mem_of_mem_tangentIdeal hG n)
      · exact Ideal.mem_sup_left (Ideal.mem_sup_right (homogeneousComponent_mem_of_mem hspan hH n))
  -- Step 2: Nakayama gives `ρ ≡ 1 (mod 𝔪)` with `ρ 𝔪 ^ N ≤ J₀`.
  obtain ⟨ρ, hρ1, hρ⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := idealOfVars (Fin d) K) (N := J₀) (N' := idealOfVars (Fin d) K ^ N)
    (P := idealOfVars (Fin d) K ^ N) (Ideal.fg_of_isNoetherianRing _) le_rfl
    (by rwa [Ideal.smul_eq_mul, ← pow_succ'])
  -- Step 3: `𝔪` is a minimal prime over `J₀`.
  have hmin : idealOfVars (Fin d) K ∈ J₀.minimalPrimes := by
    refine ⟨⟨h𝔪max.isPrime, hJ₀𝔪⟩, ?_⟩
    rintro q ⟨hq, hJ₀q⟩ hq𝔪
    have hρq : ρ ∉ q := fun h ↦ by
      have h1 : ρ - (ρ - 1) ∈ idealOfVars (Fin d) K := sub_mem (hq𝔪 h) hρ1
      rw [sub_sub_cancel] at h1
      exact idealOfVars_ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    intro x hx
    have hx' : ρ * x ^ N ∈ q :=
      hJ₀q (hρ (Submodule.smul_mem_pointwise_smul _ ρ _ (Ideal.pow_mem_pow hx N)))
    exact hq.mem_of_pow_mem N ((hq.mem_or_mem hx').resolve_left hρq)
  -- Step 4: push to `P ⧸ I`: `𝔪 / I` is minimal over the classes of the `yᵢ`.
  have hmin' : (idealOfVars (Fin d) K).map (Ideal.Quotient.mk I) ∈
      (J₀.map (Ideal.Quotient.mk I)).minimalPrimes := by
    rw [Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hIJ₀]
    exact ⟨_, hmin, rfl⟩
  have hmap : J₀.map (Ideal.Quotient.mk I) =
      Ideal.span (↑(Finset.univ.image fun i ↦ Ideal.Quotient.mk I (y i)) :
        Set (MvPolynomial (Fin d) K ⧸ I)) := by
    rw [hJ₀, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  rw [hmap] at hmin'
  -- Step 5: Krull's height theorem and A01.
  have hht : ((idealOfVars (Fin d) K).map (Ideal.Quotient.mk I)).height ≤ (s : ℕ∞) := by
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin').trans ?_
    exact_mod_cast Finset.card_image_le.trans (Finset.card_fin s).le
  have h1 := height_map_eq_ringKrullDim_of_isMaximal K I h𝔪max hI
  have h2 := coe_quotDim I Ideal.IsPrime.ne_top'
  have h3 : ((quotDim I : ℕ) : WithBot ℕ∞) ≤ ((s : ℕ) : WithBot ℕ∞) := by
    rw [h2, ← h1, ← WithBot.coe_natCast]
    exact WithBot.coe_le_coe.mpr hht
  exact_mod_cast h3
end Nikodym.LowerBound
