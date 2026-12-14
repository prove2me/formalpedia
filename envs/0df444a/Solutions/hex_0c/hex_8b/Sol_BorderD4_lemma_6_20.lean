-- Prove2me | solution 1 for BorderD4.lemma_6_20
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:55:22.966483+00:00
-- url     : https://prove2.me/submissions/e7df9fe3-ef7a-4b00-bd4b-3efd08e7149c

import Mathlib
import Definitions.hex_4f.hex_f0.Def_BorderD4_sumProduct
import Definitions.hex_32.hex_6c.Def_BorderD4_evalAt
set_option autoImplicit false

open MvPolynomial
open scoped PowerSeries
open BorderD4

namespace P2M_0c8be5bf

lemma coeff_X_mul_eq_zero {F σ : Type*} [Field F] (a : σ) (φ : MvPowerSeries σ F)
    (m : σ →₀ ℕ) (hm : m a = 0) :
    MvPowerSeries.coeff m (MvPowerSeries.X a * φ) = 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_neg]
  intro h
  have := Finsupp.le_def.1 h a
  simp [hm] at this

end P2M_0c8be5bf

open P2M_0c8be5bf

theorem solution {F : Type*} [Field F] {k n : ℕ} (_hk : 1 ≤ k) (T : Finset (Fin (k + 1) × Fin n))
    (hT : Fintype.card (Fin (k + 1) × Fin n) - T.card ≤ k) (b : Fin (k + 1) × Fin n → F)
    (g : {a // a ∉ T} → MvPowerSeries T F)
    (hn : Fintype.card (Fin (k + 1) × Fin n) - T.card + (Function.support b).ncard < n) :
    aeval (uShift T b g) (sumProduct F k n) ≠ 0 ∧
    ∀ m : T →₀ ℕ, MvPowerSeries.coeff m (aeval (uShift T b g) (sumProduct F k n)) ≠ 0 →
      n - (Fintype.card (Fin (k + 1) × Fin n) - T.card) - (Function.support b).ncard ≤
        m.support.card := by
  classical
  have hf : aeval (uShift T b g) (sumProduct F k n) =
      ∑ j : Fin (k + 1), ∏ t : Fin n, uShift T b g (j, t) := by
    simp [sumProduct, map_sum, map_prod, aeval_X]
  set C := Fintype.card (Fin (k + 1) × Fin n) - T.card with hC
  set s := (Function.support b).ncard with hs
  set G : Fin (k + 1) → Finset (Fin n) :=
    fun j => Finset.univ.filter (fun t => (j, t) ∈ T ∧ b (j, t) = 0) with hGdef
  have hG : ∀ j, n - C - s ≤ (G j).card := by
    intro j
    have h1 : (Finset.univ.filter (fun t : Fin n => (j, t) ∉ T)).card ≤ C := by
      calc (Finset.univ.filter (fun t : Fin n => (j, t) ∉ T)).card ≤ Tᶜ.card := by
            apply Finset.card_le_card_of_injOn (fun t => (j, t))
            · intro t ht
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
              simpa using ht
            · intro t₁ _ t₂ _ h
              simpa using h
        _ = C := by rw [Finset.card_compl]
    have h2 : (Finset.univ.filter (fun t : Fin n => b (j, t) ≠ 0)).card ≤ s := by
      calc (Finset.univ.filter (fun t : Fin n => b (j, t) ≠ 0)).card
          ≤ (Finset.univ.filter (fun a => b a ≠ 0)).card := by
            apply Finset.card_le_card_of_injOn (fun t => (j, t))
            · intro t ht
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
              simpa using ht
            · intro t₁ _ t₂ _ h
              simpa using h
        _ = s := by
            rw [hs, ← Set.ncard_coe_finset]
            congr 1
            ext a
            simp [Function.mem_support]
    have h3 : n ≤ (G j).card + (Finset.univ.filter (fun t : Fin n => (j, t) ∉ T)).card +
        (Finset.univ.filter (fun t : Fin n => b (j, t) ≠ 0)).card := by
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ (G j ∪ Finset.univ.filter (fun t : Fin n => (j, t) ∉ T) ∪
              Finset.univ.filter (fun t : Fin n => b (j, t) ≠ 0)).card := by
            apply Finset.card_le_card
            intro t _
            simp only [hGdef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
        _ ≤ _ := by
            refine (Finset.card_union_le _ _).trans ?_
            exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    omega
  have hU_T : ∀ a (h : a ∈ T), uShift T b g a =
      MvPowerSeries.C (b a) + MvPowerSeries.X (⟨a, h⟩ : T) := by
    intro a h
    simp [uShift, h]
  have hdiv : ∀ j t (h : (j, t) ∈ T), b (j, t) = 0 →
      ∏ t' : Fin n, uShift T b g (j, t') =
        MvPowerSeries.X (⟨(j, t), h⟩ : T) * ∏ t' ∈ Finset.univ.erase t, uShift T b g (j, t') := by
    intro j t h hb
    rw [← Finset.mul_prod_erase Finset.univ (fun t' => uShift T b g (j, t')) (Finset.mem_univ t)]
    rw [hU_T _ h, hb, map_zero, zero_add]
  have hcoeff : ∀ j (m : T →₀ ℕ),
      MvPowerSeries.coeff m (∏ t' : Fin n, uShift T b g (j, t')) ≠ 0 →
      ∀ t (h : (j, t) ∈ T), b (j, t) = 0 → m ⟨(j, t), h⟩ ≠ 0 := by
    intro j m hm t h hb hm0
    apply hm
    rw [hdiv j t h hb]
    exact coeff_X_mul_eq_zero _ _ _ hm0
  refine ⟨?_, ?_⟩
  · -- pigeonhole: some block lies entirely in `T`
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (k + 1), ∀ t, (j₀, t) ∈ T := by
      by_contra hcon
      simp only [not_exists, not_forall] at hcon
      have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ Tᶜ.image Prod.fst := by
        intro j _
        obtain ⟨t, ht⟩ := hcon j
        exact Finset.mem_image.2 ⟨(j, t), Finset.mem_compl.2 ht, rfl⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_image_le (s := Tᶜ) (f := Prod.fst)
      rw [Finset.card_compl] at h2
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    set ι : Fin n → T := fun t => ⟨(j₀, t), hj₀ t⟩ with hι
    set S : Finset (Fin n) := Finset.univ.filter (fun t => b (j₀, t) = 0) with hS
    set m₀ : T →₀ ℕ := ∑ t ∈ S, Finsupp.single (ι t) 1 with hm₀
    have hblock : ∏ t : Fin n, uShift T b g (j₀, t) =
        MvPowerSeries.monomial m₀ 1 *
          ∏ t ∈ Finset.univ.filter (fun t => ¬ b (j₀, t) = 0), uShift T b g (j₀, t) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t => b (j₀, t) = 0)]
      congr 1
      have hmono : MvPowerSeries.monomial m₀ (1 : F) =
          ∏ t ∈ S, MvPowerSeries.monomial (Finsupp.single (ι t) 1) (1 : F) := by
        rw [MvPowerSeries.prod_monomial, Finset.prod_const_one]
      rw [hmono]
      apply Finset.prod_congr rfl
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [hU_T _ (hj₀ t), ht, map_zero, zero_add, MvPowerSeries.X_def]
    have hcoeff0 : MvPowerSeries.coeff m₀ (∏ t : Fin n, uShift T b g (j₀, t)) ≠ 0 := by
      rw [hblock, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [hU_T _ (hj₀ t), map_add, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X,
        add_zero]
      exact ht
    have hother : ∀ j, j ≠ j₀ → MvPowerSeries.coeff m₀ (∏ t : Fin n, uShift T b g (j, t)) = 0 := by
      intro j hj
      have hpos : 0 < (G j).card := by have := hG j; omega
      obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
      simp only [hGdef, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      by_contra hne
      apply hcoeff j m₀ hne t ht.1 ht.2
      rw [hm₀, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro t' _
      rw [Finsupp.single_apply, if_neg]
      intro heq
      apply hj
      have := congrArg (fun a : T => a.1.1) heq
      simpa [hι] using this.symm
    intro hzero
    have := congrArg (MvPowerSeries.coeff m₀) hzero
    rw [hf, map_sum, map_zero, Finset.sum_eq_single j₀ (fun j _ hj => hother j hj) (by simp)] at this
    exact hcoeff0 this
  · intro m hm
    rw [hf, map_sum] at hm
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    calc n - C - s ≤ (G j).card := hG j
      _ ≤ (m.support.image (fun a : T => a.1.2)).card := by
          apply Finset.card_le_card
          intro t ht
          simp only [hGdef, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp only [Finset.mem_image, Finsupp.mem_support_iff]
          exact ⟨⟨(j, t), ht.1⟩, hcoeff j m hj t ht.1 ht.2, rfl⟩
      _ ≤ m.support.card := Finset.card_image_le
