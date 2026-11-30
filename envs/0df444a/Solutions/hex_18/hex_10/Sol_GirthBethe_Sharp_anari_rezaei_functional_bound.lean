-- Prove2me | solution 1 for GirthBethe.Sharp.anari_rezaei_functional_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:34:57.199234+00:00
-- url     : https://prove2.me/submissions/06e682a0-9ea2-4b56-84e1-5b33fa933b7e

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals
import Theorems.hex_b2.hex_6f.Thm_GirthBethe_Sharp_ar_ordered_phi_bound

open Finset GirthBethe.Sharp

namespace GBx_ARA2

noncomputable def phiF {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  (∑ k, p k * Real.log (∑ j ∈ Iic k, p j)) + (∑ k, p k * Real.log (∑ j ∈ Ici k, p j)) -
    2 * ∑ k, (1 - p k) * Real.log (1 - p k)

lemma sum_Ici_rev {m : ℕ} (f : Fin m → ℝ) (t : Fin m) :
    ∑ r ∈ Ici t, f (Fin.rev r) = ∑ j ∈ Iic (Fin.rev t), f j := by
  apply Finset.sum_nbij' Fin.rev Fin.rev
  · intro r hr; simp only [mem_Ici] at hr; simp [Fin.rev_le_rev, hr]
  · intro j hj; simp only [mem_Iic] at hj; simp only [mem_Ici]
    rw [← Fin.rev_le_rev, Fin.rev_rev]; exact hj
  · intro r _; simp
  · intro j _; simp
  · intro r _; rfl

lemma ar_formula {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    anariRezaei q = (1 / (2 * (Fintype.card (Fin (Fintype.card ι) ≃ ι) : ℝ))) *
      ∑ π : Fin (Fintype.card ι) ≃ ι, phiF (fun t => q (π t)) := by
  have hN : (0 : ℝ) < (Fintype.card (Fin (Fintype.card ι) ≃ ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(Fintype.equivFin ι).symm⟩
  have hsuf : ∀ (π : Fin (Fintype.card ι) ≃ ι) t, suffixMass q π t = ∑ r ∈ Ici t, q (π r) := by
    intro π t; unfold suffixMass; rw [filter_le_eq_Ici]
  let e : (Fin (Fintype.card ι) ≃ ι) ≃ (Fin (Fintype.card ι) ≃ ι) :=
    { toFun := fun π => Fin.revPerm.trans π
      invFun := fun π => Fin.revPerm.trans π
      left_inv := fun π => by ext t; simp
      right_inv := fun π => by ext t; simp }
  have hrev : ∀ π : Fin (Fintype.card ι) ≃ ι,
      (∑ t, q (e π t) * Real.log (suffixMass q (e π) t)) =
        ∑ k, q (π k) * Real.log (∑ j ∈ Iic k, q (π j)) := by
    intro π
    simp only [hsuf]
    have : ∀ t, (∑ r ∈ Ici t, q (e π r)) = ∑ j ∈ Iic (Fin.rev t), q (π j) := by
      intro t; exact sum_Ici_rev (fun j => q (π j)) t
    simp only [this]
    exact Equiv.sum_comp Fin.revPerm (fun k => q (π k) * Real.log (∑ j ∈ Iic k, q (π j)))
  have hS : (∑ π : Fin (Fintype.card ι) ≃ ι, ∑ t, q (π t) * Real.log (suffixMass q π t)) =
      ∑ π : Fin (Fintype.card ι) ≃ ι, ∑ k, q (π k) * Real.log (∑ j ∈ Iic k, q (π j)) := by
    rw [← Equiv.sum_comp e (fun π => ∑ t, q (π t) * Real.log (suffixMass q π t))]
    exact Finset.sum_congr rfl (fun π _ => hrev π)
  have hg : ∀ π : Fin (Fintype.card ι) ≃ ι, (∑ t, (1 - q (π t)) * Real.log (1 - q (π t))) =
      ∑ i, (1 - q i) * Real.log (1 - q i) :=
    fun π => Equiv.sum_comp π (fun i => (1 - q i) * Real.log (1 - q i))
  have hphi : ∀ π : Fin (Fintype.card ι) ≃ ι, phiF (fun t => q (π t)) =
      (∑ k, q (π k) * Real.log (∑ j ∈ Iic k, q (π j))) +
        (∑ t, q (π t) * Real.log (suffixMass q π t)) -
        2 * ∑ i, (1 - q i) * Real.log (1 - q i) := by
    intro π; simp only [phiF, hsuf, hg]
  have hsum : (∑ π : Fin (Fintype.card ι) ≃ ι, phiF (fun t => q (π t))) =
      2 * (∑ π : Fin (Fintype.card ι) ≃ ι, ∑ t, q (π t) * Real.log (suffixMass q π t)) -
        (Fintype.card (Fin (Fintype.card ι) ≃ ι) : ℝ) *
          (2 * ∑ i, (1 - q i) * Real.log (1 - q i)) := by
    rw [Finset.sum_congr rfl (fun π _ => hphi π), sum_sub_distrib, sum_add_distrib, ← hS,
      sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  unfold anariRezaei compEntropy
  rw [sum_neg_distrib]
  generalize (Fintype.card (Fin (Fintype.card ι) ≃ ι) : ℝ) = N at hN ⊢
  field_simp
  ring

lemma phi_half (m : ℕ) (hm : m = 2) : phiF (fun _ : Fin m => (1 / 2 : ℝ)) = Real.log 2 := by
  subst hm
  simp only [phiF, Fin.sum_univ_two, sum_const, nsmul_eq_mul]
  have h0 : (Iic (0 : Fin 2)).card = 1 := by decide
  have h1 : (Iic (1 : Fin 2)).card = 2 := by decide
  have h2 : (Ici (0 : Fin 2)).card = 2 := by decide
  have h3 : (Ici (1 : Fin 2)).card = 1 := by decide
  rw [h0, h1, h2, h3]
  have : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  norm_num
  rw [this]
  ring

lemma avg_le (N S L : ℝ) (hN : 0 < N) (h : S ≤ N * L) : 1 / (2 * N) * S ≤ L / 2 := by
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma avg_eq (N L : ℝ) (hN : 0 < N) : 1 / (2 * N) * (N * L) = L / 2 := by
  field_simp

end GBx_ARA2

open GBx_ARA2 in
theorem solution :
    (∀ d : ℕ, 1 ≤ d → ∀ q ∈ stdSimplex ℝ (Fin d), anariRezaei q ≤ Real.log 2 / 2) ∧
      anariRezaei (![1 / 2, 1 / 2] : Fin 2 → ℝ) = Real.log 2 / 2 := by
  constructor
  · intro d _ q hq
    rw [ar_formula]
    have hN : (0 : ℝ) < (Fintype.card (Fin (Fintype.card (Fin d)) ≃ Fin d) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(Fintype.equivFin (Fin d)).symm⟩
    have hb : ∀ π : Fin (Fintype.card (Fin d)) ≃ Fin d,
        phiF (fun t => q (π t)) ≤ Real.log 2 := by
      intro π
      apply ar_ordered_phi_bound
      refine ⟨fun t => hq.1 (π t), ?_⟩
      rw [Equiv.sum_comp π q]; exact hq.2
    have h := Finset.sum_le_sum (fun π (_ : π ∈ univ) => hb π)
    rw [sum_const, card_univ, nsmul_eq_mul] at h
    exact avg_le _ _ _ hN h
  · rw [ar_formula]
    have hc : ∀ π : Fin (Fintype.card (Fin 2)) ≃ Fin 2,
        phiF (fun t => (![1 / 2, 1 / 2] : Fin 2 → ℝ) (π t)) = Real.log 2 := by
      intro π
      have : (fun t => (![1 / 2, 1 / 2] : Fin 2 → ℝ) (π t)) = fun _ => (1 / 2 : ℝ) := by
        funext t; generalize π t = i; fin_cases i <;> rfl
      rw [this]; exact phi_half _ (Fintype.card_fin 2)
    have hN : (0 : ℝ) < (Fintype.card (Fin (Fintype.card (Fin 2)) ≃ Fin 2) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(Fintype.equivFin (Fin 2)).symm⟩
    rw [Finset.sum_congr rfl (fun π _ => hc π), sum_const, card_univ, nsmul_eq_mul]
    exact avg_eq _ _ hN
