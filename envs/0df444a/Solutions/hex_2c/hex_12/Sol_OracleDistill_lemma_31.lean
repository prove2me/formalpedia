-- Prove2me | solution 1 for OracleDistill.lemma_31
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:09:20.372219+00:00
-- url     : https://prove2.me/submissions/9257ed24-fd1a-4df8-aaef-40f4557b9833

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Theorems.hex_7e.hex_0d.Thm_OracleDistill_lemma_4
import Theorems.hex_a9.hex_53.Thm_OracleDistill_lemma_33

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L30

def supp {n : ℕ} (c : Bits n) : Finset (Fin n) := Finset.univ.filter fun i => c i = true

lemma weight_eq {n : ℕ} (c : Bits n) : weight c = (supp c).card := rfl

lemma dotB_eq {n : ℕ} (a z : Bits n) : dotB a z = (supp a ∩ supp z).card := by
  unfold dotB supp
  congr 1
  ext i
  simp

lemma supp_bij {n : ℕ} (k : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), f (supp c) =
      ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f T := by
  apply Finset.sum_nbij' (fun c => supp c) (fun T i => decide (i ∈ T))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [Finset.mem_powersetCard, ← weight_eq, hc]
  · intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    have hf : supp (fun i => decide (i ∈ T)) = T := by ext i; simp [supp]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [weight_eq, hf]; exact hT'.2
  · intro c _; funext i; simp [supp]
  · intro T _; ext i; simp [supp]
  · intro c _; rfl

lemma count_inter {n : ℕ} (S : Finset (Fin n)) (k j : ℕ) (hj : j ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
      fun T => (T ∩ S).card = j).card = S.card.choose j * (n - S.card).choose (k - j) := by
  have hSc : (Sᶜ).card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← hSc, ← Finset.card_powersetCard j S, ← Finset.card_powersetCard (k - j) Sᶜ,
    ← Finset.card_product]
  symm
  apply Finset.card_nbij' (fun AB => AB.1 ∪ AB.2) (fun T => (T ∩ S, T \ S))
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := hAB
    have hdisj : Disjoint AB.1 AB.2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := hB1 hx2
      rw [Finset.mem_compl] at this
      exact this (hA1 hx1)
    have hBS : AB.2 ∩ S = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hx hxS; have := hB1 hx; rw [Finset.mem_compl] at this; exact this hxS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hA2, hB2]; omega
    · rw [Finset.union_inter_distrib_right, hBS, Finset.union_empty,
        Finset.inter_eq_left.mpr hA1, hA2]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨-, hTk⟩, hTj⟩ := hT
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hTj⟩, ⟨?_, ?_⟩⟩
    · intro x hx; rw [Finset.mem_sdiff] at hx; exact Finset.mem_compl.mpr hx.2
    · have := Finset.card_sdiff_add_card_inter T S
      omega
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, -⟩, ⟨hB1, -⟩⟩ := hAB
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact hx
        · have := hB1 hx; rw [Finset.mem_compl] at this; exact absurd hxS this
      · intro hx; exact ⟨Or.inl hx, hA1 hx⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact absurd (hA1 hx) hxS
        · exact hx
      · intro hx
        have := hB1 hx; rw [Finset.mem_compl] at this
        exact ⟨Or.inr hx, this⟩
  · intro T _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

lemma kraw_eq {n : ℕ} (k : ℕ) (z : Bits n) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), (-1 : ℝ) ^ dotB c z =
      kraw n k (weight z) := by
  simp_rw [dotB_eq]
  rw [supp_bij k (fun T => (-1 : ℝ) ^ (T ∩ supp z).card)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => (T ∩ supp z).card) (t := Finset.range (k + 1))]
  · unfold kraw
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by simp at hj; omega
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, nsmul_eq_mul, count_inter (supp z) k j hjk, ← weight_eq]
    push_cast
    ring
  · intro T hT
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := supp z))
    rw [(Finset.mem_powersetCard.mp hT).2] at this
    simp only [Finset.mem_range]; omega

lemma chi_prod {n : ℕ} (a z : Bits n) :
    (-1 : ℝ) ^ dotB a z = ∏ i, (if (a i && z i) = true then (-1 : ℝ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma chi_xor {n : ℕ} (a b z : Bits n) :
    (-1 : ℝ) ^ dotB a z * (-1 : ℝ) ^ dotB b z = (-1 : ℝ) ^ dotB (xorB a b) z := by
  rw [chi_prod, chi_prod, chi_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases z i <;> simp

lemma xor_self_eq {n : ℕ} (a b : Bits n) : xorB a b = (fun _ => false) ↔ a = b := by
  constructor
  · intro h; funext i; have := congrFun h i; unfold xorB at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h; subst h; funext i; unfold xorB; simp

lemma weight_zero_iff {n : ℕ} (c : Bits n) : weight c = 0 ↔ c = fun _ => false := by
  unfold weight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; have := h (Finset.mem_univ i); simpa using this
  · intro h i _; rw [h]; simp

lemma weight_le {n : ℕ} (c : Bits n) : weight c ≤ n := by
  unfold weight
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => c i = true)
  rwa [Finset.card_univ, Fintype.card_fin] at this

lemma card_weight {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have := supp_bij (n := n) j (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this


lemma chi_sum {n : ℕ} (d : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB d z = if d = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_prod]
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => if (d i && b) = true then (-1 : ℝ) else 1)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  have e : ∀ i, ∑ b ∈ (Finset.univ : Finset Bool), (if (d i && b) = true then (-1 : ℝ) else 1) =
      if d i = true then 0 else 2 := by
    intro i; cases d i <;> simp <;> norm_num
  simp_rw [e]
  split_ifs with hd
  · subst hd; simp
  · obtain ⟨i, hi⟩ : ∃ i, d i = true := by
      by_contra hc; push_neg at hc; apply hd; funext i; simpa using hc i
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

lemma sum_weight {n : ℕ} (f : ℕ → ℝ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * f w = ∑ z : Bits n, f (weight z) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun z : Bits n => weight z) (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le z)))]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), Finset.sum_const,
    nsmul_eq_mul, card_weight]

lemma kraw_sq_sum {n : ℕ} (k : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * kraw n k w ^ 2 = 2 ^ n * n.choose k := by
  rw [sum_weight (fun w => kraw n k w ^ 2)]
  simp_rw [← kraw_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k),
      ∑ c' ∈ (Finset.univ.filter fun c : Bits n => weight c = k), ∑ z : Bits n,
        (-1 : ℝ) ^ dotB c z * (-1 : ℝ) ^ dotB c' z = 2 ^ n := by
    intro c hc
    simp_rw [chi_xor, chi_sum, xor_self_eq]
    rw [Finset.sum_ite_eq]
    rw [if_pos hc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun c : Bits n => weight c = k)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, card_weight, nsmul_eq_mul]
  ring

lemma orth {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n k w ^ 2 = 1 := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have e : ∀ w, piBin n w * Rk n k w ^ 2 = ((n.choose w : ℝ) * kraw n k w ^ 2) / (2 ^ n * n.choose k) := by
    intro w
    unfold piBin Rk
    rw [div_pow, Real.sq_sqrt hc.le]
    field_simp
  simp_rw [e]
  rw [← Finset.sum_div, kraw_sq_sum, div_self (by positivity)]

lemma Rk_big {n : ℕ} (k w : ℕ) (hk : n < k) : Rk n k w = 0 := by
  unfold Rk
  rw [Nat.choose_eq_zero_of_lt hk]
  simp

lemma kraw_zero {n : ℕ} (k : ℕ) : kraw n k 0 = n.choose k := by
  unfold kraw
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]; simp
  · intro h; simp at h

end L30

namespace W42K

open L30

lemma kraw_mul_sum {n : ℕ} (i j : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * (kraw n i w * kraw n j w) =
      if i = j then (2 : ℝ) ^ n * n.choose i else 0 := by
  rw [sum_weight (fun w => kraw n i w * kraw n j w)]
  simp_rw [← kraw_eq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun c : Bits n => weight c = j)]
  have e : ∀ c c' : Bits n, ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * (-1 : ℝ) ^ dotB c' z =
      if c = c' then (2 : ℝ) ^ n else 0 := by
    intro c c'
    simp_rw [chi_xor, chi_sum]
    by_cases h : c = c'
    · rw [if_pos ((xor_self_eq c c').mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((xor_self_eq c c').mp h')), if_neg h]
  simp_rw [e]
  simp_rw [Finset.sum_ite_eq]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (fun c hc => if_pos hc), Finset.sum_const, card_weight, nsmul_eq_mul]
    ring
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro c hc
    rw [if_neg]
    intro hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    exact hij (hc.symm.trans hc')

lemma orthonormal {n : ℕ} (i j : ℕ) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n i w * Rk n j w =
      if i = j ∧ i ≤ n then 1 else 0 := by
  by_cases hi : n < i
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero; intro w _
    rw [Rk_big i w hi]; ring
  by_cases hj : n < j
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero; intro w _
    rw [Rk_big j w hj]; ring
  have hci : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega)
  have hcj : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have e : ∀ w, piBin n w * Rk n i w * Rk n j w =
      ((n.choose w : ℝ) * (kraw n i w * kraw n j w)) /
        (2 ^ n * (Real.sqrt (n.choose i) * Real.sqrt (n.choose j))) := by
    intro w
    unfold piBin Rk
    field_simp
  simp_rw [e]
  rw [← Finset.sum_div, kraw_mul_sum]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos ⟨rfl, by omega⟩, Real.mul_self_sqrt hci.le, div_self (by positivity)]
  · rw [if_neg hij, if_neg (fun h => hij h.1), zero_div]

noncomputable def Kpoly (n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) *
    (descPochhammer ℝ j * (descPochhammer ℝ (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X))

lemma Kpoly_eval (n k w : ℕ) (hw : w ≤ n) : (Kpoly n k).eval (w : ℝ) = kraw n k w := by
  unfold Kpoly kraw
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro j hj
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_comp,
    descPochhammer_eval_eq_descFactorial, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rw [show ((n : ℝ) - w) = ((n - w : ℕ) : ℝ) by push_cast [Nat.cast_sub hw]; ring,
    descPochhammer_eval_eq_descFactorial]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((k - j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  field_simp

lemma Kpoly_natDegree (n k : ℕ) : (Kpoly n k).natDegree ≤ k := by
  unfold Kpoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (descPochhammer ℝ j).natDegree = j := descPochhammer_natDegree ℝ j
  have h2 : ((descPochhammer ℝ (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)).natDegree ≤
      k - j := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    rw [descPochhammer_natDegree]
    have : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp
    calc (k - j) * (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ (k - j) * 1 :=
          Nat.mul_le_mul_left _ this
      _ = k - j := mul_one _
  simp only [Finset.mem_range] at hj
  omega

end W42K

namespace W42K

open L30

lemma Rk_zero_val (n w : ℕ) (hw : w ≤ n) : Rk n 0 w = 1 := by
  unfold Rk kraw
  simp

lemma kappa_pos (n d w : ℕ) (hw : w ≤ n) : 0 < kappa n d w := by
  unfold kappa
  have h0 : Rk n 0 w ^ 2 = 1 := by rw [Rk_zero_val n w hw]; norm_num
  calc (0 : ℝ) < Rk n 0 w ^ 2 := by rw [h0]; norm_num
    _ ≤ ∑ i ∈ Finset.range (d + 1), Rk n i w ^ 2 :=
        Finset.single_le_sum (f := fun i => Rk n i w ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_range.mpr (Nat.succ_pos d))

lemma piBin_pos (n w : ℕ) (hw : w ≤ n) : 0 < piBin n w := by
  unfold piBin
  have : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hw
  positivity

/-- The reproducing kernel bound from the hypercontractive mass bound (Lemma 33). -/
lemma kappa_mul_le (n d w₀ : ℕ) (hw : w₀ ≤ n) :
    piBin n w₀ * kappa n d w₀ ≤ (2 : ℝ) ^ d * piBin n w₀ ^ ((1 : ℝ) / 3) := by
  set K := kappa n d w₀ with hK
  have hK0 : 0 < K := kappa_pos n d w₀ hw
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  set c : ℕ → ℝ := fun i => Rk n i w₀ / Real.sqrt K with hc
  set f : Polynomial ℝ := ∑ i ∈ Finset.range (d + 1),
    Polynomial.C (c i / Real.sqrt (n.choose i : ℝ)) * Kpoly n i with hf
  have hfdeg : f.natDegree ≤ d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Kpoly_natDegree n i).trans ?_
    simp only [Finset.mem_range] at hi; omega
  have hfeval : ∀ w, w ≤ n → f.eval (w : ℝ) = ∑ i ∈ Finset.range (d + 1), c i * Rk n i w := by
    intro w hw'
    rw [hf, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl; intro i _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Kpoly_eval n i w hw']
    unfold Rk; ring
  -- normalization
  have hnorm : ∑ w ∈ Finset.range (n + 1), piBin n w * f.eval (w : ℝ) ^ 2 = 1 := by
    have e1 : ∀ w ∈ Finset.range (n + 1), piBin n w * f.eval (w : ℝ) ^ 2 =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
          c i * c j * (piBin n w * Rk n i w * Rk n j w) := by
      intro w hw'
      rw [hfeval w (by simp at hw'; omega), sq, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range (n + 1)) (t := Finset.range (d + 1))]
    simp_rw [← Finset.mul_sum, orthonormal]
    have e2 : ∀ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        c i * c j * (if i = j ∧ i ≤ n then (1 : ℝ) else 0) = Rk n i w₀ ^ 2 / K := by
      intro i hi
      rw [Finset.sum_eq_single i]
      · by_cases hin : i ≤ n
        · rw [if_pos ⟨rfl, hin⟩, hc]
          field_simp
          rw [Real.sq_sqrt hK0.le]
        · rw [if_neg (fun h => hin h.2), Rk_big i w₀ (by omega)]
          ring
      · intro j _ hji
        rw [if_neg (fun h => hji h.1.symm)]; ring
      · intro h; exact absurd hi h
    rw [Finset.sum_congr rfl e2, ← Finset.sum_div]
    have hKs : (∑ i ∈ Finset.range (d + 1), Rk n i w₀ ^ 2) = K := by rw [hK]; rfl
    rw [hKs]
    exact div_self hK0.ne'
  have h33 := lemma_33 n d f hfdeg hnorm {w₀}
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)))
  rw [Finset.sum_singleton, Finset.sum_singleton] at h33
  have hfw : f.eval (w₀ : ℝ) ^ 2 = K := by
    rw [hfeval w₀ hw]
    have : ∑ i ∈ Finset.range (d + 1), c i * Rk n i w₀ = K / Real.sqrt K := by
      rw [hc, hK]; unfold kappa
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      ring
    rw [this, div_pow, Real.sq_sqrt hK0.le, sq]
    field_simp
  rw [hfw] at h33
  exact h33

lemma piBin_window_ge (n : ℕ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (w : ℕ)
    (hw : InWindow n β w) :
    (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) / (n + 1) ≤ piBin n w := by
  obtain ⟨hw1, hwn, hwin⟩ := hw
  have hn : 1 ≤ n := le_trans hw1 hwn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 := (lemma_4 n hn).1 w hwn
  -- entropy comparison
  have hx : |(w : ℝ) / n - 1 / 2| ≤ β := by
    rw [show (w : ℝ) / n - 1 / 2 = ((w : ℝ) - n / 2) / n by field_simp, abs_div,
      abs_of_pos hn', div_le_iff₀ hn']
    exact hwin.le
  have hH : H2 (1 / 2 - β) ≤ H2 ((w : ℝ) / n) := by
    unfold H2
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    have hmono := Real.binEntropy_strictMonoOn.monotoneOn
    rcases le_total ((w : ℝ) / n) (1 / 2) with hle | hle
    · apply hmono
      · constructor <;> norm_num <;> linarith
      · constructor
        · have := (abs_le.mp hx).1; linarith
        · norm_num; linarith
      · have := (abs_le.mp hx).1; linarith
    · rw [← Real.binEntropy_one_sub ((w : ℝ) / n)]
      apply hmono
      · constructor <;> norm_num <;> linarith
      · constructor
        · have := (abs_le.mp hx).2; linarith
        · norm_num; linarith
      · have := (abs_le.mp hx).2; linarith
  unfold piBin Ibeta
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hpow : (2 : ℝ) ^ (-((n : ℝ) * (1 - H2 (1 / 2 - β)))) =
      (2 : ℝ) ^ ((n : ℝ) * H2 (1 / 2 - β)) / 2 ^ n := by
    rw [show -((n : ℝ) * (1 - H2 (1 / 2 - β))) = (n : ℝ) * H2 (1 / 2 - β) - n by ring,
      Real.rpow_sub (by norm_num), Real.rpow_natCast]
  rw [hpow]
  have hmono2 : (2 : ℝ) ^ ((n : ℝ) * H2 (1 / 2 - β)) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 ((w : ℝ) / n)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hH hn'.le)
  rw [div_div, div_le_div_iff₀ (by positivity) h2n]
  have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  rw [mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)] at this
  nlinarith

end W42K

namespace W42K

theorem main31 (n : ℕ) (α β : ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (w : ℕ)
    (hw : InWindow n β w) :
    kappa n (2 * Nat.floor (α * n)) w ≤
      ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (2 * Ibeta β / 3 + 2 * α)) := by
  have hwn : w ≤ n := hw.2.1
  set d := 2 * Nat.floor (α * n) with hd
  have hp := piBin_pos n w hwn
  have h1 := kappa_mul_le n d w hwn
  have hL := piBin_window_ge n β hβ0 hβ1 w hw
  set L := (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) / (n + 1) with hLdef
  have hL0 : 0 < L := by positivity
  set K := kappa n d w with hK
  -- K ≤ 2^d / p^{2/3}
  have hsplit : piBin n w = piBin n w ^ ((1 : ℝ) / 3) * piBin n w ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hp]; norm_num
  have hp13 : 0 < piBin n w ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hp _
  have hp23 : 0 < piBin n w ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hp _
  have h2 : K * piBin n w ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ d := by
    nth_rewrite 1 [hsplit] at h1
    have : piBin n w ^ ((1 : ℝ) / 3) * (K * piBin n w ^ ((2 : ℝ) / 3)) ≤
        piBin n w ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ d := by linarith
    exact le_of_mul_le_mul_left this hp13
  have hL23 : L ^ ((2 : ℝ) / 3) ≤ piBin n w ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hL0.le hL (by norm_num)
  have hL23pos : 0 < L ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  have hK0 : 0 < K := kappa_pos n d w hwn
  have h3 : K * L ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ d :=
    le_trans (mul_le_mul_of_nonneg_left hL23 hK0.le) h2
  -- evaluate L^{2/3}
  have hLe : L ^ ((2 : ℝ) / 3) =
      (2 : ℝ) ^ (-((n : ℝ) * (2 * Ibeta β / 3))) / ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
    rw [hLdef, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have hdα : (d : ℝ) ≤ (n : ℝ) * (2 * α) := by
    rw [hd]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ α * n)
    nlinarith
  have h2d : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ ((n : ℝ) * (2 * α)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdα
  rw [hLe] at h3
  have hn1 : (0 : ℝ) < ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) := by positivity
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (-((n : ℝ) * (2 * Ibeta β / 3))) := by positivity
  have h4 : K ≤ (2 : ℝ) ^ ((n : ℝ) * (2 * α)) * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) /
      (2 : ℝ) ^ (-((n : ℝ) * (2 * Ibeta β / 3))) := by
    rw [le_div_iff₀ hpowpos]
    have := le_trans h3 h2d
    rw [mul_div_assoc', div_le_iff₀ hn1] at this
    linarith
  calc K ≤ (2 : ℝ) ^ ((n : ℝ) * (2 * α)) * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) /
        (2 : ℝ) ^ (-((n : ℝ) * (2 * Ibeta β / 3))) := h4
    _ = ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (2 * Ibeta β / 3 + 2 * α)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg]
        rw [show (n : ℝ) * (2 * Ibeta β / 3 + 2 * α) = (n : ℝ) * (2 * α) + (n : ℝ) * (2 * Ibeta β / 3)
          by ring, Real.rpow_add (by norm_num)]
        ring

end W42K

/-- **Lemma 31** (Reproducing-kernel bound on the window; arXiv:2609.31596v1, Lemma 31, p. 74). For all
`w ∈ W`, `κ_{2r}(w) ≤ (n + 1)^{2/3} 2^{n(2I(β)/3 + 2α)}` (E24). (`r = ⌊αn⌋`, `α > 0`,
`β ∈ (0, 1/2)`.) -/
theorem solution (n : ℕ) (α β : ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (w : ℕ)
    (hw : InWindow n β w) :
    kappa n (2 * Nat.floor (α * n)) w ≤
      ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (2 * Ibeta β / 3 + 2 * α)) :=
  W42K.main31 n α β hα hβ0 hβ1 w hw
