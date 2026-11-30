-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.prefix_born_marginal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:31:45.93713+00:00
-- url     : https://prove2.me/submissions/e6836082-6cf1-491b-b353-572c9bd989d7

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open Matrix
namespace QuantumOnePCA369.PauliPCA.BMaux
open QuantumOnePCA369.PauliPCA
lemma h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
lemma s0 : sgn 0 = 1 := by simp [sgn]
lemma s1 : sgn 1 = -1 := by simp [sgn, show (1 : ZMod 2).val = 1 from rfl]
lemma sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f
lemma tensor_expand {n : ℕ} (w : Fin n → ZMod 2 → ℂ) (P : Fin n → ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorQ (fun j => ∑ c, w j c • P j c) =
      ∑ y : Bits n, (∏ j, w j (y j)) • tensorQ (fun j => P j (y j)) := by
  ext a b
  simp only [tensorQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_univ_sum, ← Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
lemma proj_sum (b : PauliBasis) : ∑ c : ZMod 2, b.proj c = 1 := by
  rw [sum_zmod2]
  simp only [PauliBasis.proj, s0, s1, one_smul, neg_smul, ← smul_add]
  rw [show (1 + b.obs) + (1 + -b.obs) = (2 : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) by
    rw [two_smul]; abel, smul_smul]
  norm_num
lemma projZ_apply (c u v : ZMod 2) :
    PauliBasis.Z.proj c u v = if u = v ∧ u = c then 1 else 0 := by
  rcases h2 c with rfl | rfl <;> rcases h2 u with rfl | rfl <;> rcases h2 v with rfl | rfl <;>
    simp [PauliBasis.proj, PauliBasis.obs, pauliZ, s0, s1] <;> norm_num
lemma join_prefix {n ℓ m : ℕ} (hn : ℓ + m = n) (s : Bits ℓ) (y : Bits m) :
    prefixBits ℓ (joinBits n s y) = s := by
  funext i
  have hi : i.val < n := by omega
  simp [prefixBits, joinBits, hi]
lemma suffix_join {n ℓ m : ℕ} (hn : ℓ + m = n) (s : Bits ℓ) (y : Bits m) :
    suffixBits ℓ m (joinBits n s y) = y := by
  funext i
  have hi : ℓ + i.val < n := by omega
  have h1 : ¬ (ℓ + i.val < ℓ) := by omega
  have h3 : ℓ + i.val - ℓ = i.val := by omega
  simp [suffixBits, joinBits, hi, h1, h3]
lemma join_suffix {n ℓ m : ℕ} (hn : ℓ + m = n) (s : Bits ℓ) (a : Bits n)
    (ha : prefixBits ℓ a = s) : joinBits n s (suffixBits ℓ m a) = a := by
  funext i
  unfold joinBits
  by_cases hi : i.val < ℓ
  · rw [dif_pos hi, ← ha]
    have : i.val < n := by omega
    simp [prefixBits, this]
  · rw [dif_neg hi]
    have h' : i.val - ℓ < m := by omega
    rw [dif_pos h']
    have h'' : ℓ + (i.val - ℓ) < n := by omega
    simp only [suffixBits, dif_pos h'']
    congr 1; ext; simp; omega
theorem prefix_marginal {n ℓ m : ℕ} (hn : ℓ + m = n) (θ : PauliSetting n)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (s : Bits ℓ) (hθ : ∀ j : Fin n, j.val < ℓ → θ j = PauliBasis.Z) :
    ∑ y : Bits n, (if prefixBits ℓ y = s then (1 : ℝ) else 0) * bornProb ρ θ y =
      prefixMass ℓ m ρ s := by
  set w : Fin n → ZMod 2 → ℂ := fun j c =>
    if h : j.val < ℓ then (if c = s ⟨j.val, h⟩ then 1 else 0) else 1 with hw
  have hpre : ∀ y : Bits n, prefixBits ℓ y = s ↔ ∀ j : Fin n, ∀ h : j.val < ℓ, y j = s ⟨j.val, h⟩ := by
    intro y
    constructor
    · intro hy j hj
      have := congrFun hy ⟨j.val, hj⟩
      have hjn : j.val < n := j.isLt
      simpa [prefixBits, hjn] using this
    · intro hy
      funext i
      have hin : i.val < n := by omega
      simp only [prefixBits, dif_pos hin]
      exact hy ⟨i.val, hin⟩ i.isLt
  have hprod : ∀ y : Bits n, ∏ j, w j (y j) = if prefixBits ℓ y = s then 1 else 0 := by
    intro y
    have hw' : ∀ j, w j (y j) = if (∀ h : j.val < ℓ, y j = s ⟨j.val, h⟩) then 1 else 0 := by
      intro j
      simp only [hw]
      by_cases hj : j.val < ℓ
      · rw [dif_pos hj]
        by_cases hy : y j = s ⟨j.val, hj⟩
        · rw [if_pos hy, if_pos (fun _ => hy)]
        · rw [if_neg hy, if_neg (fun h => hy (h hj))]
      · rw [dif_neg hj, if_pos (fun h => absurd h hj)]
    simp_rw [hw']
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, true_implies]
    by_cases hc : ∀ j : Fin n, ∀ h : j.val < ℓ, y j = s ⟨j.val, h⟩
    · rw [if_pos hc, if_pos ((hpre y).2 hc)]
    · rw [if_neg hc, if_neg (fun h => hc ((hpre y).1 h))]
  have hD : ∑ y : Bits n, ((if prefixBits ℓ y = s then (1 : ℝ) else 0 : ℝ) : ℂ) •
      tensorQ (fun j => (θ j).proj (y j)) =
      tensorQ (fun j => ∑ c, w j c • (θ j).proj c) := by
    rw [tensor_expand]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hprod y]; split_ifs <;> simp
  have hlhs : ∑ y : Bits n, (if prefixBits ℓ y = s then (1 : ℝ) else 0) * bornProb ρ θ y =
      (Matrix.trace (ρ * tensorQ (fun j => ∑ c, w j c • (θ j).proj c))).re := by
    rw [← hD, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  rw [hlhs]
  have hent : ∀ a b : Bits n, tensorQ (fun j => ∑ c, w j c • (θ j).proj c) a b =
      if a = b ∧ prefixBits ℓ a = s then 1 else 0 := by
    intro a b
    have hsite : ∀ j, (∑ c, w j c • (θ j).proj c) (a j) (b j) =
        if a j = b j ∧ (∀ h : j.val < ℓ, a j = s ⟨j.val, h⟩) then 1 else 0 := by
      intro j
      by_cases hj : j.val < ℓ
      · rw [hθ j hj]
        simp only [hw, dif_pos hj, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, projZ_apply]
        rw [sum_zmod2]
        rcases h2 (a j) with ha | ha <;> rcases h2 (b j) with hb | hb <;>
          rcases h2 (s ⟨j.val, hj⟩) with hs | hs <;> simp [ha, hb, hs, hj]
      · simp only [hw, dif_neg hj, one_smul]
        rw [proj_sum, Matrix.one_apply]
        simp [hj]
    simp only [tensorQ, hsite]
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, true_implies]
    by_cases hc : ∀ j, a j = b j ∧ ∀ h : j.val < ℓ, a j = s ⟨j.val, h⟩
    · rw [if_pos hc, if_pos ⟨funext fun j => (hc j).1, (hpre a).2 fun j h => (hc j).2 h⟩]
    · rw [if_neg hc, if_neg]
      rintro ⟨hab, hpa⟩
      exact hc fun j => ⟨congrFun hab j, (hpre a).1 hpa j⟩
  have htr : (Matrix.trace (ρ * tensorQ (fun j => ∑ c, w j c • (θ j).proj c))) =
      ∑ a ∈ Finset.univ.filter (fun a : Bits n => prefixBits ℓ a = s), ρ a a := by
    rw [Matrix.trace, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [hent]
    rw [Finset.sum_eq_single a]
    · by_cases ha : prefixBits ℓ a = s <;> simp [ha]
    · intro b _ hb; rw [if_neg (fun h => hb h.1)]; simp
    · simp
  rw [htr, prefixMass]
  simp only [Matrix.trace, Matrix.diag_apply, prefixBlock]
  congr 1
  symm
  refine Finset.sum_nbij' (fun y => joinBits n s y) (fun a => suffixBits ℓ m a) ?_ ?_ ?_ ?_ ?_
  · intro y _; simp [join_prefix hn]
  · intro a _; simp
  · intro y _; exact suffix_join hn s y
  · intro a ha
    have ha' : prefixBits ℓ a = s := by simpa using ha
    exact join_suffix hn s a ha'
  · intro y _; rfl
end QuantumOnePCA369.PauliPCA.BMaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n ℓ m : ℕ}, ℓ + m = n → ∀ (θ : PauliSetting n) (ρ : Matrix (Bits n) (Bits n) ℂ) (s : Bits ℓ), (∀ j : Fin n, j.val < ℓ → θ j = PauliBasis.Z) → ∑ y : Bits n, (if prefixBits ℓ y = s then (1 : ℝ) else 0) * bornProb ρ θ y = prefixMass ℓ m ρ s := by
  intro n ℓ m hn θ ρ s hθ
  exact QuantumOnePCA369.PauliPCA.BMaux.prefix_marginal hn θ ρ s hθ
