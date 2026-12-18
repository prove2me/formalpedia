-- Prove2me | solution 1 for OrderTrotter.eq68_q_trotter_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:59:45.954255+00:00
-- url     : https://prove2.me/submissions/e7fe7e4c-c19f-48db-bd43-b30a594ecd18

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments
import Theorems.hex_f5.hex_6e.Thm_OrderTrotter_eq63_grouped_evolution_tail
import Theorems.hex_19.hex_55.Thm_OrderTrotter_eq67_grouped_circuit_tail

set_option autoImplicit false

open OrderTrotter

namespace E68Aux

/-- Two-qubit embeddings on disjoint windows commute. -/
lemma embedMat_comm (n a b : ℕ) (A B : QMat 2) (ha : 1 ≤ a) (hab : a + 2 ≤ b) (hb : b ≤ n) :
    embedMat n 2 a A * embedMat n 2 b B = embedMat n 2 b B * embedMat n 2 a A := by
  classical
  ext x y
  simp only [Matrix.mul_apply, embedMat, Matrix.of_apply]
  -- the unique intermediate configurations
  set z₁ : Qubits n := fun i => if a ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < a + 2 then y i else x i with hz₁
  set z₂ : Qubits n := fun i => if b ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < b + 2 then y i else x i with hz₂
  by_cases hxy : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) →
      ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → x i = y i
  · rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
    · -- evaluate both terms
      have c1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → x i = z₁ i := by
        intro i hi
        simp only [hz₁]
        rw [if_neg (by omega)]
      have c2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → z₁ i = y i := by
        intro i hi
        simp only [hz₁]
        split_ifs with h
        · rfl
        · exact hxy i (by omega) hi
      have c3 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → x i = z₂ i := by
        intro i hi
        simp only [hz₂]
        rw [if_neg (by omega)]
      have c4 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → z₂ i = y i := by
        intro i hi
        simp only [hz₂]
        split_ifs with h
        · rfl
        · exact hxy i hi (by omega)
      rw [if_pos c1, if_pos c2, if_pos c3, if_pos c4]
      have e1 : (fun t : Fin 2 => bit z₁ (a - 1 + t)) = fun t : Fin 2 => bit y (a - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₁]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_pos (by simp; omega)]
      have e2 : (fun t : Fin 2 => bit z₁ (b - 1 + t)) = fun t : Fin 2 => bit x (b - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₁]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_neg (by simp; omega)]
      have e3 : (fun t : Fin 2 => bit z₂ (b - 1 + t)) = fun t : Fin 2 => bit y (b - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₂]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_pos (by simp; omega)]
      have e4 : (fun t : Fin 2 => bit z₂ (a - 1 + t)) = fun t : Fin 2 => bit x (a - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₂]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_neg (by simp; omega)]
      rw [e1, e2, e3, e4]
      ring
    · intro z _ hz
      by_cases h1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → x i = z i
      · by_cases h2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → z i = y i
        · exfalso
          apply hz
          funext i
          simp only [hz₂]
          split_ifs with h
          · exact h2 i (by omega)
          · exact (h1 i (by omega)).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      by_cases h1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → x i = z i
      · by_cases h2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → z i = y i
        · exfalso
          apply hz
          funext i
          simp only [hz₁]
          split_ifs with h
          · exact h2 i (by omega)
          · exact (h1 i (by omega)).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hxy
    obtain ⟨i, hia, hib, hne⟩ := hxy
    have hz : ∀ (z : Qubits n) (c d : ℕ),
        ((i : ℕ) + 1 < c ∨ c + 2 ≤ (i : ℕ) + 1) → ((i : ℕ) + 1 < d ∨ d + 2 ≤ (i : ℕ) + 1) →
        ¬ ((∀ k : Fin (n + 1), ((k : ℕ) + 1 < c ∨ c + 2 ≤ (k : ℕ) + 1) → x k = z k) ∧
          (∀ k : Fin (n + 1), ((k : ℕ) + 1 < d ∨ d + 2 ≤ (k : ℕ) + 1) → z k = y k)) := by
      intro z c d hc hd ⟨h1, h2⟩
      exact hne ((h1 i hc).trans (h2 i hd))
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro z _
      by_cases h1 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < b ∨ b + 2 ≤ (k : ℕ) + 1) → x k = z k
      · by_cases h2 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < a ∨ a + 2 ≤ (k : ℕ) + 1) → z k = y k
        · exact absurd ⟨h1, h2⟩ (hz z b a hib hia)
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro z _
      by_cases h1 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < a ∨ a + 2 ≤ (k : ℕ) + 1) → x k = z k
      · by_cases h2 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < b ∨ b + 2 ≤ (k : ℕ) + 1) → z k = y k
        · exact absurd ⟨h1, h2⟩ (hz z a b hia hib)
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

/-- Local terms on non-adjacent labels commute. -/
lemma term_comm (n : ℕ) (h : ℕ → TwoQubit) (a b : ℕ) (hab : a + 2 ≤ b) :
    Commute (term n h a) (term n h b) := by
  unfold term
  by_cases ha : 1 ≤ a ∧ a ≤ n
  · by_cases hb : 1 ≤ b ∧ b ≤ n
    · rw [if_pos ha, if_pos hb]
      unfold embed
      have := embedMat_comm n a b (h a) (h b) ha.1 hab hb.2
      show Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 a (h a)) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 b (h b)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 b (h b)) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 a (h a))
      rw [← map_mul, ← map_mul, this]
    · rw [if_neg hb]
      exact Commute.zero_right _
  · rw [if_neg ha]
    exact Commute.zero_left _

/-- Evolutions of non-adjacent local terms commute. -/
lemma evol_comm (n : ℕ) (h : ℕ → TwoQubit) (a b : ℕ) (hab : a + 2 ≤ b ∨ b + 2 ≤ a) (s t : ℝ) :
    Commute (evol (term n h a) s) (evol (term n h b) t) := by
  unfold evol
  apply Commute.exp
  apply Commute.smul_left
  apply Commute.smul_right
  rcases hab with hab | hab
  · exact term_comm n h a b hab
  · exact (term_comm n h b a hab).symm

/-- The embedding of a Hermitian matrix is Hermitian. -/
lemma embedMat_isHermitian (n m j : ℕ) (B : QMat m) (hB : B.IsHermitian) :
    (embedMat n m j B).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedMat, Matrix.of_apply]
  have hsymm : (∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → y i = x i) ↔
      (∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → x i = y i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases hc : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → x i = y i
  · rw [if_pos (hsymm.mpr hc), if_pos hc]
    have := congrFun (congrFun hB (fun t : Fin m => bit x (j - 1 + (t : ℕ))))
      (fun t : Fin m => bit y (j - 1 + (t : ℕ)))
    rw [Matrix.conjTranspose_apply] at this
    exact this
  · rw [if_neg (fun h => hc (hsymm.mp h)), if_neg hc, star_zero]

lemma term_star (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (j : ℕ) :
    star (term n h j) = term n h j := by
  unfold term
  split_ifs with hj
  · unfold embed
    rw [← map_star, Matrix.star_eq_conjTranspose, embedMat_isHermitian n 2 j (h j) (hh j hj.1 hj.2)]
  · exact (star_zero (Op n) : star (0 : Op n) = 0)

lemma Hsum_star (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (a b : ℕ) :
    star (Hsum n h a b) = Hsum n h a b := by
  unfold Hsum
  exact Finset.sum_induction _ (fun x : Op n => star x = x)
    (fun x y hx hy => (star_add x y).trans (congrArg₂ (· + ·) hx hy))
    (star_zero (Op n)) (fun j _ => term_star n h hh j)

/-- `e^{−itX} = exp(t • (−(i X)))` with a real-cast scalar. -/
lemma evol_eq {n : ℕ} (X : Op n) (t : ℝ) :
    evol X t = NormedSpace.exp ((t : ℂ) • (-(Complex.I • X))) := by
  unfold evol
  congr 1
  rw [smul_neg, smul_smul, show -(Complex.I * (t : ℂ)) = -((t : ℂ) * Complex.I) by ring, neg_smul]

lemma evol_neg_eq {n : ℕ} (X : Op n) (t : ℝ) :
    evol X (-t) = NormedSpace.exp ((t : ℂ) • (Complex.I • X)) := by
  rw [evol_eq]
  congr 1
  push_cast
  rw [neg_smul_neg]

lemma star_evol {n : ℕ} (X : Op n) (hX : star X = X) (t : ℝ) :
    star (evol X t) = evol X (-t) := by
  unfold evol
  rw [NormedSpace.star_exp, star_smul, hX]
  congr 2
  simp

lemma exp_add_comm {n : ℕ} {x y : Op n} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)

lemma exp_mul_exp_neg {n : ℕ} (Y : Op n) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • Y) * NormedSpace.exp ((t : ℂ) • (-Y)) = 1 := by
  rw [smul_neg, ← exp_add_comm ((Commute.refl Y).smul_left (t : ℂ) |>.smul_right (t : ℂ) |>.neg_right),
    add_neg_cancel, NormedSpace.exp_zero]

lemma exp_neg_mul_exp {n : ℕ} (Y : Op n) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (-Y)) * NormedSpace.exp ((t : ℂ) • Y) = 1 := by
  have := exp_mul_exp_neg (-Y) t
  rwa [neg_neg] at this

lemma exp_comm_self {n : ℕ} (Y : Op n) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • Y) * Y = Y * NormedSpace.exp ((t : ℂ) • Y) :=
  (((Commute.refl Y).smul_left (t : ℂ)).exp_left).eq




/-! ### Unitarity of the evolutions and of the product formulas -/

lemma evol_neg_mul' {n : ℕ} (X : Op n) (s : ℝ) : evol X (-s) * evol X s = 1 := by
  rw [evol_neg_eq, evol_eq]
  exact exp_mul_exp_neg _ s

lemma evol_mul_neg' {n : ℕ} (X : Op n) (s : ℝ) : evol X s * evol X (-s) = 1 := by
  rw [evol_neg_eq, evol_eq]
  exact exp_neg_mul_exp _ s

lemma evol_mem_unitary {n : ℕ} (X : Op n) (hX : star X = X) (s : ℝ) :
    evol X s ∈ unitary (Op n) := by
  rw [Unitary.mem_iff, star_evol X hX]
  exact ⟨evol_neg_mul' X s, evol_mul_neg' X s⟩

lemma U_mem {n : ℕ} (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (m : ℕ) (τ : ℝ) :
    U n h m τ ∈ unitary (Op n) :=
  evol_mem_unitary _ (Hsum_star n h hh 1 m) τ

lemma Strunc_mem {n : ℕ} (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (gs : GateList) (m : ℕ)
    (τ : ℝ) : Strunc n h gs m τ ∈ unitary (Op n) := by
  unfold Strunc prodFormula
  apply Submonoid.list_prod_mem
  intro x hx
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
  exact evol_mem_unitary _ (term_star n h hh g.1) _

/-- One step of the telescoping: `‖A_{c,k}‖ ≤ ‖A_{c,k−q}‖ + ‖C^{[L]} − F^{[L]}‖ + β_F + β_C`. -/
lemma one_step {n : ℕ} (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (gs : GateList) (τ : ℝ)
    (q L k : ℕ)
    (hF : ‖evolInc n h k q τ - evolIncSl n h k q L τ‖ ≤ betaF n h k q L τ)
    (hC : ‖circInc n h gs k q τ - circIncSl n h gs k q L τ‖ ≤ betaC n h gs k q L τ) :
    ‖accErr n h gs k τ‖ ≤ ‖accErr n h gs (k - q) τ‖ +
      (‖circIncSl n h gs k q L τ - evolIncSl n h k q L τ‖ + betaF n h k q L τ +
        betaC n h gs k q L τ) := by
  have hUm := U_mem h hh (k - q) τ
  have hSm := Strunc_mem h hh gs (k - q) τ
  have hFm : evolInc n h k q τ ∈ unitary (Op n) :=
    mul_mem (Unitary.star_mem hUm) (U_mem h hh k τ)
  have hU : U n h k τ = U n h (k - q) τ * evolInc n h k q τ := by
    unfold evolInc
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hUm, one_mul]
  have hS : Strunc n h gs k τ = Strunc n h gs (k - q) τ * circInc n h gs k q τ := by
    unfold circInc
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hSm, one_mul]
  have hsplit : accErr n h gs k τ = accErr n h gs (k - q) τ * evolInc n h k q τ +
      Strunc n h gs (k - q) τ * (evolInc n h k q τ - circInc n h gs k q τ) := by
    unfold accErr
    rw [hU, hS, sub_mul, mul_sub]
    abel
  have h1 : ‖accErr n h gs (k - q) τ * evolInc n h k q τ‖ = ‖accErr n h gs (k - q) τ‖ :=
    CStarRing.norm_mul_coe_unitary _ ⟨_, hFm⟩
  have h2 : ‖Strunc n h gs (k - q) τ * (evolInc n h k q τ - circInc n h gs k q τ)‖ =
      ‖evolInc n h k q τ - circInc n h gs k q τ‖ :=
    CStarRing.norm_coe_unitary_mul ⟨_, hSm⟩ _
  have h3 : evolInc n h k q τ - circInc n h gs k q τ =
      (evolInc n h k q τ - evolIncSl n h k q L τ) +
        (evolIncSl n h k q L τ - circIncSl n h gs k q L τ) +
          (circIncSl n h gs k q L τ - circInc n h gs k q τ) := by abel
  have h4 : ‖evolInc n h k q τ - circInc n h gs k q τ‖ ≤
      betaF n h k q L τ + ‖circIncSl n h gs k q L τ - evolIncSl n h k q L τ‖ +
        betaC n h gs k q L τ := by
    rw [h3]
    refine (norm_add₃_le).trans ?_
    have e1 : ‖circIncSl n h gs k q L τ - circInc n h gs k q τ‖ =
        ‖circInc n h gs k q τ - circIncSl n h gs k q L τ‖ := norm_sub_rev _ _
    have e2 : ‖evolIncSl n h k q L τ - circIncSl n h gs k q L τ‖ =
        ‖circIncSl n h gs k q L τ - evolIncSl n h k q L τ‖ := norm_sub_rev _ _
    linarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [h1, h2]
  linarith

end E68Aux

open E68Aux in
/-- The q-Trotter error bound, Eq. (68) (arXiv:2610.03672v1, p. 12). -/
theorem solution (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (gs : GateList) (τ : ℝ) (hτ : 0 ≤ τ) (q L : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) (hLn : L ≤ n)
    (k₀ : ℕ) (hk₀ : L - q + 1 ≤ k₀) (hk₀L : k₀ ≤ L) (hdiv : q ∣ n - k₀) :
    ‖accErr n h gs n τ‖ ≤ ‖accErr n h gs k₀ τ‖ +
      ∑ i ∈ Finset.Icc 1 ((n - k₀) / q),
        (‖circIncSl n h gs (k₀ + i * q) q L τ - evolIncSl n h (k₀ + i * q) q L τ‖ +
          betaF n h (k₀ + i * q) q L τ + betaC n h gs (k₀ + i * q) q L τ) := by
  have hm : (n - k₀) / q * q = n - k₀ := Nat.div_mul_cancel hdiv
  have key : ∀ j : ℕ, j ≤ (n - k₀) / q → ‖accErr n h gs (k₀ + j * q) τ‖ ≤ ‖accErr n h gs k₀ τ‖ +
      ∑ i ∈ Finset.Icc 1 j,
        (‖circIncSl n h gs (k₀ + i * q) q L τ - evolIncSl n h (k₀ + i * q) q L τ‖ +
          betaF n h (k₀ + i * q) q L τ + betaC n h gs (k₀ + i * q) q L τ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjq : (j + 1) * q ≤ n - k₀ := by
        calc (j + 1) * q ≤ (n - k₀) / q * q := Nat.mul_le_mul_right q hj
          _ = n - k₀ := hm
      have hkn : k₀ + (j + 1) * q ≤ n := by omega
      have hLk : L + 1 ≤ k₀ + (j + 1) * q := by
        have : q ≤ (j + 1) * q := by nlinarith
        omega
      have hprev : k₀ + (j + 1) * q - q = k₀ + j * q := by
        rw [Nat.add_mul, one_mul]; omega
      have hF : ‖evolInc n h (k₀ + (j + 1) * q) q τ - evolIncSl n h (k₀ + (j + 1) * q) q L τ‖ ≤
          betaF n h (k₀ + (j + 1) * q) q L τ := by
        have := eq63_grouped_evolution_tail n h hh q L (k₀ + (j + 1) * q) hq hqL hLk hkn τ hτ
        exact this
      have hC := (eq67_grouped_circuit_tail n h hh gs q L (k₀ + (j + 1) * q) hq hqL hLk hkn τ).2
      have hstep := one_step h hh gs τ q L (k₀ + (j + 1) * q) hF hC
      rw [hprev] at hstep
      rw [Finset.sum_Icc_succ_top (by omega)]
      have := ih (by omega)
      linarith
  have := key ((n - k₀) / q) le_rfl
  rwa [hm, show k₀ + (n - k₀) = n by omega] at this
