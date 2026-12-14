-- Prove2me | solution 1 for ClonableQMASep.Main.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:31:17.47708+00:00
-- url     : https://prove2.me/submissions/96cdd57b-5273-4916-9837-9003580c7864

import Definitions.hex_f5.hex_b1.Def_ClonableQMASep_Main_Hash

set_option autoImplicit false

open ClonableQMASep.Main

namespace P2M_3d30c867

section
variable {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]

lemma sum_prod_prod (φ : Fin n → A → Bool → ℝ) :
    ∑ H : HashFam n A, ∏ i, ∏ x, φ i x (H i x) = ∏ i, ∏ x, ∑ b, φ i x b := by
  have h1 : ∀ i, ∏ x, ∑ b, φ i x b = ∑ h : A → Bool, ∏ x, φ i x (h x) := fun i =>
    Fintype.prod_sum (fun x b => φ i x b)
  rw [Finset.prod_congr rfl (fun i _ => h1 i)]
  rw [Fintype.prod_sum (fun i (h : A → Bool) => ∏ x, φ i x (h x))]

lemma biasWeight_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : HashFam n A) :
    0 ≤ biasWeight p H := by
  unfold biasWeight
  apply Finset.prod_nonneg; intro i _
  apply Finset.prod_nonneg; intro x _
  split_ifs <;> linarith

lemma sum_biasWeight (p : ℝ) : ∑ H : HashFam n A, biasWeight p H = 1 := by
  unfold biasWeight
  rw [sum_prod_prod (fun i x b => if b then p else 1 - p)]
  simp

lemma biasExp_mono (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f g : HashFam n A → ℝ)
    (hfg : ∀ H, f H ≤ g H) : biasExp p f ≤ biasExp p g := by
  unfold biasExp
  exact Finset.sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left (hfg H) (biasWeight_nonneg p hp0 hp1 H)

lemma key (C : Set (Fin n → A)) (L : ℕ) (hdiv : Diverse C L) (p : ℝ) (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) (T : Fin L → (Fin n → Bool) × (Fin n → A)) (K : ℝ)
    (g : HashFam n A → ℝ) (hg0 : ∀ H, 0 ≤ g H) (hg1 : ∀ H, g H ≤ K)
    (hgV : ∀ H, ¬ Valid C H T → g H = 0) :
    ∑ H : HashFam n A, biasWeight p H * g H ≤ K * (1 - p) ^ ((n : ℝ) * L / 2) := by
  have hK : 0 ≤ K := le_trans (hg0 (fun _ _ => false)) (hg1 _)
  have hp1 : p ≤ 1 := by linarith
  have hB : 0 ≤ (1 - p) ^ ((n : ℝ) * L / 2) := Real.rpow_nonneg (by linarith) _
  by_cases hex : ∃ H0, Valid C H0 T
  · obtain ⟨H0, hT, hC⟩ := hex
    classical
    let c : Fin L → Fin n → A := fun j => (T j).2
    have hcinj : Function.Injective c := by
      intro j k hjk
      apply hT
      have h1 : hashWord H0 (T j).2 = (T j).1 := (hC j).2
      have h2 : hashWord H0 (T k).2 = (T k).1 := (hC k).2
      have hjk' : (T j).2 = (T k).2 := hjk
      refine Prod.ext ?_ hjk'
      rw [← h1, ← h2, hjk']
    have hcC : ∀ j, c j ∈ C := fun j => (hC j).1
    have hd := hdiv c hcinj hcC
    let S : Fin n → Finset A := fun i => Finset.univ.image (fun j => c j i)
    let φ : Fin n → A → Bool → ℝ := fun _ _ b => if b then p else 1 - p
    let ψ : Fin n → A → Bool → ℝ := fun i x b =>
      if x ∈ S i then (if b = H0 i x then 1 else 0) else 1
    have hψ0 : ∀ i x b, 0 ≤ ψ i x b := by
      intro i x b; simp only [ψ]; split_ifs <;> norm_num
    have hφ0 : ∀ i x b, 0 ≤ φ i x b := by
      intro i x b; simp only [φ]; split_ifs <;> linarith
    have hpt : ∀ H, g H ≤ K * ∏ i, ∏ x, ψ i x (H i x) := by
      intro H
      by_cases hV : Valid C H T
      · have : ∏ i, ∏ x, ψ i x (H i x) = 1 := by
          apply Finset.prod_eq_one; intro i _
          apply Finset.prod_eq_one; intro x _
          simp only [ψ]
          split_ifs with hx hb
          · rfl
          · exfalso; apply hb
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            have e1 : hashWord H (T j).2 = (T j).1 := (hV.2 j).2
            have e2 : hashWord H0 (T j).2 = (T j).1 := (hC j).2
            have e1' := congrFun e1 i
            have e2' := congrFun e2 i
            simp only [hashWord] at e1' e2'
            simp only [c]
            rw [e1', e2']
          · rfl
        rw [this, mul_one]; exact hg1 H
      · rw [hgV H hV]
        exact mul_nonneg hK
          (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ => hψ0 i x _)
    have hw : ∀ H : HashFam n A, biasWeight p H = ∏ i, ∏ x, φ i x (H i x) := fun H => rfl
    calc ∑ H : HashFam n A, biasWeight p H * g H
        ≤ ∑ H : HashFam n A, biasWeight p H * (K * ∏ i, ∏ x, ψ i x (H i x)) :=
          Finset.sum_le_sum fun H _ =>
            mul_le_mul_of_nonneg_left (hpt H) (biasWeight_nonneg p hp0.le hp1 H)
      _ = K * ∑ H : HashFam n A, ∏ i, ∏ x, (φ i x (H i x) * ψ i x (H i x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun H _ => ?_
          rw [hw H, ← mul_assoc, mul_comm _ K, mul_assoc]
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_mul_distrib]
      _ = K * ∏ i, ∏ x, ∑ b, φ i x b * ψ i x b := by
          rw [sum_prod_prod (fun i x b => φ i x b * ψ i x b)]
      _ ≤ K * ∏ i, ∏ x, (if x ∈ S i then (1 - p) else 1) := by
          apply mul_le_mul_of_nonneg_left _ hK
          apply Finset.prod_le_prod
          · intro i _; apply Finset.prod_nonneg; intro x _
            apply Finset.sum_nonneg; intro b _
            exact mul_nonneg (hφ0 i x b) (hψ0 i x b)
          · intro i _
            apply Finset.prod_le_prod
            · intro x _; apply Finset.sum_nonneg; intro b _
              exact mul_nonneg (hφ0 i x b) (hψ0 i x b)
            · intro x _
              simp only [φ, ψ]
              split_ifs with hx
              · rw [Fintype.sum_bool]; cases H0 i x <;> simp <;> linarith
              · rw [Fintype.sum_bool]; simp
      _ = K * (1 - p) ^ (∑ i, (S i).card) := by
          congr 1
          rw [← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fintype.prod_ite_mem, Finset.prod_const]
      _ ≤ K * (1 - p) ^ ((n : ℝ) * L / 2) := by
          apply mul_le_mul_of_nonneg_left _ hK
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith)
          push_cast
          exact hd
  · push Not at hex
    have : ∀ H, g H = 0 := fun H => hgV H (hex H)
    simp only [this, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg hK hB

end

end P2M_3d30c867

open P2M_3d30c867 in
theorem solution {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] (C : Set (Fin n → A))
    (L t : ℕ) (hL : 1 ≤ L) (hdiv : Diverse C L) (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (G : (Fin t → Bool) → (Fin L → (Fin n → Bool) × (Fin n → A)) → ℝ) (hG : IsGuesser G) :
    biasExp p (fun H => Finset.univ.sup' Finset.univ_nonempty
        (fun w => guessProb G w (Valid C H))) ≤
      min 1 ((2 : ℝ) ^ t * (1 - p) ^ ((n : ℝ) * L / 2)) ∧
    (∀ wH : HashFam n A → (Fin t → Bool),
      biasExp p (fun H => guessProb G (wH H) (Valid C H)) ≤
        min 1 ((2 : ℝ) ^ t * (1 - p) ^ ((n : ℝ) * L / 2))) ∧
    (∀ lam : ℕ, lam ^ 5 ≤ n → p = ((lam : ℝ) ^ 4)⁻¹ →
      biasExp p (fun H => Finset.univ.sup' Finset.univ_nonempty
          (fun w => guessProb G w (Valid C H))) ≤
        min 1 ((2 : ℝ) ^ t * (1 - ((lam : ℝ) ^ 4)⁻¹) ^ ((lam : ℝ) ^ 5 * L / 2))) := by
  have hp1 : p ≤ 1 := by linarith
  have hB : 0 ≤ (1 - p) ^ ((n : ℝ) * L / 2) := Real.rpow_nonneg (by linarith) _
  have gp_nonneg : ∀ w H, 0 ≤ guessProb G w (Valid C H) := by
    intro w H
    unfold guessProb
    apply Finset.sum_nonneg; intro o _
    split_ifs
    · exact (hG w).1 o
    · exact le_rfl
  have gp_le_one : ∀ w H, guessProb G w (Valid C H) ≤ 1 := by
    intro w H
    refine le_trans ?_ (hG w).2
    unfold guessProb
    apply Finset.sum_le_sum; intro o _
    split_ifs
    · exact le_rfl
    · exact (hG w).1 o
  have hone : ∀ w, biasExp p (fun H => guessProb G w (Valid C H)) ≤
      (1 - p) ^ ((n : ℝ) * L / 2) := by
    intro w
    unfold biasExp guessProb
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ o, G w o * (1 - p) ^ ((n : ℝ) * L / 2) := by
          apply Finset.sum_le_sum; intro o _
          apply key C L hdiv p hp0 hp o (G w o)
          · intro H; split_ifs
            · exact (hG w).1 o
            · exact le_rfl
          · intro H; split_ifs
            · exact le_rfl
            · exact (hG w).1 o
          · intro H hV; rw [if_neg hV]
      _ = (∑ o, G w o) * (1 - p) ^ ((n : ℝ) * L / 2) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 - p) ^ ((n : ℝ) * L / 2) := mul_le_mul_of_nonneg_right (hG w).2 hB
      _ = (1 - p) ^ ((n : ℝ) * L / 2) := one_mul _
  have hmain : biasExp p (fun H => Finset.univ.sup' Finset.univ_nonempty
        (fun w => guessProb G w (Valid C H))) ≤
      min 1 ((2 : ℝ) ^ t * (1 - p) ^ ((n : ℝ) * L / 2)) := by
    apply le_min
    · calc _ ≤ biasExp p (fun _ => (1 : ℝ)) :=
            biasExp_mono p hp0.le hp1 _ _
              (fun H => Finset.sup'_le _ _ fun w _ => gp_le_one w H)
        _ = 1 := by unfold biasExp; simp [sum_biasWeight]
    · calc _ ≤ biasExp p (fun H => ∑ w, guessProb G w (Valid C H)) :=
            biasExp_mono p hp0.le hp1 _ _ (fun H => Finset.sup'_le _ _ fun w _ =>
              Finset.single_le_sum (fun w _ => gp_nonneg w H) (Finset.mem_univ w))
        _ = ∑ w, biasExp p (fun H => guessProb G w (Valid C H)) := by
            unfold biasExp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ ≤ ∑ _w : Fin t → Bool, (1 - p) ^ ((n : ℝ) * L / 2) :=
            Finset.sum_le_sum fun w _ => hone w
        _ = (2 : ℝ) ^ t * (1 - p) ^ ((n : ℝ) * L / 2) := by simp
  refine ⟨hmain, ?_, ?_⟩
  · intro wH
    exact le_trans (biasExp_mono p hp0.le hp1 _ _ fun H =>
      Finset.le_sup' (fun w => guessProb G w (Valid C H)) (Finset.mem_univ (wH H))) hmain
  · intro lam hlam hplam
    refine le_trans hmain ?_
    apply min_le_min_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← hplam]
    apply Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith)
    have h5 : ((lam : ℝ) ^ 5) ≤ n := by exact_mod_cast hlam
    have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have := mul_le_mul_of_nonneg_right h5 hL'
    linarith
