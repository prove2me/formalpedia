-- Prove2me | solution 1 for PairwiseRealize.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:47:47.379702+00:00
-- url     : https://prove2.me/submissions/f79948be-83ed-4271-b6a6-46dba66ef214

import Mathlib
import Definitions.hex_4e.hex_bb.Def_PairwiseRealize_PartialColoring

open PairwiseRealize PairwiseRealize.PartialColoring

lemma PCaux_zpow (y : ℝ) (hy : 0 < y) : (2:ℝ) ^ (-⌈Real.logb 2 y⌉) ≤ 1 / y := by
  rw [zpow_neg, one_div]
  apply inv_anti₀ hy
  have h1 : (2:ℝ) ^ (Real.logb 2 y) = y := Real.rpow_logb (by norm_num) (by norm_num) hy
  have h2 : (2:ℝ) ^ (Real.logb 2 y) ≤ (2:ℝ) ^ ((⌈Real.logb 2 y⌉ : ℤ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _)
  rw [Real.rpow_intCast, h1] at h2
  exact h2

lemma PCaux_eighth (c s wi P : ℝ) (hs : 0 < s) (h3 : s / 32 ≤ c) (h1 : c * wi ≤ P)
    (h2 : P ≤ s / 256) (h0 : 0 ≤ wi) : wi ≤ 1 / 8 := by
  have := mul_le_mul_of_nonneg_right h3 h0
  have h8 : wi * (s / 32) ≤ 1 / 8 * (s / 32) := by linarith
  exact le_of_mul_le_mul_right h8 (by positivity)

lemma PCaux_exp : Real.exp 1 * Real.exp 1 ≤ 15 / 2 := by
  have h7 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
  have h8 : (0:ℝ) ≤ Real.exp 1 := (Real.exp_pos _).le
  calc Real.exp 1 * Real.exp 1 ≤ 2.72 * 2.72 := mul_le_mul h7 h7 h8 (by norm_num)
    _ ≤ 15 / 2 := by norm_num

lemma PCaux_facts {m s : ℕ} (hs : 16 ≤ s) (hsm : s ≤ m) :
    1 ≤ lam m s ∧ w0 m s ≤ (s:ℝ) / (512 * m) ∧
      epsMesh m s ≤ 1 / (64 * (s : ℝ) ^ 2 * lam m s ^ 2) := by
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have hm' : (s:ℝ) ≤ m := by exact_mod_cast hsm
  have hy : (1:ℝ) < 256 * (2 * m) / s := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hlam : 1 ≤ lam m s := by
    unfold lam
    have h1 : (1:ℤ) ≤ P0 m s := by
      unfold P0
      exact Int.one_le_ceil_iff.mpr (Real.logb_pos (by norm_num) hy)
    have h2 : (1:ℤ) ≤ ⌈Real.sqrt (P0 m s)⌉ := by
      apply Int.one_le_ceil_iff.mpr
      apply Real.sqrt_pos.mpr
      exact_mod_cast h1
    exact_mod_cast h2
  refine ⟨hlam, ?_, ?_⟩
  · unfold w0 P0
    refine (PCaux_zpow _ (by linarith)).trans (le_of_eq ?_)
    field_simp; ring
  · unfold epsMesh
    exact PCaux_zpow _ (by positivity)

lemma PCaux_normal {m s : ℕ} (hs : 16 ≤ s) (A : Fin m → Fin s → Bool) (i : Fin m × Bool)
    (j : Fin s) : |normal A i j| ≤ 1 ∧ (normal A i j) ^ 2 ≤ 1 / (s:ℝ) := by
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have hc0 : Real.sqrt s ≤ (⌈Real.sqrt s⌉₊ : ℝ) := Nat.le_ceil _
  have hsq : (s:ℝ) ≤ (⌈Real.sqrt s⌉₊ : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ s by linarith)
    nlinarith [Real.sqrt_nonneg (s:ℝ)]
  have key : (normal A i j) ^ 2 ≤ 1 / (⌈Real.sqrt s⌉₊ : ℝ) ^ 2 := by
    unfold normal rowNormal entry
    have hpos : (0:ℝ) < (⌈Real.sqrt s⌉₊ : ℝ) ^ 2 := by linarith
    rcases Bool.eq_false_or_eq_true i.2 with h | h <;>
      rcases Bool.eq_false_or_eq_true (A i.1 j) with h' | h' <;>
      simp [h, h']
  have h2 : (normal A i j) ^ 2 ≤ 1 / (s:ℝ) :=
    key.trans (one_div_le_one_div_of_le (by linarith) hsq)
  refine ⟨?_, h2⟩
  have : (normal A i j) ^ 2 ≤ 1 := h2.trans (by rw [div_le_one (by linarith)]; linarith)
  exact (sq_le_one_iff_abs_le_one _).mp this

set_option maxHeartbeats 2000000 in
lemma PCaux_step {m s : ℕ} (hs : 16 ≤ s) (hsm : s ≤ m) (A : Fin m → Fin s → Bool)
    (x x' : Fin s → ℝ) (w w' : Fin m × Bool → ℝ)
    (h : ValidStep A x w x' w') (hw : ∀ i, 0 ≤ w i) (hΦ : Phi w ≤ s / 256) (hlt : ∀ i, w i < 1) :
    (∀ i, 0 ≤ w' i) ∧ Phi w' ≤ Phi w ∧ (∀ i, w' i < 1) := by
  obtain ⟨_, ⟨z, α, hfr, hzx, hzg, htop, hz1, hz2, hquad, hα, hx'⟩, hw'⟩ := h
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have hspos : (0:ℝ) < s := by linarith
  obtain ⟨hlam1, hw0, hε⟩ := PCaux_facts hs hsm
  have hΔ : Delta m s = 1 / lam m s := rfl
  obtain ⟨⟨⟨hα0, hα1⟩, _⟩, _⟩ := hα
  have hεpos : 0 < epsMesh m s := by unfold epsMesh; positivity
  generalize epsMesh m s = ε at *
  generalize lam m s = lm at *
  generalize Delta m s = Δ at *
  subst hΔ
  have hlm0 : 0 < lm := by linarith
  set r : Fin s → ℝ := fun j => x' j - (x j + 1 / lm * α * z j) with hr
  have hrle : ∀ j, |r j| ≤ ε / 2 := by
    intro j
    by_cases hj : |x j + 1 / lm * α * z j| = 1
    · simp only [hr, (hx' j).1 hj, sub_self, abs_zero]; positivity
    · obtain ⟨_, hk⟩ := (hx' j).2 hj
      have hrj : r j = x' j - (x j + 1 / lm * α * z j) := rfl
      rw [hrj]
      generalize x j + 1 / lm * α * z j = y at *
      refine (hk (round (y / ε))).trans ?_
      have h2 := abs_sub_round (y / ε)
      have h3 : (round (y / ε) : ℝ) * ε - y = -((y / ε - round (y / ε)) * ε) := by
        field_simp; ring
      rw [h3, abs_neg, abs_mul, abs_of_pos hεpos]
      nlinarith
  have hdec : x' - x = (1 / lm * α) • z + r := by
    funext j; simp [hr]; ring
  -- kappa
  set κ : ℝ := 1 / (128 * s) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2048 := by
    rw [hκ]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have hεs : lm * (s * (ε / 2)) ≤ κ := by
    rw [hκ, le_div_iff₀ (by positivity)]
    have h1 : ε * (64 * (s:ℝ) ^ 2 * lm ^ 2) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hε
    have h2 : 64 * (s:ℝ) ^ 2 * lm * ε ≤ 64 * (s:ℝ) ^ 2 * lm ^ 2 * ε := by
      have : lm ≤ lm ^ 2 := by nlinarith
      have h64 : (0:ℝ) ≤ 64 * (s:ℝ) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h64, mul_nonneg h64 hεpos.le,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h64) hεpos.le]
    nlinarith
  have hvr : ∀ i, |normal A i ⬝ᵥ r| ≤ s * (ε / 2) := by
    intro i
    unfold dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ (Finset.univ : Finset (Fin s)), |normal A i j * r j| ≤ ε / 2 := by
      intro j _
      rw [abs_mul]
      have h1 := (PCaux_normal hs A i j).1
      have h2 := hrle j
      nlinarith [abs_nonneg (normal A i j), abs_nonneg (r j)]
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have hzz : z ⬝ᵥ z ≤ 1 := by
    have h0 : 0 ≤ z ⬝ᵥ z := by
      unfold dotProduct; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (z ⬝ᵥ z)]
  have hvz : ∀ i, |normal A i ⬝ᵥ z| ≤ 1 := by
    intro i
    apply (sq_le_one_iff_abs_le_one _).mp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s)) (normal A i) z
    have h1 : ∑ j, (normal A i j) ^ 2 ≤ 1 := by
      refine (Finset.sum_le_sum fun j _ => (PCaux_normal hs A i j).2).trans ?_
      simp; rw [mul_inv_cancel₀ hspos.ne']
    have h2 : ∑ j, (z j) ^ 2 = z ⬝ᵥ z := by
      unfold dotProduct; exact Finset.sum_congr rfl fun j _ => sq _
    have h3 : 0 ≤ ∑ j, (normal A i j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h4 : 0 ≤ z ⬝ᵥ z := h2 ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
    calc (normal A i ⬝ᵥ z) ^ 2 ≤ (∑ j, (normal A i j) ^ 2) * ∑ j, (z j) ^ 2 := hcs
      _ ≤ 1 * 1 := by rw [h2]; exact mul_le_mul h1 hzz h4 (by norm_num)
      _ = 1 := by norm_num
  -- exponent
  have hexpo : ∀ i, lm * (normal A i ⬝ᵥ (x' - x)) ≤ α * (normal A i ⬝ᵥ z) + κ := by
    intro i
    rw [hdec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 := hvr i
    have h2 : lm * (normal A i ⬝ᵥ r) ≤ κ := by
      have : normal A i ⬝ᵥ r ≤ s * (ε / 2) := (le_abs_self _).trans h1
      exact (mul_le_mul_of_nonneg_left this hlm0.le).trans hεs
    have h3 : lm * (1 / lm * α * (normal A i ⬝ᵥ z)) = α * (normal A i ⬝ᵥ z) := by
      field_simp
    rw [mul_add, h3]; linarith
  have hexpκ : Real.exp κ ≤ 1 + 2 * κ := by
    have := Real.abs_exp_sub_one_sub_id_le (x := κ) (by rw [abs_of_pos hκ0]; linarith)
    have := (abs_le.mp this).2
    nlinarith
  have hE : ∀ i, Real.exp (lm * (normal A i ⬝ᵥ (x' - x))) ≤
      (1 + α * (normal A i ⬝ᵥ z) + (α * (normal A i ⬝ᵥ z)) ^ 2) * (1 + 2 * κ) := by
    intro i
    have ht : |α * (normal A i ⬝ᵥ z)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hα0]
      nlinarith [hvz i, abs_nonneg (normal A i ⬝ᵥ z)]
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
    have h2 : Real.exp (α * (normal A i ⬝ᵥ z)) ≤
        1 + α * (normal A i ⬝ᵥ z) + (α * (normal A i ⬝ᵥ z)) ^ 2 := by linarith
    calc Real.exp (lm * (normal A i ⬝ᵥ (x' - x)))
        ≤ Real.exp (α * (normal A i ⬝ᵥ z) + κ) := Real.exp_le_exp.mpr (hexpo i)
      _ = Real.exp (α * (normal A i ⬝ᵥ z)) * Real.exp κ := Real.exp_add _ _
      _ ≤ _ := mul_le_mul h2 hexpκ (Real.exp_pos _).le ((Real.exp_pos _).le.trans h2)
  have hρ : rho s = 1 - 8 / (s:ℝ) := rfl
  generalize rho s = ρ at *
  have hu : (8:ℝ) / s ≤ 1 / 2 := by rw [div_le_iff₀ hspos]; linarith
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ ≤ 1 := by rw [hρ]; have : (0:ℝ) ≤ 8 / s := by positivity
                         linarith
  have hK : ρ * (1 + 2 * κ) * (1 + 4 / s) ≤ 1 := by
    have e1 : (8:ℝ) / s = 8 * (1 / s) := by ring
    have e2 : (4:ℝ) / s = 4 * (1 / s) := by ring
    have e3 : κ = (1 / s) / 128 := by rw [hκ]; field_simp
    have hu0 : (0:ℝ) < 1 / s := by positivity
    have hu1 : (1:ℝ) / s ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hs'
    rw [hρ, e1, e2, e3]
    generalize (1:ℝ) / s = u at *
    nlinarith [mul_pos hu0 hu0, mul_pos (mul_pos hu0 hu0) hu0]
  have hK' : ρ * (1 + 2 * κ) ≤ 1 := by
    have : (0:ℝ) ≤ 4 / s := by positivity
    have h0 : 0 ≤ ρ * (1 + 2 * κ) := by positivity
    nlinarith
  have hnn : ∀ i, 0 ≤ w' i := by
    intro i
    refine le_trans ?_ (hw' i).1
    have : 0 ≤ 1 - eta s := by
      unfold eta
      have : 1 / (64 * (s:ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    exact mul_nonneg this (mul_nonneg (mul_nonneg (hw i) hρ0.le) (Real.exp_pos _).le)
  have hΦ0 : 0 ≤ Phi w := Finset.sum_nonneg fun i _ => hw i
  refine ⟨hnn, ?_, ?_⟩
  · -- potential
    have hgrad : ∑ i, w i * (normal A i ⬝ᵥ z) = 0 := by
      rw [← hzg]; unfold grad
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have hq0 : 0 ≤ quad A w z := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    have hsum : ∑ i, w i * (1 + α * (normal A i ⬝ᵥ z) + (α * (normal A i ⬝ᵥ z)) ^ 2) =
        Phi w + α * 0 + α ^ 2 * quad A w z := by
      rw [← hgrad]; unfold Phi quad
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    calc Phi w' = ∑ i, w' i := rfl
      _ ≤ ∑ i, w i * ρ * ((1 + α * (normal A i ⬝ᵥ z) + (α * (normal A i ⬝ᵥ z)) ^ 2) *
            (1 + 2 * κ)) := by
          refine Finset.sum_le_sum fun i _ => (hw' i).2.trans ?_
          exact mul_le_mul_of_nonneg_left (hE i) (mul_nonneg (hw i) hρ0.le)
      _ = ρ * (1 + 2 * κ) * ∑ i, w i * (1 + α * (normal A i ⬝ᵥ z) +
            (α * (normal A i ⬝ᵥ z)) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = ρ * (1 + 2 * κ) * (Phi w + α ^ 2 * quad A w z) := by rw [hsum]; ring
      _ ≤ ρ * (1 + 2 * κ) * (Phi w + 4 * Phi w / s) := by
          have ha2 : α ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
          have h1 : α ^ 2 * quad A w z ≤ quad A w z := mul_le_of_le_one_left hq0 ha2
          have h0 : 0 ≤ ρ * (1 + 2 * κ) := mul_nonneg hρ0.le (by linarith)
          have h2 : Phi w + α ^ 2 * quad A w z ≤ Phi w + 4 * Phi w / s :=
            by linarith [h1.trans hquad]
          exact mul_le_mul_of_nonneg_left h2 h0
      _ = (ρ * (1 + 2 * κ) * (1 + 4 / s)) * Phi w := by ring
      _ ≤ 1 * Phi w := mul_le_mul_of_nonneg_right hK hΦ0
      _ = Phi w := one_mul _
  · intro i
    by_cases hi : i ∈ topSet s w
    · have h0 := htop i hi
      have h1 := hE i
      rw [h0] at h1
      have h2 : w' i ≤ w i * ρ * (1 + 2 * κ) := by
        refine (hw' i).2.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i) hρ0.le)
        refine h1.trans (le_of_eq ?_); ring
      have h3 : w i * ρ * (1 + 2 * κ) ≤ w i := by
        have := mul_le_mul_of_nonneg_left hK' (hw i)
        linarith
      linarith [hlt i]
    · -- w i ≤ 1/8
      have hcard : s / 16 ≤ (Finset.univ.filter fun j =>
          w i < w j ∨ (w j = w i ∧ idx j < idx i)).card := by
        unfold topSet at hi
        simpa using hi
      set S := Finset.univ.filter fun j => w i < w j ∨ (w j = w i ∧ idx j < idx i) with hS
      have h1 : (S.card : ℝ) * w i ≤ ∑ j ∈ S, w j := by
        rw [← nsmul_eq_mul]
        apply Finset.card_nsmul_le_sum
        intro j hj
        rw [hS, Finset.mem_filter] at hj
        rcases hj.2 with h | h
        · exact h.le
        · exact h.1.ge
      have h2 : ∑ j ∈ S, w j ≤ Phi w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hw j
      have h3 : (s:ℝ) / 32 ≤ S.card := by
        have ha : (s:ℝ) / 32 ≤ ((s / 16 : ℕ) : ℝ) := by
          have : s ≤ 32 * (s / 16) := by omega
          have : (s:ℝ) ≤ 32 * ((s / 16 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        exact ha.trans (by exact_mod_cast hcard)
      have h4 : w i ≤ 1 / 8 :=
        PCaux_eighth _ _ _ _ hspos h3 (h1.trans h2) hΦ (hw i)
      have h5 : Real.exp (lm * (normal A i ⬝ᵥ (x' - x))) ≤ (15 / 2) := by
        have ht : α * (normal A i ⬝ᵥ z) ≤ 1 := by
          have := (le_abs_self _).trans (hvz i)
          nlinarith
        have h6 : Real.exp (lm * (normal A i ⬝ᵥ (x' - x))) ≤ Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          have h9 : lm * (normal A i ⬝ᵥ (x' - x)) ≤ 1 + 1 := by linarith [hexpo i]
          exact Real.exp_le_exp.mpr h9
        exact h6.trans PCaux_exp
      have h6 : w' i ≤ 1 / 8 * 1 * (15 / 2) := by
        refine (hw' i).2.trans ?_
        exact mul_le_mul (mul_le_mul h4 hρ1 hρ0.le (by norm_num)) h5 (Real.exp_pos _).le
          (by norm_num)
      have h7 : (1:ℝ) / 8 * 1 * (15 / 2) < 1 := by norm_num
      exact lt_of_le_of_lt h6 h7

theorem solution (m s : ℕ) (hs : 16 ≤ s) (hsm : s ≤ m) (A : Fin m → Fin s → Bool) (T : ℕ)
    (x : Fin (T + 1) → Fin s → ℝ) (w : Fin (T + 1) → Fin m × Bool → ℝ) (hrun : IsRun A T x w) :
    (∀ t : Fin T, Phi (w t.succ) ≤ Phi (w t.castSucc)) ∧ ∀ t i, w t i < 1 := by
  obtain ⟨_, hw0, hstep⟩ := hrun
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have hm' : (s:ℝ) ≤ m := by exact_mod_cast hsm
  obtain ⟨_, hw0le, _⟩ := PCaux_facts hs hsm
  have hmpos : (0:ℝ) < m := by linarith
  have inv : ∀ (t : ℕ) (ht : t < T + 1),
      (∀ i, 0 ≤ w ⟨t, ht⟩ i) ∧ Phi (w ⟨t, ht⟩) ≤ s / 256 ∧ ∀ i, w ⟨t, ht⟩ i < 1 := by
    intro t
    induction t with
    | zero =>
      intro ht
      have e : (⟨0, ht⟩ : Fin (T + 1)) = 0 := rfl
      rw [e]
      have hpos : 0 < w0 m s := by unfold w0; positivity
      refine ⟨fun i => by rw [hw0]; exact hpos.le, ?_, fun i => ?_⟩
      · unfold Phi
        simp only [hw0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast
        have : (m:ℝ) * 2 * w0 m s ≤ m * 2 * ((s:ℝ) / (512 * m)) :=
          mul_le_mul_of_nonneg_left hw0le (by positivity)
        refine this.trans (le_of_eq ?_)
        field_simp; ring
      · rw [hw0]
        refine lt_of_le_of_lt hw0le ?_
        rw [div_lt_one (by positivity)]; linarith
    | succ t ih =>
      intro ht
      have ht' : t < T := by omega
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hst := hstep ⟨t, ht'⟩
      obtain ⟨a, b, c⟩ := PCaux_step hs hsm A _ _ _ _ hst h1 h2 h3
      exact ⟨a, b.trans h2, c⟩
  refine ⟨fun t => ?_, fun t i => (inv t.1 t.2).2.2 i⟩
  obtain ⟨h1, h2, h3⟩ := inv t.1 (by omega)
  exact (PCaux_step hs hsm A _ _ _ _ (hstep t) h1 h2 h3).2.1
