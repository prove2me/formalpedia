-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.base_tester
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:55:13.940926+00:00
-- url     : https://prove2.me/submissions/f80abf40-34a4-42ca-bf2f-46bd2eb5787e

import Theorems.hex_26.hex_f3.Thm_PauliMixedness_Randomized_Aux_protocol_combine
import Theorems.hex_88.hex_3e.Thm_PauliMixedness_Randomized_Aux_atomic_protocol
import Theorems.hex_d3.hex_05.Thm_PauliMixedness_Randomized_Aux_accept_prob_bounds
import Theorems.hex_b8.hex_70.Thm_PauliMixedness_Randomized_Aux_good_level
import Theorems.hex_3a.hex_56.Thm_PauliMixedness_Randomized_Aux_outcome_facts
import Theorems.hex_f3.hex_af.Thm_PauliMixedness_Randomized_correlation_concentrated_uniformity_testing
open PauliMixedness.Randomized
namespace PMAux.BT
lemma prod_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ t ∈ s, 0 ≤ f t) (h1 : ∀ t ∈ s, f t ≤ 1) :
    1 - ∑ t ∈ s, (1 - f t) ≤ ∏ t ∈ s, f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun t ht => h0 t (Finset.mem_insert_of_mem ht))
      (fun t ht => h1 t (Finset.mem_insert_of_mem ht))
    have hfa0 := h0 a (Finset.mem_insert_self a s)
    have hfa1 := h1 a (Finset.mem_insert_self a s)
    have hS : 0 ≤ ∑ t ∈ s, (1 - f t) :=
      Finset.sum_nonneg (fun t ht => by linarith [h1 t (Finset.mem_insert_of_mem ht)])
    nlinarith [mul_le_mul_of_nonneg_left ih' hfa0, mul_nonneg (sub_nonneg.2 hfa1) hS]
lemma and_combine {N K : ℕ} (n : Fin K → ℕ) (A : (r : Fin K) → PauliProtocol N (n r)) :
    ∃ B : PauliProtocol N (∑ r, n r), ∀ ρ : Operator N,
      (∀ P : Setting N, ∑ x, outcomeMass ρ P x = 1) →
      acceptProbability B ρ = ∏ r, acceptProbability (A r) ρ := by
  obtain ⟨B, hB⟩ := PauliMixedness.Randomized.Aux.protocol_combine n A
    (fun c => ⟨if ∀ r, c r = true then 1 else 0, by split_ifs <;> norm_num,
      by split_ifs <;> norm_num⟩)
  refine ⟨B, fun ρ hρ => ?_⟩
  rw [hB ρ hρ]
  rw [Fintype.sum_eq_single (fun _ => true)]
  · simp
  · intro c hc
    have : ¬ ∀ r, c r = true := fun h => hc (funext h)
    simp [this]
lemma yes_nonneg {N : ℕ} (p : PMF (Cube N)) (k : ℕ) (Δ β δ : ℝ) :
    0 ≤ krawtYesProbability p k Δ β δ := by
  unfold krawtYesProbability
  apply Finset.sum_nonneg; intro z _
  apply mul_nonneg
  · apply Finset.prod_nonneg; intro r _
    apply mul_nonneg <;> apply Finset.prod_nonneg <;> intro _ _ <;> exact ENNReal.toReal_nonneg
  · unfold krawtDecision; split_ifs <;> norm_num
def Jl (N i : ℕ) : ℕ := 4 * N * 3 ^ i
noncomputable def dl (N i : ℕ) : ℝ := 1 / (8 * (N : ℝ) ^ 2 * (Jl N i : ℝ))
noncomputable def bt (N i w : ℕ) : ℝ := (3 : ℝ) ^ i / (9 * (N : ℝ) * 3 ^ w)
def Adm (N i w : ℕ) : Prop := (3 : ℝ) ^ i ≤ 9 * (N : ℝ) * 3 ^ w
open Classical in
noncomputable def Jn (N : ℕ) (i w : Fin N) : ℕ := if Adm N (i.val + 1) (w.val + 1) then Jl N (i.val + 1) else 0
noncomputable def ks (N : ℕ) (ε : ℝ) (i w : Fin N) : ℕ :=
  krawtSamples N (w.val + 1) (ε ^ 2 / 4) (bt N (i.val + 1) (w.val + 1)) (dl N (i.val + 1))
lemma Jl_pos (N i : ℕ) (hN : 1 ≤ N) : (0 : ℝ) < Jl N i := by
  unfold Jl; push_cast; have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  positivity
lemma Jl_dl (N i : ℕ) (hN : 1 ≤ N) : (Jl N i : ℝ) * dl N i = 1 / (8 * (N : ℝ) ^ 2) := by
  have := Jl_pos N i hN
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold dl; field_simp
lemma dl_pos (N i : ℕ) (hN : 1 ≤ N) : 0 < dl N i := by
  have := Jl_pos N i hN
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold dl; positivity
lemma dl_le (N i : ℕ) (hN : 1 ≤ N) : dl N i ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ Jl N i := by
    unfold Jl; have : 1 ≤ 4 * N * 3 ^ i := by have := Nat.one_le_pow i 3 (by norm_num); nlinarith
    exact_mod_cast this
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold dl
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
lemma bt_pos (N i w : ℕ) (hN : 1 ≤ N) : 0 < bt N i w := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold bt; positivity
lemma bt_le (N i w : ℕ) (hN : 1 ≤ N) (h : Adm N i w) : bt N i w ≤ 1 := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold bt; rw [div_le_one (by positivity)]; exact h
lemma sqrt_choose_le (N w : ℕ) (hw : w ≤ N) :
    Real.sqrt (N.choose w : ℝ) * 3 ^ w ≤ Real.sqrt 10 ^ N := by
  have hc : N.choose w * 9 ^ w ≤ 10 ^ N := by
    have := Finset.single_le_sum (f := fun m => 9 ^ m * 1 ^ (N - m) * Nat.cast (R := ℕ) (N.choose m))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : w < N + 1))
    rw [← add_pow] at this
    simp only [one_pow, mul_one, Nat.cast_id] at this
    norm_num at this
    linarith [mul_comm (N.choose w) (9 ^ w)]
  have hc' : (N.choose w : ℝ) * 9 ^ w ≤ 10 ^ N := by exact_mod_cast hc
  have h0 : 0 ≤ Real.sqrt (N.choose w : ℝ) * 3 ^ w := by positivity
  have h1 : 0 ≤ Real.sqrt 10 ^ N := by positivity
  refine (pow_le_pow_iff_left₀ h0 h1 two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm w 2, mul_comm N 2,
    pow_mul, pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num
  exact hc'
lemma log_inv_dl (N i : ℕ) (hN : 1 ≤ N) (hi : i ≤ N) :
    0 ≤ Real.log (1 / dl N i) ∧ Real.log (1 / dl N i) ≤ N * Real.log 2592 := by
  have hdl : 1 / dl N i = ((32 * N ^ 3 * 3 ^ i : ℕ) : ℝ) := by
    unfold dl Jl; push_cast; field_simp; ring
  have hnat : 32 * N ^ 3 * 3 ^ i ≤ 2592 ^ N := by
    have h1 : 32 ≤ 32 ^ N := by
      calc 32 = 32 ^ 1 := by norm_num
        _ ≤ 32 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    have h2 : N ^ 3 ≤ 27 ^ N := by
      have : N < 3 ^ N := Nat.lt_pow_self (by norm_num)
      calc N ^ 3 ≤ (3 ^ N) ^ 3 := Nat.pow_le_pow_left this.le 3
        _ = 27 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h3 : 3 ^ i ≤ 3 ^ N := Nat.pow_le_pow_right (by norm_num) hi
    calc 32 * N ^ 3 * 3 ^ i ≤ 32 ^ N * 27 ^ N * 3 ^ N := by gcongr
      _ = 2592 ^ N := by rw [← mul_pow, ← mul_pow]; norm_num
  have hpos : (1 : ℝ) ≤ ((32 * N ^ 3 * 3 ^ i : ℕ) : ℝ) := by
    have : 1 ≤ 32 * N ^ 3 * 3 ^ i := by
      have := Nat.one_le_pow i 3 (by norm_num); have := Nat.one_le_pow 3 N hN; nlinarith
    exact_mod_cast this
  rw [hdl]
  refine ⟨Real.log_nonneg hpos, ?_⟩
  rw [← Real.log_pow]
  apply Real.log_le_log (by linarith)
  exact_mod_cast hnat
lemma term_bound (N i w : ℕ) (hN : 1 ≤ N) (hi : i ≤ N) (hw : w ≤ N) (ε C₁ : ℝ)
    (hε : 0 < ε) (hC₁ : 0 < C₁) (k : ℝ)
    (hk : k ≤ C₁ * Real.sqrt (N.choose w : ℝ) / (bt N i w * (ε ^ 2 / 4)) * Real.log (1 / dl N i)) :
    (Jl N i : ℝ) * k ≤ 144 * C₁ * Real.log 2592 * (N : ℝ) ^ 3 * Real.sqrt 10 ^ N / ε ^ 2 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hL0, hL⟩ := log_inv_dl N i hN hi
  have hs := sqrt_choose_le N w hw
  have hJ := Jl_pos N i hN
  have hid : (Jl N i : ℝ) * (C₁ * Real.sqrt (N.choose w : ℝ) / (bt N i w * (ε ^ 2 / 4)) *
      Real.log (1 / dl N i)) =
      144 * (N : ℝ) ^ 2 * C₁ * (Real.sqrt (N.choose w : ℝ) * 3 ^ w) * Real.log (1 / dl N i) / ε ^ 2 := by
    unfold Jl bt; push_cast; field_simp; ring
  calc (Jl N i : ℝ) * k ≤ (Jl N i : ℝ) * (C₁ * Real.sqrt (N.choose w : ℝ) / (bt N i w * (ε ^ 2 / 4)) *
      Real.log (1 / dl N i)) := mul_le_mul_of_nonneg_left hk hJ.le
    _ = _ := hid
    _ ≤ 144 * (N : ℝ) ^ 2 * C₁ * (Real.sqrt 10 ^ N) * (N * Real.log 2592) / ε ^ 2 := by
      gcongr
    _ = _ := by ring
end PMAux.BT
open PMAux.BT in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
      ∃ (n : ℕ) (A : PauliProtocol N n),
        (n : ℝ) ≤ C * (N : ℝ)^5 * Real.sqrt 10 ^ N / ε^2 ∧
        3 / 4 ≤ acceptProbability A (maximallyMixed N) ∧
        ∀ ρ : Operator N, QAlgorithms.IsDensityMatrix ρ →
          ε ≤ QAlgorithms.traceNorm (ρ - maximallyMixed N) →
          acceptProbability A ρ ≤ 1 / 4 := by
  obtain ⟨C₁, hC₁, hK⟩ := PauliMixedness.Randomized.correlation_concentrated_uniformity_testing
  refine ⟨144 * C₁ * Real.log 2592, mul_pos (by positivity) (Real.log_pos (by norm_num)), ?_⟩
  intro N hN ε hε hε2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hΔ0 : 0 < ε ^ 2 / 4 := by positivity
  have hΔ1 : ε ^ 2 / 4 ≤ 1 := by nlinarith
  have hK' : ∀ i w : Fin N, Adm N (i.val + 1) (w.val + 1) →
      (ks N ε i w : ℝ) ≤ C₁ * Real.sqrt (N.choose (w.val + 1) : ℝ) /
        (bt N (i.val + 1) (w.val + 1) * (ε ^ 2 / 4)) * Real.log (1 / dl N (i.val + 1)) ∧
      krawtYesProbability (cubeUniform N) (w.val + 1) (ε ^ 2 / 4) (bt N (i.val + 1) (w.val + 1))
        (dl N (i.val + 1)) ≤ dl N (i.val + 1) ∧
      ∀ p : PMF (Cube N), WiseCorrelated p (ε ^ 2 / 4) (w.val + 1) (bt N (i.val + 1) (w.val + 1)) →
        1 - dl N (i.val + 1) ≤ krawtYesProbability p (w.val + 1) (ε ^ 2 / 4)
          (bt N (i.val + 1) (w.val + 1)) (dl N (i.val + 1)) := by
    intro i w hadm
    obtain ⟨h1, h2, h3⟩ := hK N (w.val + 1) (by omega) (by omega) (ε ^ 2 / 4)
      (bt N (i.val + 1) (w.val + 1)) (dl N (i.val + 1)) hΔ0 hΔ1 (bt_pos _ _ _ hN)
      (bt_le _ _ _ hN hadm) (dl_pos _ _ hN) (by linarith [dl_le N (i.val + 1) hN])
    exact ⟨h1, by linarith, h3⟩
  choose U hU using fun (i w : Fin N) => PauliMixedness.Randomized.Aux.atomic_protocol N (w.val + 1)
    (ε ^ 2 / 4) (bt N (i.val + 1) (w.val + 1)) (dl N (i.val + 1))
  choose B hB using fun (i w : Fin N) =>
    and_combine (fun _ : Fin (Jn N i w) => ks N ε i w) (fun _ => U i w)
  choose Cm hCm using fun (i : Fin N) =>
    and_combine (fun w : Fin N => ∑ _r : Fin (Jn N i w), ks N ε i w) (fun w => B i w)
  obtain ⟨T, hT⟩ := and_combine (fun i : Fin N => ∑ w : Fin N, ∑ _r : Fin (Jn N i w), ks N ε i w)
    (fun i => Cm i)
  have hacc : ∀ ρ : Operator N, (∀ P : Setting N, ∑ x, outcomeMass ρ P x = 1) →
      acceptProbability T ρ = ∏ i, ∏ w, acceptProbability (U i w) ρ ^ Jn N i w := by
    intro ρ hρ
    rw [hT ρ hρ]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hCm i ρ hρ]
    refine Finset.prod_congr rfl (fun w _ => ?_)
    rw [hB i w ρ hρ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hcardS : (Fintype.card (Setting N) : ℝ) = 3 ^ N := by simp [Setting]
  refine ⟨_, T, ?_, ?_, ?_⟩
  · 
    have hcast : ((∑ i : Fin N, ∑ w : Fin N, ∑ _r : Fin (Jn N i w), ks N ε i w : ℕ) : ℝ) =
        ∑ i : Fin N, ∑ w : Fin N, (Jn N i w : ℝ) * ks N ε i w := by
      push_cast; simp [Finset.sum_const]
    rw [hcast]
    have hterm : ∀ i w : Fin N, (Jn N i w : ℝ) * ks N ε i w ≤
        144 * C₁ * Real.log 2592 * (N : ℝ) ^ 3 * Real.sqrt 10 ^ N / ε ^ 2 := by
      intro i w
      have hB0 : 0 ≤ 144 * C₁ * Real.log 2592 * (N : ℝ) ^ 3 * Real.sqrt 10 ^ N / ε ^ 2 := by
        have := Real.log_pos (show (1 : ℝ) < 2592 by norm_num)
        apply div_nonneg _ (by positivity)
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) this.le) (by positivity)) (by positivity)
      unfold Jn
      split_ifs with hadm
      · exact term_bound N (i.val + 1) (w.val + 1) hN (by omega) (by omega) ε C₁ hε hC₁ _
          (hK' i w hadm).1
      · simpa using hB0
    calc ∑ i : Fin N, ∑ w : Fin N, (Jn N i w : ℝ) * ks N ε i w
        ≤ ∑ _i : Fin N, ∑ _w : Fin N,
            144 * C₁ * Real.log 2592 * (N : ℝ) ^ 3 * Real.sqrt 10 ^ N / ε ^ 2 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun w _ => hterm i w))
      _ = 144 * C₁ * Real.log 2592 * (N : ℝ) ^ 5 * Real.sqrt 10 ^ N / ε ^ 2 := by
          simp [Finset.sum_const]; ring
  · 
    obtain ⟨_, hmm⟩ := PauliMixedness.Randomized.Aux.outcome_facts N hN
    have hm0 : ∀ P x, 0 ≤ outcomeMass (maximallyMixed N) P x := by
      intro P x; rw [hmm]; positivity
    have hm1 : ∀ P : Setting N, ∑ x, outcomeMass (maximallyMixed N) P x = 1 := by
      intro P
      simp only [hmm, Finset.sum_const, Finset.card_univ]
      simp [Cube]
    have hunif : ∀ P x, mass (cubeUniform N) x = outcomeMass (maximallyMixed N) P x := by
      intro P x; rw [hmm]; simp [mass, cubeUniform, PMF.uniformOfFintype_apply, Cube]
    rw [hacc _ hm1]
    have hf : ∀ i w : Fin N, 0 ≤ acceptProbability (U i w) (maximallyMixed N) ^ Jn N i w ∧
        acceptProbability (U i w) (maximallyMixed N) ^ Jn N i w ≤ 1 ∧
        1 - acceptProbability (U i w) (maximallyMixed N) ^ Jn N i w ≤ 1 / (8 * (N : ℝ) ^ 2) := by
      intro i w
      obtain ⟨ha0, ha1⟩ := PauliMixedness.Randomized.Aux.accept_prob_bounds (U i w) _ hm0 hm1
      refine ⟨pow_nonneg ha0 _, pow_le_one₀ ha0 ha1, ?_⟩
      have h8 : (0 : ℝ) < 1 / (8 * (N : ℝ) ^ 2) := by positivity
      unfold Jn
      split_ifs with hadm
      · have ha : acceptProbability (U i w) (maximallyMixed N) =
            1 - krawtYesProbability (cubeUniform N) (w.val + 1) (ε ^ 2 / 4)
              (bt N (i.val + 1) (w.val + 1)) (dl N (i.val + 1)) := by
          rw [hU i w _ (fun _ => cubeUniform N) hunif]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardS]
          field_simp
        have hlow : 1 - dl N (i.val + 1) ≤ acceptProbability (U i w) (maximallyMixed N) := by
          rw [ha]; linarith [(hK' i w hadm).2.1]
        have hd := dl_le N (i.val + 1) hN
        have hdp := dl_pos N (i.val + 1) hN
        have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -dl N (i.val + 1) by linarith) (Jl N (i.val + 1))
        have hp2 : (1 + -dl N (i.val + 1)) ^ Jl N (i.val + 1) ≤
            acceptProbability (U i w) (maximallyMixed N) ^ Jl N (i.val + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        have := Jl_dl N (i.val + 1) hN
        nlinarith
      · simp
    have hg : ∀ i : Fin N, 0 ≤ ∏ w, acceptProbability (U i w) (maximallyMixed N) ^ Jn N i w ∧
        ∏ w, acceptProbability (U i w) (maximallyMixed N) ^ Jn N i w ≤ 1 ∧
        1 - ∏ w, acceptProbability (U i w) (maximallyMixed N) ^ Jn N i w ≤ N * (1 / (8 * (N : ℝ) ^ 2)) := by
      intro i
      refine ⟨Finset.prod_nonneg (fun w _ => (hf i w).1),
        Finset.prod_le_one (fun w _ => (hf i w).1) (fun w _ => (hf i w).2.1), ?_⟩
      have := prod_ge_one_sub_sum Finset.univ _ (fun w _ => (hf i w).1) (fun w _ => (hf i w).2.1)
      have hs : ∑ w : Fin N, (1 - acceptProbability (U i w) (maximallyMixed N) ^ Jn N i w) ≤
          ∑ _w : Fin N, 1 / (8 * (N : ℝ) ^ 2) := Finset.sum_le_sum (fun w _ => (hf i w).2.2)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      linarith
    have := prod_ge_one_sub_sum Finset.univ _ (fun i _ => (hg i).1) (fun i _ => (hg i).2.1)
    have hs : ∑ i : Fin N, (1 - ∏ w, acceptProbability (U i w) (maximallyMixed N) ^ Jn N i w) ≤
        ∑ _i : Fin N, (N : ℝ) * (1 / (8 * (N : ℝ) ^ 2)) := Finset.sum_le_sum (fun i _ => (hg i).2.2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hNN : (N : ℝ) * ((N : ℝ) * (1 / (8 * (N : ℝ) ^ 2))) = 1 / 8 := by field_simp
    linarith
  · 
    intro ρ hρ hfar
    classical
    obtain ⟨hfac, _⟩ := PauliMixedness.Randomized.Aux.outcome_facts N hN
    have h0 : ∀ P x, 0 ≤ outcomeMass ρ P x := fun P x => (hfac ρ hρ P).1 x
    have h1 : ∀ P, ∑ x, outcomeMass ρ P x = 1 := fun P => (hfac ρ hρ P).2.1
    have hex : ∀ P : Setting N, ∃ q : PMF (Cube N), ∀ x, mass q x = outcomeMass ρ P x := by
      intro P
      refine ⟨PMF.ofFintype (fun x => ENNReal.ofReal (outcomeMass ρ P x)) ?_, fun x => ?_⟩
      · rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => h0 P x), h1 P]; simp
      · simp [mass, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 P x)]
    choose p hp using hex
    obtain ⟨i0, hi1, hiN, hcard⟩ :=
      PauliMixedness.Randomized.Aux.good_level N hN ε hε hε2 ρ hρ hfar p (fun P x => hp P x)
    obtain ⟨k, rfl⟩ : ∃ k, i0 = k + 1 := ⟨i0 - 1, by omega⟩
    set i : Fin N := ⟨k, by omega⟩ with hi
    rw [hacc _ h1]
    have hA : ∀ i' w, 0 ≤ acceptProbability (U i' w) ρ ∧ acceptProbability (U i' w) ρ ≤ 1 :=
      fun i' w => PauliMixedness.Randomized.Aux.accept_prob_bounds (U i' w) _ h0 h1
    have hg0 : ∀ i' : Fin N, 0 ≤ ∏ w, acceptProbability (U i' w) ρ ^ Jn N i' w :=
      fun i' => Finset.prod_nonneg (fun w _ => pow_nonneg (hA i' w).1 _)
    have hg1 : ∀ i' : Fin N, ∏ w, acceptProbability (U i' w) ρ ^ Jn N i' w ≤ 1 :=
      fun i' => Finset.prod_le_one (fun w _ => pow_nonneg (hA i' w).1 _)
        (fun w _ => pow_le_one₀ (hA i' w).1 (hA i' w).2)
    have hle : ∏ i', ∏ w, acceptProbability (U i' w) ρ ^ Jn N i' w ≤
        ∏ w, acceptProbability (U i w) ρ ^ Jn N i w := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have := Finset.prod_le_one (s := Finset.univ.erase i) (fun i' _ => hg0 i') (fun i' _ => hg1 i')
      nlinarith [hg0 i, Finset.prod_nonneg (s := Finset.univ.erase i) (fun i' _ => hg0 i')]
    refine hle.trans ?_
    set Y : Fin N → ℝ := fun w => ((3 : ℝ) ^ N)⁻¹ * ∑ P : Setting N,
      krawtYesProbability (p P) (w.val + 1) (ε ^ 2 / 4) (bt N (i.val + 1) (w.val + 1)) (dl N (i.val + 1))
      with hY
    have haY : ∀ w, acceptProbability (U i w) ρ = 1 - Y w := fun w => hU i w ρ p hp
    have hYn : ∀ w, 0 ≤ Y w := fun w => mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun P _ => yes_nonneg _ _ _ _ _))
    have hexp : ∏ w, acceptProbability (U i w) ρ ^ Jn N i w ≤
        Real.exp (-∑ w, (Jn N i w : ℝ) * Y w) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_le_prod (fun w _ => pow_nonneg (hA i w).1 _)
      intro w _
      rw [show -((Jn N i w : ℝ) * Y w) = (Jn N i w : ℝ) * (-Y w) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (hA i w).1
      rw [haY w]; linarith [Real.add_one_le_exp (-Y w)]
    let G : Setting N → ℝ := fun P => ∑ w : Fin N, if Adm N (i.val + 1) (w.val + 1) then
      krawtYesProbability (p P) (w.val + 1) (ε ^ 2 / 4) (bt N (i.val + 1) (w.val + 1)) (dl N (i.val + 1))
      else 0
    have hite : ∀ w : Fin N, (if Adm N (i.val + 1) (w.val + 1) then Y w else 0) =
        ((3 : ℝ) ^ N)⁻¹ * ∑ P, (if Adm N (i.val + 1) (w.val + 1) then
          krawtYesProbability (p P) (w.val + 1) (ε ^ 2 / 4) (bt N (i.val + 1) (w.val + 1))
            (dl N (i.val + 1)) else 0) := by
      intro w; split_ifs <;> simp [hY]
    have hJY : ∑ w, (Jn N i w : ℝ) * Y w = (Jl N (i.val + 1) : ℝ) * (((3 : ℝ) ^ N)⁻¹ * ∑ P, G P) := by
      calc ∑ w, (Jn N i w : ℝ) * Y w
          = ∑ w : Fin N, (Jl N (i.val + 1) : ℝ) * (if Adm N (i.val + 1) (w.val + 1) then Y w else 0) := by
            refine Finset.sum_congr rfl (fun w _ => ?_)
            unfold Jn; split_ifs <;> simp
        _ = (Jl N (i.val + 1) : ℝ) * (((3 : ℝ) ^ N)⁻¹ * ∑ P, G P) := by
            rw [← Finset.mul_sum]; congr 1
            simp only [hite, G]
            rw [← Finset.mul_sum, Finset.sum_comm]
    have hG0 : ∀ P, 0 ≤ G P := fun P => Finset.sum_nonneg (fun w _ => by
      split_ifs
      · exact yes_nonneg _ _ _ _ _
      · exact le_refl 0)
    set good := Finset.univ.filter (fun P : Setting N => ∃ w : ℕ, 1 ≤ w ∧ w ≤ N ∧
          (3 : ℝ) ^ (k + 1) ≤ 9 * N * 3 ^ w ∧
          WiseCorrelated (p P) (ε ^ 2 / 4) w ((3 : ℝ) ^ (k + 1) / (9 * N * 3 ^ w))) with hgood
    have hGgood : ∀ P ∈ good, (1 : ℝ) / 2 ≤ G P := by
      intro P hP
      obtain ⟨w0, hw1, hwN, hadm, hwc⟩ := (Finset.mem_filter.1 hP).2
      obtain ⟨m, rfl⟩ : ∃ m, w0 = m + 1 := ⟨w0 - 1, by omega⟩
      set w : Fin N := ⟨m, by omega⟩
      have hadm' : Adm N (i.val + 1) (w.val + 1) := hadm
      have hy := (hK' i w hadm').2.2 (p P) hwc
      have hd := dl_le N (i.val + 1) hN
      have hsingle := Finset.single_le_sum (f := fun w : Fin N => if Adm N (i.val + 1) (w.val + 1) then
        krawtYesProbability (p P) (w.val + 1) (ε ^ 2 / 4) (bt N (i.val + 1) (w.val + 1)) (dl N (i.val + 1))
        else 0) (fun w _ => by
          split_ifs
          · exact yes_nonneg _ _ _ _ _
          · exact le_refl 0) (Finset.mem_univ w)
      simp only [if_pos hadm'] at hsingle
      change _ ≤ G P at hsingle
      linarith
    have hsumG : (good.card : ℝ) * (1 / 2) ≤ ∑ P, G P := by
      calc (good.card : ℝ) * (1 / 2) = ∑ _P ∈ good, (1 : ℝ) / 2 := by simp
        _ ≤ ∑ P ∈ good, G P := Finset.sum_le_sum hGgood
        _ ≤ ∑ P, G P := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun P _ _ => hG0 P)
    have hcard' : (3 : ℝ) ^ N / ((3 : ℝ) ^ (k + 1) * N) ≤ good.card := hcard
    have h2 : 2 ≤ ∑ w, (Jn N i w : ℝ) * Y w := by
      rw [hJY]
      have hJl : (Jl N (i.val + 1) : ℝ) = 4 * N * 3 ^ (k + 1) := by unfold Jl; push_cast; rfl
      rw [hJl]
      have h3N : (0 : ℝ) < 3 ^ N := by positivity
      have h3k : (0 : ℝ) < 3 ^ (k + 1) := by positivity
      have hq : (1 : ℝ) / (2 * (3 ^ (k + 1) * N)) ≤ ((3 : ℝ) ^ N)⁻¹ * ∑ P, G P := by
        rw [div_le_iff₀ (by positivity)] at hcard'
        rw [inv_mul_eq_div, le_div_iff₀ h3N, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      calc (2 : ℝ) = 4 * N * 3 ^ (k + 1) * (1 / (2 * (3 ^ (k + 1) * N))) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
    refine hexp.trans ?_
    have he1 := Real.exp_one_gt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have : Real.exp (-∑ w, (Jn N i w : ℝ) * Y w) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    refine this.trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    nlinarith
