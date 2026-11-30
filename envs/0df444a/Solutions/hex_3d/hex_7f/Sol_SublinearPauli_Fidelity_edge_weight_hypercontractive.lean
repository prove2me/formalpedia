-- Prove2me | solution 1 for SublinearPauli.Fidelity.edge_weight_hypercontractive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:09:00.091126+00:00
-- url     : https://prove2.me/submissions/7ee58417-9bc1-4e87-8e2e-5a745425eab9

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol
import Definitions.hex_42.hex_2b.Def_SublinearPauli_Fidelity_NoisyChannel
import Theorems.hex_51.hex_2e.Thm_SublinearPauli_Fidelity_symmetrizing_noisy_channel
import Theorems.hex_61.hex_1d.Thm_SublinearPauli_Fidelity_hypercontractivity_p_two
import Theorems.hex_81.hex_92.Thm_SublinearPauli_Fidelity_loewner_tensor_power

open ClassicalShadow.Linear SublinearPauli.Fidelity

def ewAux_e : Fin 2 × Fin 2 ≃ Letter where
  toFun := Letter.ofBits
  invFun := Letter.bits
  left_inv := by
    intro x; obtain ⟨a, b⟩ := x
    fin_cases a <;> fin_cases b <;> rfl
  right_inv := by intro L; cases L <;> rfl

def ewAux_E (N : ℕ) : (Fin N → Fin 2 × Fin 2) ≃ PauliString N :=
  Equiv.arrowCongr (Equiv.refl _) ewAux_e

def ewAux_psi (N : ℕ) : (Fin N × Fin 2 → Fin 2) ≃ (Fin N → Fin 2 × Fin 2) where
  toFun v j := (v (j, 0), v (j, 1))
  invFun u i := if i.2 = 0 then (u i.1).1 else (u i.1).2
  left_inv v := by
    funext i; obtain ⟨j, c⟩ := i
    fin_cases c <;> simp
  right_inv u := by funext j; simp

lemma ewAux_term {N : ℕ} (Q Q' : PauliString N) (a : ℝ) :
    (if Compatible Q Q' then a / (3 : ℝ) ^ (N - weight (inter Q Q')) else 0) =
      (4 / 3 : ℝ) ^ N * (a * ∏ j, channelC (Q j) (Q' j)) := by
  by_cases h : Compatible Q Q'
  · rw [if_pos h]
    have hprod : (4 / 3 : ℝ) ^ N * ∏ j, channelC (Q j) (Q' j) =
        ∏ j, (if Q j = Q' j ∧ Q j ≠ Letter.I then (1 : ℝ) else 1 / 3) := by
      rw [← Fin.prod_const N (4 / 3 : ℝ), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj := h j
      generalize Q j = L at hj ⊢
      generalize Q' j = L' at hj ⊢
      cases L <;> cases L' <;> simp [channelC] at hj ⊢ <;> norm_num
    have hcard : (Finset.univ.filter fun j => ¬ (Q j = Q' j ∧ Q j ≠ Letter.I)).card =
        N - weight (inter Q Q') := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N))) (fun j => Q j = Q' j ∧ Q j ≠ Letter.I)
      have h2 : weight (inter Q Q') =
          (Finset.univ.filter fun j => Q j = Q' j ∧ Q j ≠ Letter.I).card := by
        unfold weight inter
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hq : Q j = Q' j <;> simp [hq]
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hp2 : ∏ j, (if Q j = Q' j ∧ Q j ≠ Letter.I then (1 : ℝ) else 1 / 3) =
        (1 / 3 : ℝ) ^ (N - weight (inter Q Q')) := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
      rw [hcard]
    calc a / (3 : ℝ) ^ (N - weight (inter Q Q'))
        = a * (1 / 3 : ℝ) ^ (N - weight (inter Q Q')) := by
          rw [one_div_pow, mul_one_div]
      _ = a * ((4 / 3 : ℝ) ^ N * ∏ j, channelC (Q j) (Q' j)) := by rw [hprod, hp2]
      _ = _ := by ring
  · rw [if_neg h]
    unfold Compatible at h
    push Not at h
    obtain ⟨j, hj⟩ := h
    have : channelC (Q j) (Q' j) = 0 := by
      simp [channelC, hj.1, hj.2.1, hj.2.2]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) this]
    simp

lemma ewAux_energy {N : ℕ} (γ : ℝ) (O : Op N) :
    energyE γ O = (4 / 3 : ℝ) ^ N * ∑ Q : PauliString N, ∑ Q' : PauliString N,
      |coeff O Q| ^ (2 / (1 + γ)) * |coeff O Q'| ^ (2 / (1 + γ)) *
        ∏ j, channelC (Q j) (Q' j) := by
  unfold energyE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q' _ => ?_
  rw [ewAux_term]

lemma ewAux_transport {N : ℕ} (ν : PauliString N → ℝ) :
    ∑ Q : PauliString N, ∑ Q' : PauliString N, ν Q * ν Q' * ∏ j, channelC (Q j) (Q' j) =
      ∑ u : Fin N → Fin 2 × Fin 2, ∑ u' : Fin N → Fin 2 × Fin 2,
        ν (ewAux_E N u) * ν (ewAux_E N u') * ∏ j, channelCBits (u j) (u' j) := by
  rw [← Equiv.sum_comp (ewAux_E N)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (ewAux_E N)]
  rfl

lemma ewAux_channelC_psd : channelCBits.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext a b
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [channelCBits, channelC, Letter.ofBits, Matrix.conjTranspose_apply]
  · intro x
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, star_trivial]
    simp [channelCBits, channelC, Letter.ofBits]
    nlinarith [sq_nonneg (x (0,0) + x (1,0) + x (1,1) + x (0,1)), sq_nonneg (x (1,0) - x (1,1)),
      sq_nonneg (x (1,1) - x (0,1)), sq_nonneg (x (1,0) - x (0,1))]

lemma ewAux_bsc (p : ℝ) (a b : Fin 2) : bsc p a b = if a = b then 1 - p else p := by
  fin_cases a <;> fin_cases b <;>
    simp [bsc, QAlgorithms.Papers.Independent.Intakethird100.P74.bscProbability]

lemma ewAux_bsc_prod {N : ℕ} (p : ℝ) (v v' : Fin N × Fin 2 → Fin 2) :
    ∏ j, bsc2 p (ewAux_psi N v j) (ewAux_psi N v' j) =
      ∏ i, (if v i = v' i then 1 - p else p) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two]
  simp only [bsc2, ewAux_psi, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, ewAux_bsc]

lemma ewAux_semigroup (r q : ℝ) (hq : r ^ 2 = 1 - 2 * q) (a b : Fin 2) :
    (if a = b then 1 - q else q) =
      ∑ c : Fin 2, (if a = c then (1 + r) / 2 else (1 - r) / 2) *
        (if c = b then (1 + r) / 2 else (1 - r) / 2) := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> nlinarith

lemma ewAux_square {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℝ) (W : (ι → Fin 2) → ℝ) :
    ∑ v : ι → Fin 2, ∑ v' : ι → Fin 2, W v * W v' *
        ∏ i, (∑ c : Fin 2, (if v i = c then (1 + r) / 2 else (1 - r) / 2) *
          (if c = v' i then (1 + r) / 2 else (1 - r) / 2)) =
      ∑ u : ι → Fin 2,
        (∑ v : ι → Fin 2, (∏ i, (if u i = v i then (1 + r) / 2 else (1 - r) / 2)) * W v) ^ 2 := by
  set k : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then (1 + r) / 2 else (1 - r) / 2 with hk
  have hsym : ∀ a b, k a b = k b a := by
    intro a b; simp only [hk]; by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  change ∑ v : ι → Fin 2, ∑ v' : ι → Fin 2, W v * W v' * ∏ i, (∑ c : Fin 2, k (v i) c * k c (v' i)) =
      ∑ u : ι → Fin 2, (∑ v : ι → Fin 2, (∏ i, k (u i) (v i)) * W v) ^ 2
  symm
  calc ∑ u : ι → Fin 2, (∑ v : ι → Fin 2, (∏ i, k (u i) (v i)) * W v) ^ 2
      = ∑ u : ι → Fin 2, ∑ v : ι → Fin 2, ∑ v' : ι → Fin 2,
          ((∏ i, k (u i) (v i)) * W v) * ((∏ i, k (u i) (v' i)) * W v') := by
        simp_rw [sq, Finset.sum_mul_sum]
    _ = ∑ v : ι → Fin 2, ∑ v' : ι → Fin 2, ∑ u : ι → Fin 2,
          ((∏ i, k (u i) (v i)) * W v) * ((∏ i, k (u i) (v' i)) * W v') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.prod_univ_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.prod_mul_distrib]
        have : ∏ i, k (v i) (u i) = ∏ i, k (u i) (v i) :=
          Finset.prod_congr rfl fun i _ => hsym _ _
        rw [this]
        ring

lemma ewAux_lam_pos : 0 < lam := by unfold lam; positivity

lemma ewAux_lam_le_one : lam ≤ 1 := by
  unfold lam
  have : Real.sqrt 33 ≤ 7 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

lemma ewAux_const (N : ℕ) :
    (2 : ℝ) ^ ((Fintype.card (Fin N × Fin 2) : ℝ) * (1 - 2 / (1 + lam))) =
      (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam))) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num)]
  congr 1
  have hl : (1 + lam) ≠ 0 := by have := ewAux_lam_pos; positivity
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  field_simp
  ring

theorem solution {N : ℕ} (O : Op N) (γ : ℝ) (hγ : 0 ≤ γ) :
    energyE γ O ≤ (4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam))) *
      (∑ Q : PauliString N, |coeff O Q| ^ (2 * (1 + lam) / (1 + γ))) ^ (2 / (1 + lam)) := by
  set ν : PauliString N → ℝ := fun Q => |coeff O Q| ^ (2 / (1 + γ)) with hν
  set w : (Fin N → Fin 2 × Fin 2) → ℝ := fun u => ν (ewAux_E N u) with hw
  set W : (Fin N × Fin 2 → Fin 2) → ℝ := fun v => w (ewAux_psi N v) with hW
  set q : ℝ := (7 - Real.sqrt 33) / 16 with hq
  set r : ℝ := Real.sqrt lam with hr
  have hlam0 := ewAux_lam_pos
  have hlam1 := ewAux_lam_le_one
  have hr2 : r ^ 2 = lam := Real.sq_sqrt hlam0.le
  have hrq : r ^ 2 = 1 - 2 * q := by
    rw [hr2, hq]; unfold lam; ring
  have h2 : ∑ u : Fin N → Fin 2 × Fin 2, ∑ u' : Fin N → Fin 2 × Fin 2,
        w u * w u' * ∏ j, channelCBits (u j) (u' j) ≤
      ∑ u : Fin N → Fin 2 × Fin 2, ∑ u' : Fin N → Fin 2 × Fin 2,
        w u * w u' * ∏ j, bsc2 q (u j) (u' j) :=
    loewner_tensor_power channelCBits (bsc2 q) ewAux_channelC_psd
      (symmetrizing_noisy_channel q le_rfl) N w
  have h3 : ∑ u : Fin N → Fin 2 × Fin 2, ∑ u' : Fin N → Fin 2 × Fin 2,
        w u * w u' * ∏ j, bsc2 q (u j) (u' j) =
      ∑ u : Fin N × Fin 2 → Fin 2,
        (∑ v : Fin N × Fin 2 → Fin 2,
          (∏ i, (if u i = v i then (1 + r) / 2 else (1 - r) / 2)) * W v) ^ 2 := by
    rw [← ewAux_square]
    rw [← Equiv.sum_comp (ewAux_psi N)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp (ewAux_psi N)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [ewAux_bsc_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ewAux_semigroup r q hrq _ _
  have h5 := hypercontractivity_p_two (ι := Fin N × Fin 2) (1 + lam) r (by linarith)
    (by linarith) (by rw [hr2]; linarith) W
  have h6 : ∑ v : Fin N × Fin 2 → Fin 2, |W v| ^ (1 + lam) =
      ∑ Q : PauliString N, |coeff O Q| ^ (2 * (1 + lam) / (1 + γ)) := by
    rw [Equiv.sum_comp (ewAux_psi N) (fun u => |w u| ^ (1 + lam))]
    rw [Equiv.sum_comp (ewAux_E N) (fun Q => |ν Q| ^ (1 + lam))]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [hν]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  have h43 : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ N := by positivity
  calc energyE γ O
      = (4 / 3 : ℝ) ^ N * ∑ u : Fin N → Fin 2 × Fin 2, ∑ u' : Fin N → Fin 2 × Fin 2,
        w u * w u' * ∏ j, channelCBits (u j) (u' j) := by
        rw [ewAux_energy]
        congr 1
        exact ewAux_transport ν
    _ ≤ (4 / 3 : ℝ) ^ N * ∑ u : Fin N → Fin 2 × Fin 2, ∑ u' : Fin N → Fin 2 × Fin 2,
        w u * w u' * ∏ j, bsc2 q (u j) (u' j) := mul_le_mul_of_nonneg_left h2 h43
    _ = (4 / 3 : ℝ) ^ N * ∑ u : Fin N × Fin 2 → Fin 2,
        (∑ v : Fin N × Fin 2 → Fin 2,
          (∏ i, (if u i = v i then (1 + r) / 2 else (1 - r) / 2)) * W v) ^ 2 := by rw [h3]
    _ ≤ (4 / 3 : ℝ) ^ N * ((2 : ℝ) ^ ((Fintype.card (Fin N × Fin 2) : ℝ) * (1 - 2 / (1 + lam))) *
          (∑ v, |W v| ^ (1 + lam)) ^ (2 / (1 + lam))) := mul_le_mul_of_nonneg_left h5 h43
    _ = _ := by rw [h6, ewAux_const]; ring
