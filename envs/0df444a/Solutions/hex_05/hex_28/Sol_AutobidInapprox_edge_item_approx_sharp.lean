-- Prove2me | solution 1 for AutobidInapprox.edge_item_approx_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:01:18.984491+00:00
-- url     : https://prove2.me/submissions/23e16462-56fc-476f-86ca-cb8c498280c8

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem eis_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c := by
  classical
  exact (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

noncomputable def eisV (ε M : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 + ε, (1 + ε) / M, 0], ![0, 1, 0], ![1 / M, 0, 1]]

noncomputable def eisI (ε M : ℝ) : Instance (Fin 3) (Fin 3) :=
  ⟨eisV ε M, M, fun _ => 0, fun _ _ => 0⟩

noncomputable def eism (M : ℝ) : Fin 3 → ℝ := ![1, M, M]

noncomputable def eisx : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 1, 0], ![1, 0, 1]]

theorem eis_bid (ε M : ℝ) (i j : Fin 3) :
    (eisI ε M).bid (eism M) i j = eism M i * eisV ε M i j := rfl

theorem eis_h11 (ε M : ℝ) (hε : 0 < ε) (hM : 1 ≤ M) :
    (eisI ε M).highestOther (eism M) 1 1 ≤ (1 + ε) / M := by
  have hMne : M ≠ 0 := by positivity
  apply eis_ho_le _ _ 1 1 (by positivity)
  intro i' hi'
  fin_cases i'
  · simp only [eis_bid]; simp [eism, eisV]
  · exact absurd rfl hi'
  · simp only [eis_bid]; simp [eism, eisV]; positivity

theorem eis_h20 (ε M : ℝ) (hε : 0 < ε) (hM : 1 ≤ M) :
    (eisI ε M).highestOther (eism M) 2 0 ≤ 1 + ε := by
  apply eis_ho_le _ _ 2 0 (by linarith)
  intro i' hi'
  fin_cases i'
  · simp only [eis_bid]; simp [eism, eisV]
  · simp only [eis_bid]; simp [eism, eisV]; linarith
  · exact absurd rfl hi'

theorem eis_h22 (ε M : ℝ) : (eisI ε M).highestOther (eism M) 2 2 ≤ 0 := by
  apply eis_ho_le _ _ 2 2 le_rfl
  intro i' hi'
  fin_cases i'
  · simp only [eis_bid]; simp [eism, eisV]
  · simp only [eis_bid]; simp [eism, eisV]
  · exact absurd rfl hi'

theorem eis_top (ε M : ℝ) (hε : 0 < ε) (hM : 1 ≤ M) :
    ∀ i j, 0 < eisx i j → ∀ i', (1 - ε / (1 + ε)) * (eisI ε M).bid (eism M) i' j ≤
      (eisI ε M).bid (eism M) i j := by
  have hMne : M ≠ 0 := by positivity
  have h1 : (1 - ε / (1 + ε)) * (1 + ε) = 1 := by field_simp; ring
  have hb0 : 0 ≤ 1 - ε / (1 + ε) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hb1 : 1 - ε / (1 + ε) ≤ 1 := by
    have : 0 ≤ ε / (1 + ε) := by positivity
    linarith
  have h2 : (1 - ε / (1 + ε)) * ((1 + ε) / M) ≤ M := by
    have : (1 - ε / (1 + ε)) * ((1 + ε) / M) = 1 / M := by rw [← mul_div_assoc, h1]
    rw [this, div_le_iff₀ (by positivity)]; nlinarith
  have hM0 : 0 ≤ M := by linarith
  intro i j hx
  fin_cases i <;> fin_cases j <;> simp [eisx] at hx <;> intro i' <;> fin_cases i' <;>
    (simp only [eis_bid]; simp [eism, eisV, hMne]) <;>
    first | linarith | nlinarith [h1, hb0, hb1, hM, h2, hM0]

theorem eis_eq (ε M : ℝ) (hε : 0 < ε) (hM : 1 ≤ M) :
    (eisI ε M).IsApproxEquilibrium (ε / (1 + ε)) (eism M) eisx := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  have h1 : (1 - ε / (1 + ε)) * (1 + ε) = 1 := by field_simp; ring
  have hb0 : 0 ≤ 1 - ε / (1 + ε) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h11 := eis_h11 ε M hε hM
  have h20 := eis_h20 ε M hε hM
  have h22 := eis_h22 ε M
  refine ⟨?_, ?_, eis_top ε M hε hM, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [eism, eisI] <;> linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [eisx]
  · intro j
    fin_cases j <;> simp [eisx, Fin.sum_univ_three]
  · intro i
    fin_cases i
    · simp [eisx, Fin.sum_univ_three]
    · have r : ∑ j, eisx 1 j * (eisI ε M).highestOther (eism M) 1 j =
          (eisI ε M).highestOther (eism M) 1 1 := by
        simp [eisx, Fin.sum_univ_three]
      have rv : ∑ j, eisx 1 j * (eisI ε M).val 1 j = 1 := by
        simp [eisx, Fin.sum_univ_three, eisI, eisV]
      simp only [Fin.mk_one, Fin.isValue] at r rv ⊢
      rw [r, rv]
      calc (1 - ε / (1 + ε)) * (eisI ε M).highestOther (eism M) 1 1
          ≤ (1 - ε / (1 + ε)) * ((1 + ε) / M) := mul_le_mul_of_nonneg_left h11 hb0
        _ = 1 / M := by rw [← mul_div_assoc, h1]
        _ ≤ 1 := by rw [div_le_one hMpos]; exact hM
    · have r : ∑ j, eisx 2 j * (eisI ε M).highestOther (eism M) 2 j =
          (eisI ε M).highestOther (eism M) 2 0 + (eisI ε M).highestOther (eism M) 2 2 := by
        simp [eisx, Fin.sum_univ_three]
      have rv : ∑ j, eisx 2 j * (eisI ε M).val 2 j = 1 / M + 1 := by
        simp [eisx, Fin.sum_univ_three, eisI, eisV]
      simp only [Fin.reduceFinMk, Fin.isValue] at r rv ⊢
      rw [r, rv]
      have hpos : 0 ≤ 1 / M := by positivity
      calc (1 - ε / (1 + ε)) * ((eisI ε M).highestOther (eism M) 2 0 +
            (eisI ε M).highestOther (eism M) 2 2)
          ≤ (1 - ε / (1 + ε)) * (1 + ε) := mul_le_mul_of_nonneg_left (by linarith) hb0
        _ = 1 := h1
        _ ≤ 1 / M + 1 := by linarith
  · intro i hi
    fin_cases i
    · simp [eisx, Fin.sum_univ_three]
    · exact absurd (by simp [eism, eisI]) hi
    · exact absurd (by simp [eism, eisI]) hi

theorem solution (ε M : ℝ) (hε : 0 < ε) (hM : 1 ≤ M) :
    ∃ (I : Instance (Fin 3) (Fin 3)) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ),
      I.M = M ∧ EdgeGadget I ε 0 1 (fun _ : Unit => (2 : Fin 3)) 0 1 ∧
      I.IsApproxEquilibrium (ε / (1 + ε)) m x ∧ x 0 0 = 0 ∧ x 2 0 = 1 := by
  refine ⟨eisI ε M, eism M, eisx, rfl, ?_, eis_eq ε M hε hM, by simp [eisx], by simp [eisx]⟩
  refine
    { c_inj := fun a b _ => Subsingleton.elim a b
      edge_ne_inc := by decide
      edge_ne_c := fun _ => by decide
      inc_ne_c := fun _ => by decide
      items_ne := by decide
      val_edge_edge := by simp [eisI, eisV]
      val_c_edge := fun _ => by simp [eisI, eisV]
      val_other_edge := ?_
      val_edge_inc := by simp [eisI, eisV]
      val_inc_inc := by simp [eisI, eisV]
      val_other_inc := ?_
      val_edge_rest := ?_
      val_inc_rest := ?_
      reserve_edge := rfl
      reserve_inc := rfl }
  · intro i h0 hc
    fin_cases i
    · exact absurd rfl h0
    · simp [eisI, eisV]
    · exact absurd rfl (hc ())
  · intro i h0 h1
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [eisI, eisV]
  · intro j h0 h1
    fin_cases j
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [eisI, eisV]
  · intro j h1
    fin_cases j
    · simp [eisI, eisV]
    · exact absurd rfl h1
    · simp [eisI, eisV]
