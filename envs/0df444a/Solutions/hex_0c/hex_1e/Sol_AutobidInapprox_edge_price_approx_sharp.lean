-- Prove2me | solution 1 for AutobidInapprox.edge_price_approx_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:33:54.757809+00:00
-- url     : https://prove2.me/submissions/0bebea4d-afd2-4c36-bff7-a28e9215d340

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem eps_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c := by
  classical
  exact (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem eps_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  classical
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

noncomputable def epsV (ε M : ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![1 + ε, (1 + ε) / M], ![0, 1], ![1 / M, 0]]

noncomputable def epsI (ε M : ℝ) : Instance (Fin 3) (Fin 2) :=
  ⟨epsV ε M, M, fun _ => 0, fun _ _ => 0⟩

noncomputable def epsm (ε M β : ℝ) : Fin 3 → ℝ := ![M / (1 + ε), 1, (1 - β) * M]

noncomputable def epsx (X : ℝ) : Fin 3 → Fin 2 → ℝ := ![![1, X], ![0, 1 - X], ![0, 0]]

theorem eps_bid (ε M β : ℝ) (i : Fin 3) (j : Fin 2) :
    (epsI ε M).bid (epsm ε M β) i j = epsm ε M β i * epsV ε M i j := rfl

section
variable (ε M β : ℝ) (hε : 0 < ε) (hM : 1 + ε ≤ M) (hβ1 : β < 1)
include hε hM hβ1

theorem eps_b20 : (epsI ε M).bid (epsm ε M β) 2 0 = 1 - β := by
  have : M ≠ 0 := by linarith
  rw [eps_bid]; simp [epsm, epsV]; field_simp

theorem eps_b01 : (epsI ε M).bid (epsm ε M β) 0 1 = 1 := by
  have : M ≠ 0 := by linarith
  rw [eps_bid]; simp [epsm, epsV]; field_simp

theorem eps_ho00 : (epsI ε M).highestOther (epsm ε M β) 0 0 = 1 - β := by
  apply le_antisymm
  · apply eps_ho_le _ _ 0 0 (by linarith)
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    · rw [eps_bid]; simp [epsm, epsV]; linarith
    · exact (eps_b20 ε M β hε hM hβ1).le
  · have := eps_bid_le_ho (epsI ε M) (epsm ε M β) (i := (0 : Fin 3)) (i' := 2) (by decide) 0
    rwa [eps_b20 ε M β hε hM hβ1] at this

theorem eps_ho01 : (epsI ε M).highestOther (epsm ε M β) 0 1 = 1 := by
  apply le_antisymm
  · apply eps_ho_le _ _ 0 1 (by norm_num)
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    · rw [eps_bid]; simp [epsm, epsV]
    · rw [eps_bid]; simp [epsm, epsV]
  · have := eps_bid_le_ho (epsI ε M) (epsm ε M β) (i := (0 : Fin 3)) (i' := 1) (by decide) 1
    rw [eps_bid] at this; simpa [epsm, epsV] using this

theorem eps_ho11 : (epsI ε M).highestOther (epsm ε M β) 1 1 = 1 := by
  apply le_antisymm
  · apply eps_ho_le _ _ 1 1 (by norm_num)
    intro i' hi'
    fin_cases i'
    · exact (eps_b01 ε M β hε hM hβ1).le
    · exact absurd rfl hi'
    · rw [eps_bid]; simp [epsm, epsV]
  · have := eps_bid_le_ho (epsI ε M) (epsm ε M β) (i := (1 : Fin 3)) (i' := 0) (by decide) 1
    rwa [eps_b01 ε M β hε hM hβ1] at this
end

theorem eps_eq (ε β M X : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM : 1 + ε ≤ M)
    (hM1 : 1 ≤ (1 - β) * M) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hkey : (1 - β) * (1 - β + X) = 1 + ε + X * ((1 + ε) / M)) :
    (epsI ε M).IsApproxEquilibrium β (epsm ε M β) (epsx X) := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  have h00 := eps_ho00 ε M β hε hM hβ1
  have h01 := eps_ho01 ε M β hε hM hβ1
  have h11 := eps_ho11 ε M β hε hM hβ1
  have hmE1 : 1 ≤ M / (1 + ε) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hmEM : M / (1 + ε) ≤ M := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hcM : (1 - β) * M ≤ M := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [epsm, epsI] <;> (try constructor) <;> linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [epsx] <;> (try constructor) <;> linarith
  · intro i j hx i'
    fin_cases i <;> fin_cases j <;> simp [epsx] at hx <;> fin_cases i'
    all_goals (simp only [eps_bid]; simp [epsm, epsV])
    all_goals (try field_simp)
    all_goals nlinarith
  · intro j
    fin_cases j <;> simp [epsx, Fin.sum_univ_three]
  · intro i
    fin_cases i
    · show (1 - β) * ∑ j, epsx X 0 j * (epsI ε M).highestOther (epsm ε M β) 0 j ≤
        ∑ j, epsx X 0 j * (epsI ε M).val 0 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h00, h01]
      simp [epsx, epsI, epsV]
      linarith
    · show (1 - β) * ∑ j, epsx X 1 j * (epsI ε M).highestOther (epsm ε M β) 1 j ≤
        ∑ j, epsx X 1 j * (epsI ε M).val 1 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h11]
      simp [epsx, epsI, epsV]
      nlinarith
    · simp [Fin.sum_univ_two, epsx]
  · intro i _
    fin_cases i
    · show ∑ j, epsx X 0 j * (epsI ε M).val 0 j ≤
        (1 + β) * ∑ j, epsx X 0 j * (epsI ε M).highestOther (epsm ε M β) 0 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h00, h01]
      simp [epsx, epsI, epsV]
      nlinarith
    · show ∑ j, epsx X 1 j * (epsI ε M).val 1 j ≤
        (1 + β) * ∑ j, epsx X 1 j * (epsI ε M).highestOther (epsm ε M β) 1 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h11]
      simp [epsx, epsI, epsV]
      nlinarith
    · simp [Fin.sum_univ_two, epsx]

theorem solution (ε β M : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hM : 1 + ε ≤ M) (hM1 : 1 ≤ (1 - β) * M)
    (hD : ε + 2 * β - β ^ 2 ≤ 1 - β - (1 + ε) / M) :
    ∃ (I : Instance (Fin 3) (Fin 2)) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 2 → ℝ),
      I.M = M ∧ EdgeGadget I ε 0 1 (fun _ : Unit => (2 : Fin 3)) 0 1 ∧
      I.IsApproxEquilibrium β m x ∧ m 2 = (1 - β) * M ∧
      x 0 0 * I.highestOther m 0 0 = 1 - β := by
  set D := 1 - β - (1 + ε) / M with hDdef
  have hn : 0 < ε + 2 * β - β ^ 2 := by nlinarith
  have hDpos : 0 < D := by linarith
  set X := (ε + 2 * β - β ^ 2) / D with hXdef
  have hDX : D * X = ε + 2 * β - β ^ 2 := by rw [hXdef]; field_simp
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 1 := by rw [hXdef, div_le_one hDpos]; exact hD
  have hkey : (1 - β) * (1 - β + X) = 1 + ε + X * ((1 + ε) / M) := by
    rw [hDdef] at hDX; nlinarith
  refine ⟨epsI ε M, epsm ε M β, epsx X, rfl, ?_, eps_eq ε β M X hε hβ0 hβ1 hM hM1 hX0 hX1 hkey,
    by simp [epsm], ?_⟩
  · refine
      { c_inj := fun a b _ => Subsingleton.elim a b
        edge_ne_inc := by decide
        edge_ne_c := fun _ => by decide
        inc_ne_c := fun _ => by decide
        items_ne := by decide
        val_edge_edge := by simp [epsI, epsV]
        val_c_edge := fun _ => by simp [epsI, epsV]
        val_other_edge := ?_
        val_edge_inc := by simp [epsI, epsV]
        val_inc_inc := by simp [epsI, epsV]
        val_other_inc := ?_
        val_edge_rest := ?_
        val_inc_rest := ?_
        reserve_edge := rfl
        reserve_inc := rfl }
    · intro i h0 hc
      fin_cases i
      · exact absurd rfl h0
      · simp [epsI, epsV]
      · exact absurd rfl (hc ())
    · intro i h0 h1
      fin_cases i
      · exact absurd rfl h0
      · exact absurd rfl h1
      · simp [epsI, epsV]
    · intro j h0 h1
      fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl h1
    · intro j h1
      fin_cases j
      · simp [epsI, epsV]
      · exact absurd rfl h1
  · rw [eps_ho00 ε M β hε hM hβ1]; simp [epsx]
