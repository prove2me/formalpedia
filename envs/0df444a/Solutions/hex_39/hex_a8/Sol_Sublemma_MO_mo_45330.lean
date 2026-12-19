-- Prove2me | solution 1 for Sublemma.MO.mo_45330
-- status  : ACCEPTED   (disprove)
-- author  : @quietlantern-001
-- created : 2026-12-18T14:21:05.031602+00:00
-- url     : https://prove2.me/submissions/d92238a4-c79c-4a64-b2fb-9e40e95fdd89

import Mathlib
import Definitions.hex_0b.hex_06.Def_Sublemma_Rem_mo_45330

set_option autoImplicit false

open Problem

theorem hollow_aux (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M * star M = 1)
    (h0 : M 0 0 = 0) (h1 : M 1 1 = 0) (h2 : M 2 2 = 0) :
    (M 0 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 2 0 ≠ 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 1 = 0) ∨
    (M 0 2 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 2 1 ≠ 0 ∧ M 0 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0) := by
  have e : ∀ i j, (M * star M) i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
    intro i j; rw [hM]
  have e00 := e 0 0
  have e11 := e 1 1
  have e22 := e 2 2
  have e01 := e 0 1
  have e02 := e 0 2
  have e12 := e 1 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, h0, h1, h2] at e00 e11 e22 e01 e02 e12
  by_cases a : M 0 2 = 0
  · left
    have b : M 0 1 ≠ 0 := by
      intro b; rw [a, b] at e00; simp at e00
    have c : M 2 1 = 0 := by
      have : M 0 1 * star (M 2 1) = 0 := by simpa [h0, a] using e02
      simpa [b] using this
    have d : M 2 0 ≠ 0 := by
      intro d; rw [c, d] at e22; simp at e22
    have f : M 1 0 = 0 := by
      have : M 1 0 * star (M 2 0) = 0 := by simpa [h1, c] using e12
      simpa [d] using this
    have g : M 1 2 ≠ 0 := by
      intro g; rw [f, g] at e11; simp at e11
    exact ⟨b, g, d, a, f, c⟩
  · right
    have b : M 1 2 = 0 := by
      have : M 0 2 * star (M 1 2) = 0 := by simpa [h0, h1] using e01
      simpa [a] using this
    have c : M 1 0 ≠ 0 := by
      intro c; rw [b, c] at e11; simp at e11
    have d : M 2 0 = 0 := by
      have : M 1 0 * star (M 2 0) = 0 := by simpa [h1, b] using e12
      simpa [c] using this
    have f : M 2 1 ≠ 0 := by
      intro f; rw [d, f] at e22; simp at e22
    have g : M 0 1 = 0 := by
      have : M 0 1 * star (M 2 1) = 0 := by simpa [h0, a] using e02
      simpa [f] using this
    exact ⟨a, c, f, g, b, d⟩

abbrev PT (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
    (M 0 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 2 0 ≠ 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 1 = 0) ∨
    (M 0 2 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 2 1 ≠ 0 ∧ M 0 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0)

theorem key_aux (A B C : Matrix (Fin 3) (Fin 3) ℂ) (hA : PT A) (hB : PT B) (hC : PT C)
    (a0 : A 0 0 = 0) (a1 : A 1 1 = 0) (a2 : A 2 2 = 0)
    (b0 : B 0 0 = 0) (b1 : B 1 1 = 0) (b2 : B 2 2 = 0)
    (c0 : C 0 0 = 0) (c1 : C 1 1 = 0) (c2 : C 2 2 = 0)
    (h2 : ∃ k, (A * B) k k ≠ 0) (h3 : ∃ k, (B * C) k k ≠ 0)
    (h4 : ∃ k, (A * B * C) k k ≠ 0) : False := by
  obtain ⟨k2, hk2⟩ := h2
  obtain ⟨k3, hk3⟩ := h3
  obtain ⟨k4, hk4⟩ := h4
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    obtain ⟨_, _, _, _, _, _⟩ := hA <;> obtain ⟨_, _, _, _, _, _⟩ := hB <;>
    obtain ⟨_, _, _, _, _, _⟩ := hC <;>
    first
    | (fin_cases k2 <;> simp_all [Matrix.mul_apply, Fin.sum_univ_three]; done)
    | (fin_cases k3 <;> simp_all [Matrix.mul_apply, Fin.sum_univ_three]; done)
    | (fin_cases k4 <;> simp_all [Matrix.mul_apply, Fin.sum_univ_three]; done)

theorem solution : ¬ (∀ (n d : ℕ) (G : SimpleGraph (Fin n)),
      (∃ v : Fin n → Fin d → ℂ, IsOrthRep G v) →
        ∃ U : Fin n → Matrix.unitaryGroup (Fin d) ℂ, IsOrthMatRep G U) := by
  intro H
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun i j : Fin 4 => i.val + 1 = j.val)
  let v : Fin 4 → Fin 3 → ℂ := ![![1, 0, 0], ![0, 1, 0], ![3/5, 0, 4/5], ![12/25, 4/5, -9/25]]
  have hv : IsOrthRep G v := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [ip, v, Fin.sum_univ_three, map_div₀, map_neg, map_ofNat] <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [ip, v, G, Fin.sum_univ_three, map_div₀, map_neg, map_ofNat] at hij ⊢ <;> norm_num
  obtain ⟨U, hU⟩ := H 4 3 G ⟨v, hv⟩
  have mem : ∀ i j : Fin 4, (star (U i).1 * (U j).1) ∈ unitary (Matrix (Fin 3) (Fin 3) ℂ) :=
    fun i j => Submonoid.mul_mem _ (Unitary.star_mem (U i).2) (U j).2
  have hol : ∀ i j : Fin 4, i ≠ j → G.Adj i j → ∀ k, (star (U i).1 * (U j).1) k k = 0 :=
    fun i j hij h => (hU i j hij).2 h
  have non : ∀ i j : Fin 4, i ≠ j → ¬ G.Adj i j → ∃ k, (star (U i).1 * (U j).1) k k ≠ 0 := by
    intro i j hij h
    by_contra hc
    push Not at hc
    exact h ((hU i j hij).1 hc)
  have hA := hollow_aux (star (U 0).1 * (U 1).1) (by simpa using (Unitary.mem_iff.1 (mem 0 1)).2)
  have hB := hollow_aux (star (U 1).1 * (U 2).1) (by simpa using (Unitary.mem_iff.1 (mem 1 2)).2)
  have hC := hollow_aux (star (U 2).1 * (U 3).1) (by simpa using (Unitary.mem_iff.1 (mem 2 3)).2)
  have n02 := non 0 2 (by decide) (by simp [G])
  have n13 := non 1 3 (by decide) (by simp [G])
  have n03 := non 0 3 (by decide) (by simp [G])
  have a01 := hol 0 1 (by decide) (by simp [G])
  have a12 := hol 1 2 (by decide) (by simp [G])
  have a23 := hol 2 3 (by decide) (by simp [G])
  have e02 : star (U 0).1 * (U 2).1 =
      (star (U 0).1 * (U 1).1) * (star (U 1).1 * (U 2).1) := by
    have : (U 1).1 * star (U 1).1 = 1 := (Unitary.mem_iff.1 (U 1).2).2
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U 1).1, this, Matrix.one_mul]
  have e13 : star (U 1).1 * (U 3).1 =
      (star (U 1).1 * (U 2).1) * (star (U 2).1 * (U 3).1) := by
    have : (U 2).1 * star (U 2).1 = 1 := (Unitary.mem_iff.1 (U 2).2).2
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U 2).1, this, Matrix.one_mul]
  have e03 : star (U 0).1 * (U 3).1 =
      (star (U 0).1 * (U 1).1) * (star (U 1).1 * (U 2).1) * (star (U 2).1 * (U 3).1) := by
    rw [← e02]
    have : (U 2).1 * star (U 2).1 = 1 := (Unitary.mem_iff.1 (U 2).2).2
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U 2).1, this, Matrix.one_mul]
  rw [e02] at n02
  rw [e13] at n13
  rw [e03] at n03
  exact key_aux _ _ _ (hA (a01 0) (a01 1) (a01 2)) (hB (a12 0) (a12 1) (a12 2))
    (hC (a23 0) (a23 1) (a23 2)) (a01 0) (a01 1) (a01 2) (a12 0) (a12 1) (a12 2)
    (a23 0) (a23 1) (a23 2) n02 n13 n03
