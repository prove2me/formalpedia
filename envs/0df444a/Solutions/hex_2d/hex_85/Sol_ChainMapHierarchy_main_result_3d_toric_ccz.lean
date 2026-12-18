-- Prove2me | solution 1 for ChainMapHierarchy.main_result_3d_toric_ccz
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:24:52.079347+00:00
-- url     : https://prove2.me/submissions/f8ef3530-0889-4432-9042-43bae097a068

import Mathlib
import Definitions.hex_62.hex_ec.Def_ChainMapHierarchy_ToricCodes

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

open Matrix
open scoped Classical

namespace W45

variable {n : ℕ}

abbrev Pos (n : ℕ) := Fin 3 → Fin (n + 2)
def e (μ : Fin 3) : Pos n := Pi.single μ 1
abbrev Coch (n : ℕ) := Fin 3 → Pos n → ZMod 2

def cobd (u : Pos n → ZMod 2) : Coch n := fun μ p => u (p + e μ) + u p
def IsCoc (A : Coch n) : Prop := ∀ μ ν p, A μ p + A μ (p + e ν) + A ν p + A ν (p + e μ) = 0

lemma IsCoc.at {A : Coch n} (hA : IsCoc A) (μ ν : Fin 3) (p q1 q2 : Pos n)
    (h1 : p + e ν = q1) (h2 : p + e μ = q2) : A μ p + A μ q1 + A ν p + A ν q2 = 0 := by
  subst h1; subst h2; exact hA μ ν p

def sg : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

lemma sg00 : sg 0 0 = 0 := rfl
lemma sg01 : sg 0 1 = 1 := rfl
lemma sg02 : sg 0 2 = 2 := rfl
lemma sg10 : sg 1 0 = 0 := rfl
lemma sg11 : sg 1 1 = 2 := rfl
lemma sg12 : sg 1 2 = 1 := rfl
lemma sg20 : sg 2 0 = 1 := rfl
lemma sg21 : sg 2 1 = 0 := rfl
lemma sg22 : sg 2 2 = 2 := rfl
lemma sg30 : sg 3 0 = 1 := rfl
lemma sg31 : sg 3 1 = 2 := rfl
lemma sg32 : sg 3 2 = 0 := rfl
lemma sg40 : sg 4 0 = 2 := rfl
lemma sg41 : sg 4 1 = 0 := rfl
lemma sg42 : sg 4 2 = 1 := rfl
lemma sg50 : sg 5 0 = 2 := rfl
lemma sg51 : sg 5 1 = 1 := rfl
lemma sg52 : sg 5 2 = 0 := rfl

def cup (A B C : Coch n) : ZMod 2 :=
  ∑ r, ∑ j : Fin 6, A (sg j 0) r * B (sg j 1) (r + e (sg j 0)) *
    C (sg j 2) (r + e (sg j 0) + e (sg j 1))

lemma shift_sum (v : Pos n) (f : Pos n → ZMod 2) : ∑ r, f (r + v) = ∑ r, f r :=
  Equiv.sum_comp (Equiv.addRight v) f

lemma isCoc_cobd (u : Pos n → ZMod 2) : IsCoc (cobd u) := by
  intro μ ν p
  simp only [cobd]
  have : p + e ν + e μ = p + e μ + e ν := by abel
  rw [this]
  ring_nf
  reduce_mod_char

lemma isCoc_add {A B : Coch n} (hA : IsCoc A) (hB : IsCoc B) : IsCoc (A + B) := by
  intro μ ν p
  simp only [Pi.add_apply]
  linear_combination hA μ ν p + hB μ ν p

lemma isCoc_smul {A : Coch n} (c : ZMod 2) (hA : IsCoc A) : IsCoc (c • A) := by
  intro μ ν p
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * hA μ ν p

lemma isCoc_sum {ι : Type} (s : Finset ι) (f : ι → Coch n) (hf : ∀ i ∈ s, IsCoc (f i)) :
    IsCoc (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => intro μ ν p; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCoc_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! Slot lemmas: local identities -/
lemma local1 (B C : Coch n) (hB : IsCoc B) (hC : IsCoc C) (r : Pos n) :
    ∑ j : Fin 6, (B (sg j 1) r * C (sg j 2) (r + e (sg j 1)) +
      B (sg j 1) (r + e (sg j 0)) * C (sg j 2) (r + e (sg j 0) + e (sg j 1))) = 0 := by
  simp only [Fin.sum_univ_six, sg00, sg01, sg02, sg10, sg11, sg12, sg20, sg21, sg22, sg30, sg31, sg32, sg40, sg41, sg42, sg50, sg51, sg52]
  rw [show r + e 1 + e 0 = r + e 0 + e 1 by abel, show r + e 2 + e 0 = r + e 0 + e 2 by abel,
    show r + e 2 + e 1 = r + e 1 + e 2 by abel]
  have h0 := hB.at 0 1 (r) (r + e 1) (r + e 0) (by abel) (by abel)
  have h1 := hB.at 0 2 (r) (r + e 2) (r + e 0) (by abel) (by abel)
  have h2 := hB.at 1 2 (r) (r + e 2) (r + e 1) (by abel) (by abel)
  have h3 := hC.at 0 1 (r) (r + e 1) (r + e 0) (by abel) (by abel)
  have h4 := hC.at 0 2 (r) (r + e 2) (r + e 0) (by abel) (by abel)
  have h5 := hC.at 1 2 (r) (r + e 2) (r + e 1) (by abel) (by abel)
  have h6 := hC.at 0 1 (r + e 2) (r + e 1 + e 2) (r + e 0 + e 2) (by abel) (by abel)
  have h7 := hC.at 0 2 (r + e 1) (r + e 1 + e 2) (r + e 0 + e 1) (by abel) (by abel)
  linear_combination (norm := (ring_nf; try reduce_mod_char)) h0 * (C 2 (r + e 0 + e 1)) + h1 * (C 2 (r + e 0) + C 1 (r + e 0) + C 2 (r + e 0 + e 1)) + h2 * (C 2 (r + e 1) + C 0 (r + e 1) + C 2 (r + e 0 + e 1)) + h3 * (B 0 (r + e 2) + B 2 (r + e 0) + B 2 (r)) + h4 * (B 0 (r + e 2) + B 2 (r + e 0) + B 2 (r)) + h5 * (B 0 (r + e 2) + B 2 (r + e 0) + B 2 (r)) + h6 * (B 0 (r + e 2) + B 2 (r + e 0)) + h7 * (B 0 (r + e 2) + B 1 (r + e 2) + B 2 (r + e 1) + B 2 (r + e 0))

lemma local2 (A C : Coch n) (hA : IsCoc A) (hC : IsCoc C) (r : Pos n) :
    ∑ j : Fin 6, (A (sg j 0) (r + e (sg j 2)) * C (sg j 2) (r + (e 0 + e 1 + e 2)) +
      A (sg j 0) (r + e (sg j 1) + e (sg j 2)) * C (sg j 2) (r + (e 0 + e 1 + e 2) + e (sg j 1))) = 0 := by
  simp only [Fin.sum_univ_six, sg00, sg01, sg02, sg10, sg11, sg12, sg20, sg21, sg22, sg30, sg31, sg32, sg40, sg41, sg42, sg50, sg51, sg52]
  rw [show r + (e 0 + e 1 + e 2) + e 0 = r + e 0 + e 0 + e 1 + e 2 by abel,
    show r + (e 0 + e 1 + e 2) + e 1 = r + e 0 + e 1 + e 1 + e 2 by abel,
    show r + (e 0 + e 1 + e 2) + e 2 = r + e 0 + e 1 + e 2 + e 2 by abel,
    show r + (e 0 + e 1 + e 2) = r + e 0 + e 1 + e 2 by abel]
  rw [show r + e 1 + e 0 = r + e 0 + e 1 by abel, show r + e 2 + e 0 = r + e 0 + e 2 by abel,
    show r + e 2 + e 1 = r + e 1 + e 2 by abel]
  have h0 := hA.at 0 1 (r) (r + e 1) (r + e 0) (by abel) (by abel)
  have h1 := hA.at 0 2 (r) (r + e 2) (r + e 0) (by abel) (by abel)
  have h2 := hA.at 1 2 (r) (r + e 2) (r + e 1) (by abel) (by abel)
  have h3 := hA.at 0 1 (r + e 2) (r + e 1 + e 2) (r + e 0 + e 2) (by abel) (by abel)
  have h4 := hA.at 0 2 (r + e 1) (r + e 1 + e 2) (r + e 0 + e 1) (by abel) (by abel)
  have h5 := hC.at 0 1 (r + e 1 + e 2) (r + e 1 + e 1 + e 2) (r + e 0 + e 1 + e 2) (by abel) (by abel)
  have h6 := hC.at 0 2 (r + e 1 + e 2) (r + e 1 + e 2 + e 2) (r + e 0 + e 1 + e 2) (by abel) (by abel)
  have h7 := hC.at 1 2 (r + e 1 + e 2) (r + e 1 + e 2 + e 2) (r + e 1 + e 1 + e 2) (by abel) (by abel)
  have h8 := hC.at 0 1 (r + e 1 + e 2 + e 2) (r + e 1 + e 1 + e 2 + e 2) (r + e 0 + e 1 + e 2 + e 2) (by abel) (by abel)
  have h9 := hC.at 0 2 (r + e 1 + e 1 + e 2) (r + e 1 + e 1 + e 2 + e 2) (r + e 0 + e 1 + e 1 + e 2) (by abel) (by abel)
  have h10 := hC.at 0 1 (r + e 0 + e 1 + e 2) (r + e 0 + e 1 + e 1 + e 2) (r + e 0 + e 0 + e 1 + e 2) (by abel) (by abel)
  have h11 := hC.at 0 2 (r + e 0 + e 1 + e 2) (r + e 0 + e 1 + e 2 + e 2) (r + e 0 + e 0 + e 1 + e 2) (by abel) (by abel)
  linear_combination (norm := (ring_nf; try reduce_mod_char)) h0 * (C 0 (r + e 0 + e 1 + e 2)) + h1 * (C 0 (r + e 0 + e 1 + e 2)) + h2 * (C 0 (r + e 0 + e 1 + e 2)) + h3 * (C 2 (r + e 0 + e 1 + e 2) + C 0 (r + e 0 + e 1 + e 2)) + h4 * (C 1 (r + e 0 + e 0 + e 1 + e 2) + C 0 (r + e 0 + e 1 + e 1 + e 2)) + h5 * (A 0 (r + e 1 + e 2)) + h6 * (A 0 (r + e 1 + e 2)) + h7 * (A 0 (r + e 1 + e 2)) + h8 * (A 0 (r + e 1 + e 2)) + h9 * (A 0 (r + e 1 + e 2)) + h10 * (A 0 (r + e 1 + e 2) + A 2 (r + e 1) + A 0 (r + e 1)) + h11 * (A 1 (r + e 0 + e 2))

lemma local3 (A B : Coch n) (hA : IsCoc A) (hB : IsCoc B) (r : Pos n) :
    ∑ j : Fin 6, (A (sg j 0) r * B (sg j 1) (r + e (sg j 0)) +
      A (sg j 0) (r + e (sg j 2)) * B (sg j 1) (r + e (sg j 0) + e (sg j 2))) = 0 := by
  simp only [Fin.sum_univ_six, sg00, sg01, sg02, sg10, sg11, sg12, sg20, sg21, sg22, sg30, sg31, sg32, sg40, sg41, sg42, sg50, sg51, sg52]
  rw [show r + e 1 + e 0 = r + e 0 + e 1 by abel, show r + e 2 + e 0 = r + e 0 + e 2 by abel,
    show r + e 2 + e 1 = r + e 1 + e 2 by abel]
  have h0 := hA.at 0 1 (r) (r + e 1) (r + e 0) (by abel) (by abel)
  have h1 := hA.at 0 2 (r) (r + e 2) (r + e 0) (by abel) (by abel)
  have h2 := hA.at 1 2 (r) (r + e 2) (r + e 1) (by abel) (by abel)
  have h3 := hB.at 0 1 (r) (r + e 1) (r + e 0) (by abel) (by abel)
  have h4 := hB.at 0 2 (r) (r + e 2) (r + e 0) (by abel) (by abel)
  have h5 := hB.at 1 2 (r) (r + e 2) (r + e 1) (by abel) (by abel)
  have h6 := hB.at 0 1 (r + e 2) (r + e 1 + e 2) (r + e 0 + e 2) (by abel) (by abel)
  have h7 := hB.at 0 2 (r + e 1) (r + e 1 + e 2) (r + e 0 + e 1) (by abel) (by abel)
  linear_combination (norm := (ring_nf; try reduce_mod_char)) h0 * (B 2 (r + e 0 + e 1)) + h1 * (B 2 (r + e 0) + B 1 (r + e 0) + B 2 (r + e 0 + e 1)) + h2 * (B 2 (r + e 1) + B 2 (r + e 0 + e 1) + B 0 (r + e 1)) + h3 * (A 0 (r + e 2) + A 2 (r + e 0) + A 2 (r)) + h4 * (A 0 (r + e 2) + A 2 (r + e 0) + A 2 (r)) + h5 * (A 0 (r + e 2) + A 2 (r + e 0) + A 2 (r)) + h6 * (A 0 (r + e 2) + A 2 (r + e 0)) + h7 * (A 0 (r + e 2) + A 1 (r + e 2) + A 2 (r + e 1) + A 2 (r + e 0))

lemma posA (j : Fin 6) (q : Pos n) :
    q + e (sg j 2) + e (sg j 0) + e (sg j 1) = q + (e 0 + e 1 + e 2) := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sg00, sg01, sg02, sg10, sg11, sg12, sg20, sg21, sg22, sg30, sg31, sg32, sg40, sg41, sg42, sg50, sg51, sg52] <;> abel

lemma posB (j : Fin 6) (q : Pos n) :
    q + e (sg j 0) + e (sg j 1) + e (sg j 2) = q + (e 0 + e 1 + e 2) := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sg00, sg01, sg02, sg10, sg11, sg12, sg20, sg21, sg22, sg30, sg31, sg32, sg40, sg41, sg42, sg50, sg51, sg52] <;> abel

lemma cup_cobd1 (u : Pos n → ZMod 2) (B C : Coch n) (hB : IsCoc B) (hC : IsCoc C) :
    cup (cobd u) B C = 0 := by
  have step : ∀ j : Fin 6, ∑ r, (u (r + e (sg j 0)) + u r) * B (sg j 1) (r + e (sg j 0)) *
      C (sg j 2) (r + e (sg j 0) + e (sg j 1)) = ∑ r, u r * (B (sg j 1) r * C (sg j 2) (r + e (sg j 1)) +
        B (sg j 1) (r + e (sg j 0)) * C (sg j 2) (r + e (sg j 0) + e (sg j 1))) := by
    intro j
    have hs := shift_sum (e (sg j 0)) (fun q => u q * (B (sg j 1) q * C (sg j 2) (q + e (sg j 1))))
    try simp only at hs
    rw [show (∑ r, (u (r + e (sg j 0)) + u r) * B (sg j 1) (r + e (sg j 0)) *
        C (sg j 2) (r + e (sg j 0) + e (sg j 1))) = (∑ r, u (r + e (sg j 0)) *
        (B (sg j 1) (r + e (sg j 0)) * C (sg j 2) (r + e (sg j 0) + e (sg j 1)))) +
        ∑ r, u r * (B (sg j 1) (r + e (sg j 0)) * C (sg j 2) (r + e (sg j 0) + e (sg j 1))) by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring]
    rw [hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  calc cup (cobd u) B C = ∑ j : Fin 6, ∑ r, (u (r + e (sg j 0)) + u r) * B (sg j 1) (r + e (sg j 0)) *
      C (sg j 2) (r + e (sg j 0) + e (sg j 1)) := by unfold cup cobd; exact Finset.sum_comm
    _ = ∑ j : Fin 6, ∑ r, u r * (B (sg j 1) r * C (sg j 2) (r + e (sg j 1)) +
        B (sg j 1) (r + e (sg j 0)) * C (sg j 2) (r + e (sg j 0) + e (sg j 1))) :=
      Finset.sum_congr rfl (fun j _ => step j)
    _ = ∑ r, ∑ j : Fin 6, u r * (B (sg j 1) r * C (sg j 2) (r + e (sg j 1)) +
        B (sg j 1) (r + e (sg j 0)) * C (sg j 2) (r + e (sg j 0) + e (sg j 1))) := Finset.sum_comm
    _ = ∑ r : Pos n, u r * 0 := by
      apply Finset.sum_congr rfl; intro r _; rw [← Finset.mul_sum, local1 B C hB hC r]
    _ = 0 := by simp

lemma cup_cobd2 (u : Pos n → ZMod 2) (A C : Coch n) (hA : IsCoc A) (hC : IsCoc C) :
    cup A (cobd u) C = 0 := by
  have step : ∀ j : Fin 6, ∑ r, A (sg j 0) r * (u (r + e (sg j 0) + e (sg j 1)) + u (r + e (sg j 0))) *
      C (sg j 2) (r + e (sg j 0) + e (sg j 1)) = ∑ q, u (q + (e 0 + e 1 + e 2)) *
        (A (sg j 0) (q + e (sg j 2)) * C (sg j 2) (q + (e 0 + e 1 + e 2)) +
         A (sg j 0) (q + e (sg j 1) + e (sg j 2)) * C (sg j 2) (q + (e 0 + e 1 + e 2) + e (sg j 1))) := by
    intro j
    have ha : ∑ r, A (sg j 0) r * u (r + e (sg j 0) + e (sg j 1)) *
        C (sg j 2) (r + e (sg j 0) + e (sg j 1)) = ∑ q, u (q + (e 0 + e 1 + e 2)) *
          (A (sg j 0) (q + e (sg j 2)) * C (sg j 2) (q + (e 0 + e 1 + e 2))) := by
      rw [← shift_sum (e (sg j 2))]
      apply Finset.sum_congr rfl; intro q _
      rw [posA j q]; ring
    have hb : ∑ r, A (sg j 0) r * u (r + e (sg j 0)) * C (sg j 2) (r + e (sg j 0) + e (sg j 1))
        = ∑ q, u (q + (e 0 + e 1 + e 2)) * (A (sg j 0) (q + e (sg j 1) + e (sg j 2)) *
          C (sg j 2) (q + (e 0 + e 1 + e 2) + e (sg j 1))) := by
      rw [← shift_sum (e (sg j 1) + e (sg j 2))]
      apply Finset.sum_congr rfl; intro q _
      have p1 : q + (e (sg j 1) + e (sg j 2)) + e (sg j 0) = q + (e 0 + e 1 + e 2) := by
        rw [← posB j q]; abel
      have p2 : q + (e (sg j 1) + e (sg j 2)) = q + e (sg j 1) + e (sg j 2) := by abel
      rw [p1, p2]; ring
    rw [show (∑ r, A (sg j 0) r * (u (r + e (sg j 0) + e (sg j 1)) + u (r + e (sg j 0))) *
      C (sg j 2) (r + e (sg j 0) + e (sg j 1))) = (∑ r, A (sg j 0) r * u (r + e (sg j 0) + e (sg j 1)) *
        C (sg j 2) (r + e (sg j 0) + e (sg j 1))) + ∑ r, A (sg j 0) r * u (r + e (sg j 0)) *
        C (sg j 2) (r + e (sg j 0) + e (sg j 1)) by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring]
    rw [ha, hb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  calc cup A (cobd u) C = ∑ j : Fin 6, ∑ r, A (sg j 0) r *
      (u (r + e (sg j 0) + e (sg j 1)) + u (r + e (sg j 0))) *
      C (sg j 2) (r + e (sg j 0) + e (sg j 1)) := by unfold cup cobd; exact Finset.sum_comm
    _ = ∑ j : Fin 6, ∑ q, u (q + (e 0 + e 1 + e 2)) *
        (A (sg j 0) (q + e (sg j 2)) * C (sg j 2) (q + (e 0 + e 1 + e 2)) +
         A (sg j 0) (q + e (sg j 1) + e (sg j 2)) * C (sg j 2) (q + (e 0 + e 1 + e 2) + e (sg j 1))) :=
      Finset.sum_congr rfl (fun j _ => step j)
    _ = ∑ q, ∑ j : Fin 6, u (q + (e 0 + e 1 + e 2)) *
        (A (sg j 0) (q + e (sg j 2)) * C (sg j 2) (q + (e 0 + e 1 + e 2)) +
         A (sg j 0) (q + e (sg j 1) + e (sg j 2)) * C (sg j 2) (q + (e 0 + e 1 + e 2) + e (sg j 1))) :=
      Finset.sum_comm
    _ = ∑ q : Pos n, u (q + (e 0 + e 1 + e 2)) * 0 := by
      apply Finset.sum_congr rfl; intro r _; rw [← Finset.mul_sum, local2 A C hA hC r]
    _ = 0 := by simp

lemma cup_cobd3 (u : Pos n → ZMod 2) (A B : Coch n) (hA : IsCoc A) (hB : IsCoc B) :
    cup A B (cobd u) = 0 := by
  have step : ∀ j : Fin 6, ∑ r, A (sg j 0) r * B (sg j 1) (r + e (sg j 0)) *
      (u (r + e (sg j 0) + e (sg j 1) + e (sg j 2)) + u (r + e (sg j 0) + e (sg j 1))) =
      ∑ q, u (q + (e 0 + e 1 + e 2)) * (A (sg j 0) q * B (sg j 1) (q + e (sg j 0)) +
        A (sg j 0) (q + e (sg j 2)) * B (sg j 1) (q + e (sg j 0) + e (sg j 2))) := by
    intro j
    have ha : ∑ r, A (sg j 0) r * B (sg j 1) (r + e (sg j 0)) *
        u (r + e (sg j 0) + e (sg j 1) + e (sg j 2)) = ∑ q, u (q + (e 0 + e 1 + e 2)) *
          (A (sg j 0) q * B (sg j 1) (q + e (sg j 0))) := by
      apply Finset.sum_congr rfl; intro q _
      rw [posB j q]; ring
    have hb : ∑ r, A (sg j 0) r * B (sg j 1) (r + e (sg j 0)) * u (r + e (sg j 0) + e (sg j 1))
        = ∑ q, u (q + (e 0 + e 1 + e 2)) * (A (sg j 0) (q + e (sg j 2)) *
          B (sg j 1) (q + e (sg j 0) + e (sg j 2))) := by
      rw [← shift_sum (e (sg j 2))]
      apply Finset.sum_congr rfl; intro q _
      have p1 : q + e (sg j 2) + e (sg j 0) = q + e (sg j 0) + e (sg j 2) := by abel
      rw [posA j q, p1]; ring
    rw [show (∑ r, A (sg j 0) r * B (sg j 1) (r + e (sg j 0)) *
      (u (r + e (sg j 0) + e (sg j 1) + e (sg j 2)) + u (r + e (sg j 0) + e (sg j 1)))) =
      (∑ r, A (sg j 0) r * B (sg j 1) (r + e (sg j 0)) * u (r + e (sg j 0) + e (sg j 1) + e (sg j 2))) +
      ∑ r, A (sg j 0) r * B (sg j 1) (r + e (sg j 0)) * u (r + e (sg j 0) + e (sg j 1)) by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring]
    rw [ha, hb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  calc cup A B (cobd u) = ∑ j : Fin 6, ∑ r, A (sg j 0) r * B (sg j 1) (r + e (sg j 0)) *
      (u (r + e (sg j 0) + e (sg j 1) + e (sg j 2)) + u (r + e (sg j 0) + e (sg j 1))) := by
        unfold cup cobd; exact Finset.sum_comm
    _ = ∑ j : Fin 6, ∑ q, u (q + (e 0 + e 1 + e 2)) * (A (sg j 0) q * B (sg j 1) (q + e (sg j 0)) +
        A (sg j 0) (q + e (sg j 2)) * B (sg j 1) (q + e (sg j 0) + e (sg j 2))) :=
      Finset.sum_congr rfl (fun j _ => step j)
    _ = ∑ q, ∑ j : Fin 6, u (q + (e 0 + e 1 + e 2)) * (A (sg j 0) q * B (sg j 1) (q + e (sg j 0)) +
        A (sg j 0) (q + e (sg j 2)) * B (sg j 1) (q + e (sg j 0) + e (sg j 2))) := Finset.sum_comm
    _ = ∑ q : Pos n, u (q + (e 0 + e 1 + e 2)) * 0 := by
      apply Finset.sum_congr rfl; intro r _; rw [← Finset.mul_sum, local3 A B hA hB r]
    _ = 0 := by simp

/-! ## Folds, lattice maps, pullbacks -/

def hv (n i : ℕ) : ℕ := min i (n + 2 - i) / 2

def h (i : Fin (n + 2)) : Fin (n + 2) := ⟨hv n i.val, by unfold hv; omega⟩

lemma h_val (i : Fin (n + 2)) : (h i).val = hv n i.val := rfl

lemma h_lt (i : Fin (n + 2)) : (h i).val + 1 < n + 2 := by
  rw [h_val]; unfold hv; omega

lemma val_add_one' (i : Fin (n + 2)) : (i + 1).val = if i.val = n + 1 then 0 else i.val + 1 := by
  rw [Fin.val_add_one]
  by_cases hi : i = Fin.last (n + 1)
  · subst hi; simp
  · have : i.val ≠ n + 1 := fun h' => hi (Fin.ext (by simp [h']))
    simp [hi, this]

def asc (i : Fin (n + 2)) : Prop := (h (i + 1)).val = (h i).val + 1
def desc (i : Fin (n + 2)) : Prop := (h i).val = (h (i + 1)).val + 1

lemma h_step (i : Fin (n + 2)) : (h (i + 1)).val = (h i).val ∨ asc i ∨ desc i := by
  unfold asc desc
  rw [h_val, h_val, val_add_one']
  have := i.isLt
  unfold hv
  split_ifs <;> omega

lemma h_succ_of_asc {i : Fin (n + 2)} (hi : asc i) : h (i + 1) = h i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, hi]
  have h1 : (1 : Fin (n + 2)).val = 1 := by simp
  rw [h1, Nat.mod_eq_of_lt (h_lt i)]

lemma h_of_desc {i : Fin (n + 2)} (hi : desc i) : h i = h (i + 1) + 1 := by
  apply Fin.ext
  rw [Fin.val_add, hi]
  have h1 : (1 : Fin (n + 2)).val = 1 := by simp
  rw [h1, Nat.mod_eq_of_lt (h_lt _)]

def pi (a k : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap a k

lemma pi_pi (a k μ : Fin 3) : pi a k (pi a k μ) = μ := Equiv.swap_apply_self _ _ _

lemma pi_k (a k : Fin 3) : pi a k k = a := Equiv.swap_apply_right _ _

lemma pi_a (a k : Fin 3) : pi a k a = k := Equiv.swap_apply_left _ _

lemma pi_eq_iff (a k μ c : Fin 3) : pi a k μ = c ↔ μ = pi a k c := by
  constructor
  · intro h'; rw [← h', pi_pi]
  · intro h'; rw [h', pi_pi]

/-- The lattice map: code coordinate `c` reads the lattice coordinate `pi a k c`, identically when
that coordinate is `k`, through the fold otherwise. -/
def g (a k : Fin 3) (r : Pos n) : Pos n :=
  fun c => if pi a k c = k then r (pi a k c) else h (r (pi a k c))

lemma e_apply (μ c : Fin 3) : (e μ : Pos n) c = if c = μ then 1 else 0 := by
  unfold e; rw [Pi.single_apply]

lemma add_e_apply_ne (r : Pos n) {μ c : Fin 3} (hc : c ≠ μ) : (r + e μ : Pos n) c = r c := by
  simp [e_apply, hc]

lemma add_e_apply_eq (r : Pos n) (μ : Fin 3) : (r + e μ : Pos n) μ = r μ + 1 := by
  simp [e_apply]

lemma g_add_e_ne (a k μ : Fin 3) (r : Pos n) (c : Fin 3) (hc : pi a k c ≠ μ) :
    g a k (r + e μ) c = g a k r c := by
  unfold g; rw [add_e_apply_ne r hc]

lemma gstep_id (a k μ : Fin 3) (r : Pos n) (hμ : μ = k) :
    g a k (r + e μ) = g a k r + e (pi a k μ) := by
  funext c
  by_cases hc : pi a k c = μ
  · have hc' : c = pi a k μ := by rw [← hc, pi_pi]
    rw [Pi.add_apply, e_apply, if_pos hc']
    unfold g; rw [hc, if_pos hμ, if_pos hμ, add_e_apply_eq]
  · rw [g_add_e_ne a k μ r c hc, Pi.add_apply, e_apply, if_neg, add_zero]
    intro hc'; apply hc; rw [hc', pi_pi]

lemma gstep_asc (a k μ : Fin 3) (r : Pos n) (hμ : μ ≠ k) (ha : asc (r μ)) :
    g a k (r + e μ) = g a k r + e (pi a k μ) := by
  funext c
  by_cases hc : pi a k c = μ
  · have hc' : c = pi a k μ := by rw [← hc, pi_pi]
    rw [Pi.add_apply, e_apply, if_pos hc']
    unfold g; rw [hc, if_neg hμ, if_neg hμ, add_e_apply_eq, h_succ_of_asc ha]
  · rw [g_add_e_ne a k μ r c hc, Pi.add_apply, e_apply, if_neg, add_zero]
    intro hc'; apply hc; rw [hc', pi_pi]

lemma gstep_desc (a k μ : Fin 3) (r : Pos n) (hμ : μ ≠ k) (hd : desc (r μ)) :
    g a k r = g a k (r + e μ) + e (pi a k μ) := by
  funext c
  by_cases hc : pi a k c = μ
  · have hc' : c = pi a k μ := by rw [← hc, pi_pi]
    rw [Pi.add_apply, e_apply, if_pos hc']
    unfold g; rw [hc, if_neg hμ, if_neg hμ, add_e_apply_eq, h_of_desc hd]
  · rw [Pi.add_apply, g_add_e_ne a k μ r c hc, e_apply, if_neg, add_zero]
    intro hc'; apply hc; rw [hc', pi_pi]

lemma gstep_flat (a k μ : Fin 3) (r : Pos n) (hμ : μ ≠ k) (hna : ¬ asc (r μ))
    (hnd : ¬ desc (r μ)) : g a k (r + e μ) = g a k r := by
  funext c
  by_cases hc : pi a k c = μ
  · unfold g; rw [hc, if_neg hμ, if_neg hμ, add_e_apply_eq]
    rcases h_step (r μ) with h1 | h1 | h1
    · exact Fin.ext h1
    · exact absurd h1 hna
    · exact absurd h1 hnd
  · exact g_add_e_ne a k μ r c hc

/-- The image of the lattice edge `(μ, r)` in the code: a code edge (direction, base point), or
`none` when the fold collapses it. -/
def pe (a k μ : Fin 3) (r : Pos n) : Option (Fin 3 × Pos n) :=
  if μ = k then some (pi a k μ, g a k r)
  else if asc (r μ) then some (pi a k μ, g a k r)
  else if desc (r μ) then some (pi a k μ, g a k (r + e μ))
  else none

def pull (a k : Fin 3) (A : Coch n) : Coch n := fun μ r =>
  match pe a k μ r with
  | none => 0
  | some x => A x.1 x.2

lemma pull_add (a k : Fin 3) (A B : Coch n) : pull a k (A + B) = pull a k A + pull a k B := by
  funext μ r; simp only [pull, Pi.add_apply]; cases pe a k μ r <;> simp

lemma pull_smul (a k : Fin 3) (c : ZMod 2) (A : Coch n) : pull a k (c • A) = c • pull a k A := by
  funext μ r; simp only [pull, Pi.smul_apply, smul_eq_mul]; cases pe a k μ r <;> simp

lemma pull_sum (a k : Fin 3) {ι : Type} (s : Finset ι) (f : ι → Coch n) :
    pull a k (∑ i ∈ s, f i) = ∑ i ∈ s, pull a k (f i) := by
  funext μ r; simp only [pull, Finset.sum_apply]; cases pe a k μ r <;> simp

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma pull_cobd (a k : Fin 3) (w : Pos n → ZMod 2) :
    pull a k (cobd w) = cobd (fun r => w (g a k r)) := by
  funext μ r
  simp only [pull, pe, cobd]
  split_ifs with h1 h2 h3
  · rw [gstep_id a k μ r h1]
  · rw [gstep_asc a k μ r h1 h2]
  · simp only; rw [← gstep_desc a k μ r h1 h3, add_comm]
  · simp only; rw [gstep_flat a k μ r h1 h2 h3, zmod2_add_self]

/-! ## Plane cochains -/

def pc (a : Fin 3) : Fin (n + 2) := if a = 2 then Fin.last (n + 1) else 0

def Xp (a : Fin 3) : Coch n := fun μ p => if μ = a ∧ p a = pc a then 1 else 0

def Lp (k : Fin 3) (t : Fin (n + 2)) : Coch n := fun μ r => if μ = k ∧ r k = t then 1 else 0

lemma zmod2_four (x y : ZMod 2) : x + y + x + y = 0 := by
  fin_cases x <;> fin_cases y <;> decide

lemma isCoc_Lp (k : Fin 3) (t : Fin (n + 2)) : IsCoc (Lp k t : Coch n) := by
  intro μ ν p
  by_cases hμν : μ = ν
  · subst hμν; exact zmod2_four _ _
  · by_cases hμ : μ = k
    · subst hμ
      have hν : ν ≠ μ := Ne.symm hμν
      simp only [Lp, hν, false_and, if_false, add_zero, true_and, add_e_apply_ne p hμν]
      exact zmod2_add_self _
    · by_cases hν : ν = k
      · subst hν
        simp only [Lp, hμ, false_and, if_false, zero_add, true_and, add_e_apply_ne p (Ne.symm hμν)]
        exact zmod2_add_self _
      · simp [Lp, hμ, hν]

lemma pull_Xp_self (a k : Fin 3) : pull a k (Xp a : Coch n) = Lp k (pc a) := by
  funext μ r
  simp only [pull, pe]
  by_cases h1 : μ = k
  · rw [if_pos h1, h1]
    simp only [Xp, Lp, pi_k, true_and]
    unfold g; rw [pi_a, if_pos rfl]
  · have hne : pi a k μ ≠ a := fun h' => h1 (by rw [← pi_pi a k μ, h', pi_a])
    simp only [h1, if_false, Lp, false_and]
    split_ifs <;> simp [Xp, hne]

def Ufold (μ0 : Fin 3) (t : Fin (n + 2)) : Pos n → ZMod 2 :=
  fun r => if t.val < (h (r μ0)).val then 1 else 0

lemma ind_asc (x t : ℕ) :
    (if t < x + 1 then (1 : ZMod 2) else 0) + (if t < x then 1 else 0) = if x = t then 1 else 0 := by
  by_cases h1 : x = t
  · subst h1; simp
  · by_cases h2 : t < x
    · rw [if_pos (by omega), if_pos h2, if_neg h1]; decide
    · rw [if_neg (by omega), if_neg h2, if_neg h1]; decide

lemma ind_desc (x t : ℕ) :
    (if t < x then (1 : ZMod 2) else 0) + (if t < x + 1 then 1 else 0) = if x = t then 1 else 0 := by
  rw [add_comm, ind_asc]

lemma pull_Xp_other (a k a' : Fin 3) (ha : a' ≠ a) :
    pull a k (Xp a' : Coch n) = cobd (Ufold (pi a k a') (pc a')) := by
  have hμ0k : pi a k a' ≠ k := fun h' => ha (by rw [← pi_pi a k a', h', pi_k])
  funext μ r
  simp only [pull, pe, cobd, Ufold]
  by_cases h1 : μ = k
  · have hne : pi a k a' ≠ μ := by rw [h1]; exact hμ0k
    rw [if_pos h1, add_e_apply_ne r hne, zmod2_add_self, h1]
    simp only [Xp, pi_k]
    rw [if_neg]; exact fun h' => ha h'.1.symm
  · rw [if_neg h1]
    by_cases h0 : μ = pi a k a'
    · have hpm : pi a k μ = a' := by rw [h0, pi_pi]
      have hga : ∀ r' : Pos n, g a k r' a' = h (r' μ) := by
        intro r'; unfold g; rw [← h0, if_neg h1]
      rw [← h0, add_e_apply_eq]
      by_cases hA : asc (r μ)
      · rw [if_pos hA]
        simp only [Xp, hpm, true_and, hga]
        unfold asc at hA; rw [hA, ind_asc]
        by_cases hq : h (r μ) = pc a'
        · rw [if_pos hq, if_pos (by rw [hq])]
        · rw [if_neg hq, if_neg (fun h' => hq (Fin.ext h'))]
      · rw [if_neg hA]
        by_cases hD : desc (r μ)
        · rw [if_pos hD]
          simp only [Xp, hpm, true_and, hga, add_e_apply_eq]
          unfold desc at hD; rw [hD, ind_desc]
          by_cases hq : h (r μ + 1) = pc a'
          · rw [if_pos hq, if_pos (by rw [hq])]
          · rw [if_neg hq, if_neg (fun h' => hq (Fin.ext h'))]
        · rw [if_neg hD]
          rcases h_step (r μ) with h2 | h2 | h2
          · rw [h2, zmod2_add_self]
          · exact absurd h2 hA
          · exact absurd h2 hD
    · have hne : pi a k a' ≠ μ := fun h' => h0 h'.symm
      have hpm : pi a k μ ≠ a' := fun h' => h0 (by rw [← h', pi_pi])
      rw [add_e_apply_ne r hne, zmod2_add_self]
      split_ifs <;> simp [Xp, hpm]

lemma cup_Lp (t0 t1 t2 : Fin (n + 2)) : cup (Lp 0 t0) (Lp 1 t1) (Lp 2 t2 : Coch n) = 1 := by
  unfold cup
  simp only [Fin.sum_univ_six, sg00, sg01, sg02, sg10, sg11, sg12, sg20, sg21, sg22, sg30, sg31, sg32, sg40, sg41, sg42, sg50, sg51, sg52, Lp]
  simp only [Fin.reduceEq, false_and, if_false, mul_zero, zero_mul, add_zero, true_and,
    Pi.add_apply, e_apply, if_true]
  rw [Finset.sum_eq_single (![t0, t1, t2] : Pos n)]
  · simp
  · intro b _ hb
    have : ¬ (b 0 = t0 ∧ b 1 = t1 ∧ b 2 = t2) := by
      rintro ⟨h0, h1, h2⟩; apply hb; funext i; fin_cases i <;> simp [h0, h1, h2]
    by_cases h0 : b 0 = t0
    · by_cases h1 : b 1 = t1
      · have h2 : ¬ b 2 = t2 := fun h2 => this ⟨h0, h1, h2⟩
        simp [h0, h1, h2]
      · simp [h1]
    · simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Trilinearity and the lattice computation -/

lemma cup_add1 (A A' B C : Coch n) : cup (A + A') B C = cup A B C + cup A' B C := by
  unfold cup; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.add_apply]; ring

lemma cup_add2 (A B B' C : Coch n) : cup A (B + B') C = cup A B C + cup A B' C := by
  unfold cup; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.add_apply]; ring

lemma cup_add3 (A B C C' : Coch n) : cup A B (C + C') = cup A B C + cup A B C' := by
  unfold cup; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.add_apply]; ring

lemma cup_smul1 (c : ZMod 2) (A B C : Coch n) : cup (c • A) B C = c * cup A B C := by
  unfold cup; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma cup_smul2 (c : ZMod 2) (A B C : Coch n) : cup A (c • B) C = c * cup A B C := by
  unfold cup; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma cup_smul3 (c : ZMod 2) (A B C : Coch n) : cup A B (c • C) = c * cup A B C := by
  unfold cup; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma cup_sum1 {ι : Type} (s : Finset ι) (f : ι → Coch n) (B C : Coch n) :
    cup (∑ i ∈ s, f i) B C = ∑ i ∈ s, cup (f i) B C := by
  induction s using Finset.induction_on with
  | empty => simp [cup]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cup_add1, ih]

lemma cup_sum2 {ι : Type} (s : Finset ι) (A : Coch n) (f : ι → Coch n) (C : Coch n) :
    cup A (∑ i ∈ s, f i) C = ∑ i ∈ s, cup A (f i) C := by
  induction s using Finset.induction_on with
  | empty => simp [cup]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cup_add2, ih]

lemma cup_sum3 {ι : Type} (s : Finset ι) (A B : Coch n) (f : ι → Coch n) :
    cup A B (∑ i ∈ s, f i) = ∑ i ∈ s, cup A B (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [cup]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cup_add3, ih]

lemma isCoc_pullXp (a k α : Fin 3) : IsCoc (pull a k (Xp α : Coch n)) := by
  by_cases hα : α = a
  · subst hα; rw [pull_Xp_self]; exact isCoc_Lp _ _
  · rw [pull_Xp_other _ _ _ hα]; exact isCoc_cobd _

lemma cup_pullXp (ax : Fin 3 → Fin 3) (α β γ : Fin 3) :
    cup (pull (ax 0) 0 (Xp α : Coch n)) (pull (ax 1) 1 (Xp β)) (pull (ax 2) 2 (Xp γ)) =
      if α = ax 0 ∧ β = ax 1 ∧ γ = ax 2 then 1 else 0 := by
  by_cases h0 : α = ax 0
  · by_cases h1 : β = ax 1
    · by_cases h2 : γ = ax 2
      · subst h0 h1 h2; rw [pull_Xp_self, pull_Xp_self, pull_Xp_self, cup_Lp]; simp
      · rw [pull_Xp_other _ _ _ h2, cup_cobd3 _ _ _ (isCoc_pullXp _ _ _) (isCoc_pullXp _ _ _)]
        simp [h2]
    · rw [pull_Xp_other _ _ _ h1, cup_cobd2 _ _ _ (isCoc_pullXp _ _ _) (isCoc_pullXp _ _ _)]
      simp [h1]
  · rw [pull_Xp_other _ _ _ h0, cup_cobd1 _ _ _ (isCoc_pullXp _ _ _) (isCoc_pullXp _ _ _)]
    simp [h0]

theorem lattice_main (ax : Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → ZMod 2)
    (w : Fin 3 → Pos n → ZMod 2) :
    cup (pull (ax 0) 0 (∑ α, s 0 α • Xp α + cobd (w 0)))
      (pull (ax 1) 1 (∑ α, s 1 α • Xp α + cobd (w 1)))
      (pull (ax 2) 2 (∑ α, s 2 α • Xp α + cobd (w 2))) = s 0 (ax 0) * s 1 (ax 1) * s 2 (ax 2) := by
  simp only [pull_add, pull_sum, pull_smul, pull_cobd]
  have hc : ∀ k : Fin 3, IsCoc (∑ α, s k α • pull (ax k) k (Xp α : Coch n)) := fun k =>
    isCoc_sum _ _ (fun α _ => isCoc_smul _ (isCoc_pullXp _ _ _))
  rw [cup_add1, cup_cobd1 _ _ _ (isCoc_add (hc 1) (isCoc_cobd _)) (isCoc_add (hc 2) (isCoc_cobd _)),
    add_zero, cup_add2, cup_cobd2 _ _ _ (hc 0) (isCoc_add (hc 2) (isCoc_cobd _)), add_zero,
    cup_add3, cup_cobd3 _ _ _ (hc 0) (hc 1), add_zero]
  simp only [cup_sum1, cup_sum2, cup_sum3, cup_smul1, cup_smul2, cup_smul3, cup_pullXp]
  simp [ite_and, Finset.sum_ite_eq', mul_comm, mul_left_comm, mul_assoc]

/-! ## The platform 3D toric code in lattice coordinates -/

open ChainMapHierarchy BasedComplex

/-- the qubit of code direction `μ` at lattice point `p` (`E_z` is shifted by one in `z`) -/
def qbv (μ : Fin 3) (p : Pos n) : (tc3 (n + 2)).ι :=
  if μ = 0 then ((Sum.inl (p 0), Sum.inr (p 1)), Sum.inl (p 2))
  else if μ = 1 then ((Sum.inr (p 0), Sum.inl (p 1)), Sum.inl (p 2))
  else ((Sum.inr (p 0), Sum.inr (p 1)), Sum.inr (p 2 + 1))

lemma qbv_deg (μ : Fin 3) (p : Pos n) : (tc3 (n + 2)).deg (qbv μ p) = 0 := by
  fin_cases μ <;> simp [qbv, tc3, tensor, ising, BasedComplex.dual]

def qb (μ : Fin 3) (p : Pos n) : (tc3 (n + 2)).Qubit := ⟨qbv μ p, qbv_deg μ p⟩

/-- the `X`-check (degree `-1` basis element) at lattice point `p` -/
def Wv (p : Pos n) : (tc3 (n + 2)).ι := ((Sum.inr (p 0), Sum.inr (p 1)), Sum.inl (p 2))

lemma cyc_eq (i : Fin (n + 2)) : cyc i = i + 1 := by
  unfold cyc; exact finRotate_apply i

lemma succ_ne_self' (i : Fin (n + 2)) : i + 1 ≠ i := by
  intro h'
  have := congrArg Fin.val h'
  rw [val_add_one'] at this
  split_ifs at this <;> omega

lemma self_ne_succ' (i : Fin (n + 2)) : i ≠ i + 1 := fun h' => succ_ne_self' i h'.symm

lemma isb_inl {d : ℕ} (x : Fin d) (z : Fin d ⊕ Fin d) : (ising d).bd (Sum.inl x) z = 0 := by
  cases z <;> rfl
lemma isb_inr_inr {d : ℕ} (v w : Fin d) : (ising d).bd (Sum.inr v) (Sum.inr w) = 0 := rfl
lemma isb_inr_inl {d : ℕ} (v x : Fin d) :
    (ising d).bd (Sum.inr v) (Sum.inl x) = (if v = x then 1 else 0) + (if v = cyc x then 1 else 0) := rfl
lemma dual_bd' (C : F2Complex) (x y : C.ι) : C.dual.bd x y = C.bd y x := rfl
lemma tensor_bd' (X Y : F2Complex) (q p : X.ι × Y.ι) : (tensor X Y).bd q p =
    (if q.2 = p.2 then X.bd q.1 p.1 else 0) + (if q.1 = p.1 then Y.bd q.2 p.2 else 0) := rfl
lemma tc3_bd' (d : ℕ) (q p : (tc3 d).ι) : (tc3 d).bd q p =
    (tensor (tensor (ising d) (ising d)) (ising d).dual).bd q p := rfl

lemma bd_qbv0 (p : Pos n) (y : (tc3 (n + 2)).ι) :
    (tc3 (n + 2)).bd y (qbv 0 p) = (if y = Wv (p + e 0) then 1 else 0) + (if y = Wv p then 1 else 0) := by
  rcases y with ⟨⟨y1 | y1, y2 | y2⟩, y3 | y3⟩ <;>
    simp [qbv, Wv, tc3, tensor, ising, BasedComplex.dual, cyc_eq, e_apply, Matrix.transpose,
      Matrix.of_apply]
  all_goals (try split_ifs) <;> simp_all [succ_ne_self', self_ne_succ']

lemma bd_qbv1 (p : Pos n) (y : (tc3 (n + 2)).ι) :
    (tc3 (n + 2)).bd y (qbv 1 p) = (if y = Wv (p + e 1) then 1 else 0) + (if y = Wv p then 1 else 0) := by
  rcases y with ⟨⟨y1 | y1, y2 | y2⟩, y3 | y3⟩ <;>
    simp [qbv, Wv, tc3, tensor, ising, BasedComplex.dual, cyc_eq, e_apply, Matrix.transpose,
      Matrix.of_apply]
  all_goals (try split_ifs) <;> simp_all [succ_ne_self', self_ne_succ']

lemma bd_qbv2 (p : Pos n) (y : (tc3 (n + 2)).ι) :
    (tc3 (n + 2)).bd y (qbv 2 p) = (if y = Wv (p + e 2) then 1 else 0) + (if y = Wv p then 1 else 0) := by
  rcases y with ⟨⟨y1 | y1, y2 | y2⟩, y3 | y3⟩ <;>
    simp [qbv, Wv, tc3, tensor, ising, BasedComplex.dual, cyc_eq, e_apply, Matrix.transpose,
      Matrix.of_apply]
  all_goals (try split_ifs) <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    (try simp only [succ_ne_self', self_ne_succ', false_and, and_false, IsEmpty.forall_iff] at *) <;>
    simp_all


lemma bd_qbv (μ : Fin 3) (p : Pos n) (y : (tc3 (n + 2)).ι) :
    (tc3 (n + 2)).bd y (qbv μ p) = (if y = Wv (p + e μ) then 1 else 0) + (if y = Wv p then 1 else 0) := by
  fin_cases μ
  · exact bd_qbv0 p y
  · exact bd_qbv1 p y
  · exact bd_qbv2 p y

lemma cobd_qbv (w : (tc3 (n + 2)).ι → ZMod 2) (μ : Fin 3) (p : Pos n) :
    (tc3 (n + 2)).cobdMap w (qbv μ p) = w (Wv (p + e μ)) + w (Wv p) := by
  simp only [BasedComplex.cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, bd_qbv, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma add_one_val_zero_iff (i : Fin (n + 2)) : (i + 1).val = 0 ↔ i = Fin.last (n + 1) := by
  rw [val_add_one']
  by_cases h1 : i.val = n + 1
  · rw [if_pos h1]; simp only [true_iff]; exact Fin.ext (by simp [h1])
  · rw [if_neg h1]
    constructor
    · intro h'; omega
    · intro h'; exact absurd (by rw [h']; simp) h1

lemma add_one_eq_zero_iff' (i : Fin (n + 2)) : i + 1 = 0 ↔ i = Fin.last (n + 1) := by
  rw [Fin.ext_iff, Fin.val_zero]; exact add_one_val_zero_iff i

lemma fin3_cases (α : Fin 3) : α = 0 ∨ α = 1 ∨ α = 2 := by
  fin_cases α <;> simp

lemma xrep_qbv (α μ : Fin 3) (p : Pos n) : tc3Xrep (n + 2) α (qbv μ p) = Xp α μ p := by
  have h0 : ∀ x, tc3Xrep (n + 2) 0 x = ind (isEdge0 x.1.1 ∧ isVert x.1.2 ∧ isEdge x.2) := fun x => rfl
  have h1 : ∀ x, tc3Xrep (n + 2) 1 x = ind (isVert x.1.1 ∧ isEdge0 x.1.2 ∧ isEdge x.2) := fun x => rfl
  have h2 : ∀ x, tc3Xrep (n + 2) 2 x = ind (isVert x.1.1 ∧ isVert x.1.2 ∧ isVert0 x.2) := fun x => rfl
  rcases fin3_cases α with rfl | rfl | rfl <;> rcases fin3_cases μ with rfl | rfl | rfl <;>
    first | rw [h0] | rw [h1] | rw [h2]
  all_goals simp [qbv, Xp, ind, isEdge0, isVert, isEdge, isVert0, pc, add_one_val_zero_iff,
      add_one_eq_zero_iff']

lemma ofQ_qbv (u : (tc3 (n + 2)).Qubit → ZMod 2) (μ : Fin 3) (p : Pos n) :
    (tc3 (n + 2)).ofQ u (qbv μ p) = u (qb μ p) := by
  unfold BasedComplex.ofQ; rw [dif_pos (qbv_deg μ p)]; rfl

lemma support_rep {N : ℕ} (s : Cfg (Fin N × Fin 3)) (y : Cfg (Fin N × (tc3 (n + 2)).Qubit))
    (hy : blockLogState (tc3 (n + 2)) (tc3Xrep (n + 2)) N s y ≠ 0) (b : Fin N) :
    ∃ w : Pos n → ZMod 2, (fun μ p => y (b, qb μ p)) = ∑ α, s (b, α) • Xp α + cobd w := by
  unfold blockLogState at hy
  have hb := Finset.prod_ne_zero_iff.mp hy b (Finset.mem_univ b)
  split_ifs at hb with hc
  · obtain ⟨w0, hw0⟩ := hc.2
    refine ⟨fun p => w0 (Wv p), ?_⟩
    funext μ p
    have h1 := congrFun hw0 (qbv μ p)
    rw [cobd_qbv] at h1
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofQ_qbv,
      xrep_qbv] at h1
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cobd]
    linear_combination -h1
  · exact absurd rfl hb

/-! ## Diagonal circuits of multi-controlled `Z` gates -/

section Circuit

variable {Q : Type} [Fintype Q]

lemma sgn2_add (a b : ZMod 2) : sgn2 (a + b) = sgn2 a * sgn2 b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> simp [sgn2, h11]

lemma phaseOp_mul (P P' : Cfg Q → ZMod 2) : phaseOp P * phaseOp P' = phaseOp (P + P') := by
  unfold phaseOp; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext s; simp [sgn2_add]

lemma phaseOp_zero : phaseOp (0 : Cfg Q → ZMod 2) = 1 := by
  unfold phaseOp; simp [sgn2]

lemma prod_phaseOp (l : List (Cfg Q → ZMod 2)) : (l.map phaseOp).prod = phaseOp l.sum := by
  induction l with
  | nil => simp [phaseOp_zero]
  | cons a l ih => simp [List.prod_cons, List.sum_cons, ih, phaseOp_mul]

def gpoly (g : Gate Q) : Cfg Q → ZMod 2 := fun y => ∏ q ∈ g.supp, y q

lemma circuitOp_mcz (Ls : List (List (Gate Q))) (h : ∀ L ∈ Ls, ∀ g ∈ L, g.op = mczOp g.supp) :
    circuitOp Ls = phaseOp ((Ls.map fun L => (L.map gpoly).sum).sum) := by
  unfold circuitOp
  have hL : ∀ L ∈ Ls, layerOp L = phaseOp ((L.map gpoly).sum) := by
    intro L hL'
    unfold layerOp
    rw [← prod_phaseOp, List.map_map]
    rw [show L.map Gate.op = L.map (phaseOp ∘ gpoly) from List.map_congr_left (fun g hg => by
      simp only [Function.comp_apply, h L hL' g hg, mczOp, gpoly]; rfl)]
  rw [List.map_congr_left hL]
  rw [show Ls.map (fun a => phaseOp ((a.map gpoly).sum)) =
      (Ls.map (fun L => (L.map gpoly).sum)).map phaseOp by rw [List.map_map]; rfl]
  rw [← List.map_reverse, prod_phaseOp, List.sum_reverse]

lemma exists_coloring {ι : Type} (supp : ι → Finset Q) (K : ℕ) (S : Finset ι)
    (hS : ∀ i ∈ S, (S.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))).card ≤ K) :
    ∃ col : ι → Fin (K + 1), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j →
      Disjoint (supp i) (supp j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨col, hcol⟩ := ih (fun i hi => le_trans (Finset.card_le_card (fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩))
      (hS i (Finset.mem_insert_of_mem hi)))
    have hNbcard : (S.filter (fun j => ¬ Disjoint (supp a) (supp j))).card ≤ K := by
      refine le_trans (Finset.card_le_card ?_) (hS a (Finset.mem_insert_self a S))
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_insert_of_mem hj.1, fun h' => ha (h' ▸ hj.1), hj.2⟩
    have hlt : ((S.filter (fun j => ¬ Disjoint (supp a) (supp j))).image col).card <
        (Finset.univ : Finset (Fin (K + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le (by omega)
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun j => if j = a then c else col j, ?_⟩
    have key : ∀ j ∈ S, c = col j → Disjoint (supp a) (supp j) := by
      intro j hj hcj
      by_contra hdis
      apply hc
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hdis⟩, hcj.symm⟩
    intro i hi j hj hij hcij
    by_cases hia : i = a
    · by_cases hja' : j = a
      · exact absurd (hia.trans hja'.symm) hij
      · have hj' : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hja'
        simp only [if_pos hia, if_neg hja'] at hcij
        rw [hia]; exact key j hj' hcij
    · have hi' : i ∈ S := (Finset.mem_insert.mp hi).resolve_left hia
      by_cases hja' : j = a
      · simp only [if_neg hia, if_pos hja'] at hcij
        rw [hja']; exact (key i hi' hcij.symm).symm
      · have hj' : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hja'
        simp only [if_neg hia, if_neg hja'] at hcij
        exact hcol i hi' j hj' hij hcij

lemma hasDepth_of_coloring {ι : Type} (supp : ι → Finset Q) (K : ℕ)
    (S : Finset ι) (col : ι → Fin (K + 1))
    (hcol : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j → Disjoint (supp i) (supp j))
    (hsz : ∀ i ∈ S, 1 ≤ (supp i).card ∧ (supp i).card ≤ 3) :
    HasDepthAtMost (IsMCZGateUpTo 3) (K + 1)
      (phaseOp (fun y => ∑ i ∈ S, ∏ q ∈ supp i, y q)) := by
  let gate : ι → Gate Q := fun i => ⟨supp i, mczOp (supp i)⟩
  let Ls : List (List (Gate Q)) :=
    List.ofFn (fun c : Fin (K + 1) => ((S.filter (fun i => col i = c)).toList.map gate))
  refine ⟨Ls, ?_, by simp [Ls], ?_⟩
  · intro L hL
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hL
    constructor
    · intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hiS := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1
      exact ⟨supp i, (hsz i hiS).1, (hsz i hiS).2, rfl⟩
    · rw [List.pairwise_map]
      apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
      intro i hi j hj hij
      have hi' := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
      have hj' := Finset.mem_filter.mp (Finset.mem_toList.mp hj)
      exact hcol i hi'.1 j hj'.1 hij (hi'.2.trans hj'.2.symm)
  · rw [circuitOp_mcz]
    · congr 1
      simp only [Ls, List.map_ofFn, List.sum_ofFn, Function.comp_apply, List.map_map]
      rw [show (fun c : Fin (K + 1) => ((S.filter (fun i => col i = c)).toList.map
          (gpoly ∘ gate)).sum) = fun c => ∑ i ∈ S.filter (fun i => col i = c), gpoly (gate i) from
          funext fun c => Finset.sum_map_toList _ _]
      rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (col i))]
      funext y
      simp only [Finset.sum_apply, gpoly, gate]
    · intro L hL g hg
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hL
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      rfl

lemma prod_three {Q : Type} [DecidableEq Q] (f : Q → ZMod 2) (a b c : Q) :
    ∏ q ∈ ({a, b, c} : Finset Q), f q = f a * f b * f c := by
  have idem : ∀ x : ZMod 2, x * x = x := zmod2_mul_self
  by_cases hbc : b = c
  · subst hbc
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)]
    by_cases hab : a = b
    · subst hab
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self a), Finset.prod_singleton, idem, idem]
    · rw [Finset.prod_insert (by simpa using hab), Finset.prod_singleton, mul_assoc, idem]
  · by_cases hab : a = b
    · subst hab
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self a {c}), Finset.prod_insert (by simpa using hbc),
        Finset.prod_singleton, idem]
    · by_cases hac : a = c
      · subst hac
        rw [Finset.insert_eq_of_mem (by simp), Finset.prod_insert (by simpa using hbc),
          Finset.prod_singleton]
        linear_combination (-f b) * idem (f a)
      · rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simpa using hbc),
          Finset.prod_singleton, mul_assoc]

end Circuit

/-! ## The gates of the construction -/

section Gates

variable {N : ℕ} (ax : Fin 3 → Fin 3) (bl : Fin 3 → Fin N)

def pk0 (i : Pos n × Fin 6) : Option (Fin 3 × Pos n) := pe (ax 0) 0 (sg i.2 0) i.1
def pk1 (i : Pos n × Fin 6) : Option (Fin 3 × Pos n) := pe (ax 1) 1 (sg i.2 1) (i.1 + e (sg i.2 0))
def pk2 (i : Pos n × Fin 6) : Option (Fin 3 × Pos n) :=
  pe (ax 2) 2 (sg i.2 2) (i.1 + e (sg i.2 0) + e (sg i.2 1))

def qo (o : Option (Fin 3 × Pos n)) : (tc3 (n + 2)).Qubit :=
  match o with
  | some x => qb x.1 x.2
  | none => qb 0 0

def Q0 (i : Pos n × Fin 6) : Fin N × (tc3 (n + 2)).Qubit := (bl 0, qo (pk0 ax i))
def Q1 (i : Pos n × Fin 6) : Fin N × (tc3 (n + 2)).Qubit := (bl 1, qo (pk1 ax i))
def Q2 (i : Pos n × Fin 6) : Fin N × (tc3 (n + 2)).Qubit := (bl 2, qo (pk2 ax i))

def GS : Finset (Pos n × Fin 6) :=
  Finset.univ.filter (fun i => (pk0 ax i).isSome ∧ (pk1 ax i).isSome ∧ (pk2 ax i).isSome)

def gsupp (i : Pos n × Fin 6) : Finset (Fin N × (tc3 (n + 2)).Qubit) :=
  {Q0 ax bl i, Q1 ax bl i, Q2 ax bl i}

def Ly (y : Cfg (Fin N × (tc3 (n + 2)).Qubit)) (b : Fin N) : Coch n := fun μ p => y (b, qb μ p)

def optv (b : Fin N) (y : Cfg (Fin N × (tc3 (n + 2)).Qubit)) (o : Option (Fin 3 × Pos n)) :
    ZMod 2 :=
  match o with
  | none => 0
  | some x => y (b, qb x.1 x.2)

lemma optv_mul3 (b0 b1 b2 : Fin N) (y : Cfg (Fin N × (tc3 (n + 2)).Qubit))
    (o0 o1 o2 : Option (Fin 3 × Pos n)) :
    optv b0 y o0 * optv b1 y o1 * optv b2 y o2 =
      if o0.isSome ∧ o1.isSome ∧ o2.isSome then y (b0, qo o0) * y (b1, qo o1) * y (b2, qo o2)
      else 0 := by
  cases o0 <;> cases o1 <;> cases o2 <;> simp [optv, qo]

lemma pull_Ly (a k : Fin 3) (y : Cfg (Fin N × (tc3 (n + 2)).Qubit)) (b : Fin N) (μ : Fin 3)
    (r : Pos n) : pull a k (Ly y b) μ r = optv b y (pe a k μ r) := rfl

lemma phys_poly (y : Cfg (Fin N × (tc3 (n + 2)).Qubit)) :
    cup (pull (ax 0) 0 (Ly y (bl 0))) (pull (ax 1) 1 (Ly y (bl 1))) (pull (ax 2) 2 (Ly y (bl 2))) =
      ∑ i ∈ GS (n := n) ax, ∏ q ∈ gsupp ax bl i, y q := by
  unfold cup
  rw [← Fintype.sum_prod_type' (f := fun r j => pull (ax 0) 0 (Ly y (bl 0)) (sg j 0) r *
      pull (ax 1) 1 (Ly y (bl 1)) (sg j 1) (r + e (sg j 0)) *
      pull (ax 2) 2 (Ly y (bl 2)) (sg j 2) (r + e (sg j 0) + e (sg j 1)))]
  unfold GS
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  rintro ⟨r, j⟩ _
  simp only [pull_Ly, optv_mul3, gsupp, Q0, Q1, Q2, pk0, pk1, pk2]
  rw [prod_three]
  exact if_congr Iff.rfl rfl rfl

end Gates

/-! ## Bounded overlaps -/

lemma fold_fiber (u : Fin (n + 2)) : (Finset.univ.filter (fun t : Fin (n + 2) => h t = u)).card ≤ 4 := by
  have hsub : (Finset.univ.filter (fun t : Fin (n + 2) => h t = u)).map Fin.valEmbedding ⊆
      {2 * u.val, 2 * u.val + 1, n + 2 - 2 * u.val, n + 1 - 2 * u.val} := by
    intro m hm
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    have h1 := congrArg Fin.val ht
    rw [h_val] at h1; unfold hv at h1
    have h2 := t.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc _ = ((Finset.univ.filter (fun t : Fin (n + 2) => h t = u)).map Fin.valEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ 4 := Finset.card_le_four

lemma g_fiber (a k : Fin 3) (p : Pos n) :
    (Finset.univ.filter (fun r : Pos n => g a k r = p)).card ≤ 64 := by
  have hsub : Finset.univ.filter (fun r : Pos n => g a k r = p) ⊆
      Fintype.piFinset (fun ν => Finset.univ.filter
        (fun t : Fin (n + 2) => (if ν = k then t else h t) = p (pi a k ν))) := by
    intro r hr
    rw [Fintype.mem_piFinset]
    intro ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have h1 := congrFun hr (pi a k ν)
    unfold g at h1; rw [pi_pi] at h1
    exact h1
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = ∏ ν, (Finset.univ.filter
          (fun t : Fin (n + 2) => (if ν = k then t else h t) = p (pi a k ν))).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _ν : Fin 3, 4 := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro ν _
        by_cases hν : ν = k
        · simp only [hν, if_true]
          refine le_trans (Finset.card_le_one.mpr ?_) (by norm_num)
          intro x hx x' hx'
          simp only [Finset.mem_filter] at hx hx'
          exact hx.2.trans hx'.2.symm
        · simp only [hν, if_false]; exact fold_fiber _
    _ = 64 := by simp

lemma shift_card (v : Pos n) (P : Pos n → Prop) :
    (Finset.univ.filter (fun r => P (r + v))).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun r _ => r + v)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
  · intro r1 _ r2 _ h'; exact add_right_cancel h'
  · intro s hs
    refine ⟨s - v, ?_, by abel⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [sub_add_cancel]

lemma pe_fiber (a k μ : Fin 3) (x : Fin 3 × Pos n) :
    (Finset.univ.filter (fun r : Pos n => pe a k μ r = some x)).card ≤ 128 := by
  have hsub : Finset.univ.filter (fun r : Pos n => pe a k μ r = some x) ⊆
      Finset.univ.filter (fun r => g a k r = x.2) ∪
        Finset.univ.filter (fun r => g a k (r + e μ) = x.2) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hr ⊢
    unfold pe at hr
    split_ifs at hr
    · left; rw [← Option.some.inj hr]
    · left; rw [← Option.some.inj hr]
    · right; rw [← Option.some.inj hr]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 64 + 64 := by
        apply Nat.add_le_add (g_fiber a k x.2)
        calc _ = (Finset.univ.filter (fun r => g a k r = x.2)).card := by
              convert shift_card (e μ) (fun r => g a k r = x.2)
          _ ≤ 64 := g_fiber a k x.2
    _ = 128 := by norm_num

lemma pos_ext {p p' : Pos n} (h0 : p 0 = p' 0) (h1 : p 1 = p' 1) (h2 : p 2 = p' 2) : p = p' := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma qb_inj {μ μ' : Fin 3} {p p' : Pos n} (hq : qb μ p = qb μ' p') : μ = μ' ∧ p = p' := by
  have hv : qbv μ p = qbv μ' p' := congrArg Subtype.val hq
  have e1 := congrArg (fun z : (tc3 (n + 2)).ι => z.1.1) hv
  have e2 := congrArg (fun z : (tc3 (n + 2)).ι => z.1.2) hv
  have e3 := congrArg (fun z : (tc3 (n + 2)).ι => z.2) hv
  rcases fin3_cases μ with rfl | rfl | rfl <;> rcases fin3_cases μ' with rfl | rfl | rfl <;>
    simp [qbv] at e1 e2 e3 ⊢
  all_goals first
    | exact pos_ext (Sum.inl.inj e1) (Sum.inr.inj e2) (Sum.inl.inj e3)
    | exact pos_ext (Sum.inr.inj e1) (Sum.inl.inj e2) (Sum.inl.inj e3)
    | exact pos_ext (Sum.inr.inj e1) (Sum.inr.inj e2) (add_right_cancel (Sum.inr.inj e3))

lemma card_filter_prod (P : Pos n × Fin 6 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ jj : Fin 6, (Finset.univ.filter (fun r => P (r, jj))).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro jj _
  rw [Finset.card_filter]

lemma slot_count {N : ℕ} (a k : Fin 3) (μf : Fin 6 → Fin 3) (pos : Pos n × Fin 6 → Pos n)
    (vf : Fin 6 → Pos n) (hpos : ∀ i, pos i = i.1 + vf i.2) (b : Fin N)
    (q : Fin N × (tc3 (n + 2)).Qubit) :
    (Finset.univ.filter (fun i : Pos n × Fin 6 =>
      (pe a k (μf i.2) (pos i)).isSome ∧ (b, qo (pe a k (μf i.2) (pos i))) = q)).card ≤ 768 := by
  set Xq := Finset.univ.filter (fun x : Fin 3 × Pos n => qb x.1 x.2 = q.2) with hXq
  have hX : Xq.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx x' hx'
    simp only [hXq, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    have := qb_inj (hx.trans hx'.symm)
    exact Prod.ext this.1 this.2
  rw [card_filter_prod]
  calc _ ≤ ∑ _jj : Fin 6, 128 := by
        apply Finset.sum_le_sum
        intro jj _
        refine le_trans (Finset.card_le_card (t := Xq.biUnion (fun x => Finset.univ.filter
          (fun r => pe a k (μf jj) (r + vf jj) = some x))) ?_) ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          rw [Finset.mem_biUnion]
          obtain ⟨hs, hq⟩ := hr
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
          refine ⟨x, ?_, ?_⟩
          · simp only [hXq, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hx] at hq
            exact (congrArg Prod.snd hq)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hpos (r, jj)]; exact hx
        · calc _ ≤ ∑ x ∈ Xq, (Finset.univ.filter
                (fun r => pe a k (μf jj) (r + vf jj) = some x)).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ Xq, 128 := by
                apply Finset.sum_le_sum
                intro x _
                calc _ = (Finset.univ.filter (fun r => pe a k (μf jj) r = some x)).card := by
                      convert shift_card (vf jj) (fun r => pe a k (μf jj) r = some x)
                  _ ≤ 128 := pe_fiber a k (μf jj) x
            _ = Xq.card * 128 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 1 * 128 := Nat.mul_le_mul_right _ hX
            _ = 128 := by norm_num
    _ = 768 := by simp

section Conflicts

variable {N : ℕ} (ax : Fin 3 → Fin 3) (bl : Fin 3 → Fin N)

lemma conflict_bound (i : Pos n × Fin 6) (_hi : i ∈ GS ax) :
    ((GS ax).filter (fun j => j ≠ i ∧ ¬ Disjoint (gsupp ax bl i) (gsupp ax bl j))).card ≤ 6912 := by
  let F : Fin N × (tc3 (n + 2)).Qubit → Finset (Pos n × Fin 6) := fun q =>
    (Finset.univ.filter (fun j => (pk0 ax j).isSome ∧ Q0 ax bl j = q)) ∪
    (Finset.univ.filter (fun j => (pk1 ax j).isSome ∧ Q1 ax bl j = q)) ∪
    (Finset.univ.filter (fun j => (pk2 ax j).isSome ∧ Q2 ax bl j = q))
  have hF : ∀ q, (F q).card ≤ 2304 := by
    intro q
    have c0 := slot_count (ax 0) 0 (fun jj => sg jj 0) (fun i => i.1) (fun _ => 0)
      (fun i => by simp) (bl 0) q
    have c1 := slot_count (ax 1) 1 (fun jj => sg jj 1) (fun i => i.1 + e (sg i.2 0))
      (fun jj => e (sg jj 0)) (fun i => rfl) (bl 1) q
    have c2 := slot_count (ax 2) 2 (fun jj => sg jj 2) (fun i => i.1 + e (sg i.2 0) + e (sg i.2 1))
      (fun jj => e (sg jj 0) + e (sg jj 1)) (fun i => by simp only [add_assoc]) (bl 2) q
    calc (F q).card ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 768 + 768 + 768 := Nat.add_le_add (Nat.add_le_add c0 c1) c2
      _ = 2304 := by norm_num
  have hsub : (GS ax).filter (fun j => j ≠ i ∧ ¬ Disjoint (gsupp ax bl i) (gsupp ax bl j)) ⊆
      (gsupp ax bl i).biUnion F := by
    intro j hj
    simp only [Finset.mem_filter] at hj
    obtain ⟨hjS, _, hdis⟩ := hj
    simp only [GS, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
    obtain ⟨q, hqi, hqj⟩ := Finset.not_disjoint_iff.mp hdis
    rw [Finset.mem_biUnion]
    refine ⟨q, hqi, ?_⟩
    simp only [gsupp, Finset.mem_insert, Finset.mem_singleton] at hqj
    simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hqj with h' | h' | h'
    · exact Or.inl (Or.inl ⟨hjS.1, h'.symm⟩)
    · exact Or.inl (Or.inr ⟨hjS.2.1, h'.symm⟩)
    · exact Or.inr ⟨hjS.2.2, h'.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ gsupp ax bl i, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ gsupp ax bl i, 2304 := Finset.sum_le_sum (fun q _ => hF q)
    _ = (gsupp ax bl i).card * 2304 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * 2304 := Nat.mul_le_mul_right _ Finset.card_le_three
    _ = 6912 := by norm_num

end Conflicts

/-! ## Assembly -/

lemma implements_of_phase {L Q : Type} [Fintype L] [Fintype Q] (st : Cfg L → State Q)
    (P : Cfg Q → ZMod 2) (T : Cfg L → ZMod 2) (hPT : ∀ s y, st s y ≠ 0 → P y = T s) :
    Implements st (phaseOp P) (phaseOp T) := by
  intro s
  funext y
  simp only [phaseOp, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  by_cases hy : st s y = 0
  · simp [hy]
  · rw [hPT s y hy]

theorem main_n (n N : ℕ) (q₁ q₂ q₃ : Fin N × Fin 3) :
    ∃ U : Op (Fin N × (tc3 (n + 2)).Qubit), HasDepthAtMost (IsMCZGateUpTo 3) 6913 U ∧
      Implements (blockLogState (tc3 (n + 2)) (tc3Xrep (n + 2)) N) U (mczOp {q₁, q₂, q₃}) := by
  let ax : Fin 3 → Fin 3 := ![q₁.2, q₂.2, q₃.2]
  let bl : Fin 3 → Fin N := ![q₁.1, q₂.1, q₃.1]
  obtain ⟨col, hcol⟩ := exists_coloring (gsupp (n := n) ax bl) 6912 (GS ax)
    (fun i hi => by convert conflict_bound ax bl i hi)
  refine ⟨phaseOp (fun y => ∑ i ∈ GS (n := n) ax, ∏ q ∈ gsupp ax bl i, y q),
    hasDepth_of_coloring (gsupp ax bl) 6912 (GS ax) col hcol ?_, ?_⟩
  · intro i _
    exact ⟨Finset.card_pos.mpr ⟨Q0 ax bl i, by simp [gsupp]⟩, Finset.card_le_three⟩
  · unfold mczOp
    apply implements_of_phase
    intro s y hy
    choose W hW using support_rep s y hy
    rw [← phys_poly ax bl y]
    have e0 : Ly y (bl 0) = ∑ α, s (bl 0, α) • Xp α + cobd (W (bl 0)) := hW (bl 0)
    have e1 : Ly y (bl 1) = ∑ α, s (bl 1, α) • Xp α + cobd (W (bl 1)) := hW (bl 1)
    have e2 : Ly y (bl 2) = ∑ α, s (bl 2, α) • Xp α + cobd (W (bl 2)) := hW (bl 2)
    have hm := lattice_main ax (fun k α => s (bl k, α)) (fun k => W (bl k))
    try simp only at hm
    rw [e0, e1, e2, hm, prod_three]
    rfl

end W45

open ChainMapHierarchy
open BasedComplex

theorem solution (N : ℕ) (hN : 1 ≤ N) :
    ∃ D : ℕ, ∀ d ≥ 2, ∀ q₁ q₂ q₃ : Fin N × Fin 3, q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      ∃ U : Op (Fin N × (tc3 d).Qubit), HasDepthAtMost (IsMCZGateUpTo 3) D U ∧
        Implements (blockLogState (tc3 d) (tc3Xrep d) N) U (mczOp {q₁, q₂, q₃}) := by
  refine ⟨6913, ?_⟩
  intro d hd q₁ q₂ q₃ _ _ _
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  exact W45.main_n n N q₁ q₂ q₃
