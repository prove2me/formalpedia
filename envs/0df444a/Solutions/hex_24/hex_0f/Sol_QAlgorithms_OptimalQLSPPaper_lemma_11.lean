-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T10:29:33.003535+00:00
-- url     : https://prove2.me/submissions/f9bb29f0-957e-4bd4-9e27-bba00529e493

import Mathlib
import Definitions.hex_56.hex_b7.Def_QAlgorithms_OptimalQLSPPaper_HistorySystem

set_option autoImplicit false

open scoped Matrix ComplexConjugate
open QAlgorithms QAlgorithms.OptimalQLSPPaper

namespace Lemma11Proof

open scoped Matrix.Norms.L2Operator

private lemma specNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    specNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  change ‖(1 : Matrix ι ι ℂ)‖ ≤ 1
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖act (1 : Matrix ι ι ℂ) x‖ ≤ 1 * ‖x‖
  simp [act]

private lemma specNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : specNorm U ≤ 1 := by
  change ‖U‖ ≤ 1
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖act U x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact le_of_eq (act_norm_of_mem_unitaryGroup hU x)

private lemma unitary_mulVec_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ x, ‖(U *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hnorm : ‖act U x‖ ^ 2 = ‖x‖ ^ 2 := by rw [act_norm_of_mem_unitaryGroup hU x]
  simpa [act, EuclideanSpace.norm_sq_eq, x] using hnorm

private lemma finRotate_iterate_val {n : ℕ} (k : ℕ) (t : Fin n) :
    ((finRotate n)^[k] t).val = (t.val + k) % n := by
  have : NeZero n := ⟨Nat.ne_of_gt t.pos⟩
  induction k with
  | zero => simp [Nat.mod_eq_of_lt t.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one']
    simp [Nat.add_assoc]

private lemma finRotate_iterate_zero {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((finRotate n)^[k] ⟨0, hn⟩).val = k % n := by
  simpa using finRotate_iterate_val k ⟨0, hn⟩

private lemma finRotate_iterate_self {n : ℕ} (t : Fin n) :
    (finRotate n)^[n] t = t := by
  apply Fin.ext
  rw [finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

private lemma stageGate_mem_unitaryGroup {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Fin L → Matrix ι ι ℂ} (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (t : Fin (3 * L)) : stageGate G t ∈ Matrix.unitaryGroup ι ℂ := by
  unfold stageGate
  split_ifs with h1 h2
  · exact hG ⟨t.val, h1⟩
  · exact one_mem _
  · rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (hG _)

private lemma stageGate_compute {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Fin L → Matrix ι ι ℂ) {t : Fin (3 * L)} (ht : t.val < L) :
    stageGate G t = G ⟨t.val, ht⟩ := by
  simp [stageGate, ht]

private lemma stageGate_idle {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Fin L → Matrix ι ι ℂ) {t : Fin (3 * L)} (ht1 : L ≤ t.val) (ht2 : t.val < 2 * L) :
    stageGate G t = 1 := by
  simp [stageGate, Nat.not_lt.mpr ht1, ht2]

private lemma stageGate_uncompute {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Fin L → Matrix ι ι ℂ) {t : Fin (3 * L)} (ht : 2 * L ≤ t.val) :
    stageGate G t = (G ⟨3 * L - 1 - t.val, by have := t.isLt; omega⟩)ᴴ := by
  have h1 : ¬ t.val < L := by omega
  have h2 : ¬ t.val < 2 * L := by omega
  simp [stageGate, h1, h2]

lemma historyU_mem_unitaryGroup {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Fin L → Matrix ι ι ℂ} (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ) :
    historyU G ∈ Matrix.unitaryGroup (Fin (3 * L) × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose]
  by_cases ht : p.1 = q.1
  · have hpq : (p = q) ↔ (p.2 = q.2) := by
      rw [Prod.ext_iff]
      simp [ht]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (finRotate (3 * L) p.1)]
    · have hu := Matrix.mem_unitaryGroup_iff'.mp (stageGate_mem_unitaryGroup hG p.1)
      rw [Matrix.star_eq_conjTranspose] at hu
      have hq1 : q.1 = p.1 := ht.symm
      have hgate : ∑ x : ι, (historyU G)ᴴ p (finRotate (3 * L) p.1, x) *
          historyU G (finRotate (3 * L) p.1, x) q =
          ((stageGate G p.1)ᴴ * stageGate G p.1) p.2 q.2 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.conjTranspose_apply, historyU, Matrix.of_apply, hq1, if_true]
      rw [hgate, hu, Matrix.one_apply]
      simp [hpq]
    · intro t _ hne
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [historyU, Matrix.of_apply, Matrix.conjTranspose_apply, hne, if_false,
        star_zero, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · have hne : finRotate (3 * L) p.1 ≠ finRotate (3 * L) q.1 :=
      fun h => ht ((finRotate (3 * L)).injective h)
    have hpq : p ≠ q := fun h => ht (congrArg Prod.fst h)
    rw [if_neg hpq]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.conjTranspose_apply]
    by_cases hr : r.1 = finRotate (3 * L) p.1
    · have hr2 : r.1 ≠ finRotate (3 * L) q.1 := by rw [hr]; exact hne
      simp only [historyU, Matrix.of_apply, hr2, if_false, mul_zero]
    · simp only [historyU, Matrix.of_apply, hr, if_false, star_zero, zero_mul]

def clockProd {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Fin L → Matrix ι ι ℂ) : ℕ → Fin (3 * L) → Matrix ι ι ℂ
  | 0, _ => 1
  | k + 1, q => stageGate G ((finRotate (3 * L))^[k] q) * clockProd G k q

lemma clockProd_mem_unitaryGroup {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Fin L → Matrix ι ι ℂ} (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (k : ℕ) (q : Fin (3 * L)) : clockProd G k q ∈ Matrix.unitaryGroup ι ℂ := by
  induction k with
  | zero => exact one_mem _
  | succ k ih => exact mul_mem (stageGate_mem_unitaryGroup hG _) ih

lemma historyU_pow_apply {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Fin L → Matrix ι ι ℂ) (k : ℕ) (p q : Fin (3 * L) × ι) :
    ((historyU G) ^ k) p q =
      if p.1 = (finRotate (3 * L))^[k] q.1 then clockProd G k q.1 p.2 q.2 else 0 := by
  induction k generalizing p q with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id_eq, clockProd, Matrix.one_apply]
    by_cases ht : p.1 = q.1
    · have hpq : (p = q) ↔ (p.2 = q.2) := by rw [Prod.ext_iff]; simp [ht]
      simp [ht, hpq]
    · have hpq : p ≠ q := fun h => ht (congrArg Prod.fst h)
      simp [ht, hpq]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single ((finRotate (3 * L))^[k] q.1)]
    · have hmul : ∑ x : ι, historyU G p ((finRotate (3 * L))^[k] q.1, x) *
          ((historyU G) ^ k) ((finRotate (3 * L))^[k] q.1, x) q =
          if p.1 = (finRotate (3 * L))^[k + 1] q.1 then
            clockProd G (k + 1) q.1 p.2 q.2
          else 0 := by
        simp_rw [ih]
        simp only [if_true, Function.iterate_succ_apply']
        by_cases hp : p.1 = finRotate (3 * L) ((finRotate (3 * L))^[k] q.1)
        · rw [if_pos hp]
          simp only [clockProd, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [historyU, hp]
        · rw [if_neg hp]
          refine Finset.sum_eq_zero fun x _ => ?_
          simp only [historyU, Matrix.of_apply, hp, if_false, zero_mul]
      exact hmul
    · intro t _ hne
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ih]
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

private lemma clockProd_add {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Fin L → Matrix ι ι ℂ) (a b : ℕ) (q : Fin (3 * L)) :
    clockProd G (a + b) q = clockProd G b ((finRotate (3 * L))^[a] q) * clockProd G a q := by
  induction b with
  | zero => simp [clockProd]
  | succ b ih =>
    rw [← Nat.add_assoc, clockProd, clockProd, ih, ← mul_assoc]
    congr 1
    rw [Nat.add_comm a b, Function.iterate_add_apply]

private lemma clockProd_idle_of_le {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) {m : ℕ} (hm : m ≤ L) :
    clockProd G m ((finRotate (3 * L))^[L] ⟨0, by omega⟩) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmL : m ≤ L := Nat.le_of_succ_le hm
    rw [clockProd, ih hmL, mul_one]
    have hval : ((finRotate (3 * L))^[m] ((finRotate (3 * L))^[L] ⟨0, by omega⟩)).val = L + m := by
      rw [← Function.iterate_add_apply, finRotate_iterate_zero (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact stageGate_idle G (by omega) (by omega)

private lemma clockProd_cancel_uncompute {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    {m : ℕ} (hm : m ≤ L) :
    clockProd G m ((finRotate (3 * L))^[3 * L - m] ⟨0, by omega⟩) *
      clockProd G m ⟨0, by omega⟩ = 1 := by
  induction m with
  | zero => simp [clockProd]
  | succ m ih =>
    have hmL : m ≤ L := Nat.le_of_succ_le hm
    have hm_lt : m < L := hm
    have hstep : 1 + m = m + 1 := Nat.add_comm 1 m
    have hrot : finRotate (3 * L) ((finRotate (3 * L))^[3 * L - (m + 1)] ⟨0, by omega⟩) =
        (finRotate (3 * L))^[3 * L - m] ⟨0, by omega⟩ := by
      rw [← Function.iterate_succ_apply' (finRotate (3 * L))]
      apply Fin.ext
      rw [finRotate_iterate_zero (by omega), finRotate_iterate_zero (by omega)]
      have heq : (3 * L - (m + 1)).succ = 3 * L - m := by omega
      rw [heq]
    have hq_val : ((finRotate (3 * L))^[3 * L - (m + 1)] ⟨0, by omega⟩).val = 3 * L - 1 - m := by
      rw [finRotate_iterate_zero (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hunc : stageGate G ((finRotate (3 * L))^[3 * L - (m + 1)] ⟨0, by omega⟩) =
        (G ⟨m, hm_lt⟩)ᴴ := by
      rw [stageGate_uncompute G (by omega)]
      exact congrArg (fun i => (G i)ᴴ) (Fin.ext (by dsimp; rw [hq_val]; omega))
    have hm_val : ((finRotate (3 * L))^[m] ⟨0, by omega⟩).val = m := by
      rw [finRotate_iterate_zero (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hcomp : stageGate G ((finRotate (3 * L))^[m] ⟨0, by omega⟩) = G ⟨m, hm_lt⟩ := by
      rw [stageGate_compute G (by omega)]
      exact congrArg G (Fin.ext (by dsimp; rw [hm_val]))
    have h1 : clockProd G (m + 1) ((finRotate (3 * L))^[3 * L - (m + 1)] ⟨0, by omega⟩) =
        clockProd G m ((finRotate (3 * L))^[3 * L - m] ⟨0, by omega⟩) * (G ⟨m, hm_lt⟩)ᴴ := by
      set q0 : Fin (3 * L) := (finRotate (3 * L))^[3 * L - (m + 1)] ⟨0, by omega⟩
      have hadd : clockProd G (m + 1) q0 = clockProd G (1 + m) q0 := by rw [Nat.add_comm m 1]
      rw [hadd, clockProd_add, Function.iterate_one, hrot, clockProd, clockProd,
        Function.iterate_zero, id_eq, mul_one, hunc]
    have h2 : clockProd G (m + 1) ⟨0, by omega⟩ = G ⟨m, hm_lt⟩ * clockProd G m ⟨0, by omega⟩ := by
      rw [clockProd, hcomp]
    have hunit : (G ⟨m, hm_lt⟩)ᴴ * G ⟨m, hm_lt⟩ = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff'.mp (hG ⟨m, hm_lt⟩)
      rwa [Matrix.star_eq_conjTranspose] at hu
    calc clockProd G (m + 1) ((finRotate (3 * L))^[3 * L - (m + 1)] ⟨0, by omega⟩) *
          clockProd G (m + 1) ⟨0, by omega⟩
        = (clockProd G m ((finRotate (3 * L))^[3 * L - m] ⟨0, by omega⟩) * (G ⟨m, hm_lt⟩)ᴴ) *
            (G ⟨m, hm_lt⟩ * clockProd G m ⟨0, by omega⟩) := by rw [h1, h2]
      _ = clockProd G m ((finRotate (3 * L))^[3 * L - m] ⟨0, by omega⟩) *
            (((G ⟨m, hm_lt⟩)ᴴ * G ⟨m, hm_lt⟩) * clockProd G m ⟨0, by omega⟩) := by
            simp only [mul_assoc]
      _ = clockProd G m ((finRotate (3 * L))^[3 * L - m] ⟨0, by omega⟩) *
            clockProd G m ⟨0, by omega⟩ := by rw [hunit, one_mul]
      _ = 1 := ih hmL

private lemma clockProd_three_mul_L_zero {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ) :
    clockProd G (3 * L) ⟨0, by omega⟩ = 1 := by
  have hprod : clockProd G (3 * L) ⟨0, by omega⟩ =
      clockProd G ((L + L) + L) ⟨0, by omega⟩ :=
    congrArg (fun k => clockProd G k ⟨0, by omega⟩) (by omega : 3 * L = (L + L) + L)
  have h2L : (finRotate (3 * L))^[L + L] ⟨0, by omega⟩ =
      (finRotate (3 * L))^[3 * L - L] ⟨0, by omega⟩ := by
    have heq : L + L = 3 * L - L := by omega
    rw [heq]
  rw [hprod, clockProd_add, clockProd_add, clockProd_idle_of_le hL G le_rfl, one_mul, h2L]
  exact clockProd_cancel_uncompute hL G hG le_rfl

private lemma clockProd_three_mul_L_rot {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (k : ℕ) :
    clockProd G (3 * L) ((finRotate (3 * L))^[k] ⟨0, by omega⟩) = 1 := by
  induction k with
  | zero => simpa using clockProd_three_mul_L_zero hL G hG
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set q := (finRotate (3 * L))^[k] ⟨0, by omega⟩
    have hshift : clockProd G (3 * L) (finRotate (3 * L) q) * stageGate G q =
        stageGate G q * clockProd G (3 * L) q := by
      have h1 : clockProd G (1 + 3 * L) q =
          clockProd G (3 * L) (finRotate (3 * L) q) * stageGate G q := by
        rw [clockProd_add, Function.iterate_one, clockProd, clockProd,
          Function.iterate_zero, id_eq, mul_one]
      have h2 : clockProd G (3 * L + 1) q =
          stageGate G q * clockProd G (3 * L) q := by
        rw [clockProd_add, finRotate_iterate_self, clockProd, clockProd,
          Function.iterate_zero, id_eq, mul_one]
      have heq : 1 + 3 * L = 3 * L + 1 := Nat.add_comm 1 (3 * L)
      rw [← h1, ← h2, heq]
    have hunit : stageGate G q * (stageGate G q)ᴴ = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff.mp (stageGate_mem_unitaryGroup hG q)
      rwa [Matrix.star_eq_conjTranspose] at hu
    calc clockProd G (3 * L) (finRotate (3 * L) q)
        = (clockProd G (3 * L) (finRotate (3 * L) q) * stageGate G q) * (stageGate G q)ᴴ := by
            rw [mul_assoc, hunit, mul_one]
      _ = (stageGate G q * clockProd G (3 * L) q) * (stageGate G q)ᴴ := by rw [hshift]
      _ = (stageGate G q * 1) * (stageGate G q)ᴴ := by rw [ih]
      _ = 1 := by rw [mul_one, hunit]

private lemma clockProd_three_mul_L {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (q : Fin (3 * L)) :
    clockProd G (3 * L) q = 1 := by
  have hq : q = (finRotate (3 * L))^[q.val] ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [finRotate_iterate_zero (by omega), Nat.mod_eq_of_lt q.isLt]
  rw [hq]
  exact clockProd_three_mul_L_rot hL G hG q.val

private lemma historyU_pow_three_mul_L {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ) :
    (historyU G) ^ (3 * L) = 1 := by
  ext p q
  rw [historyU_pow_apply, finRotate_iterate_self, clockProd_three_mul_L hL G hG q.1,
    Matrix.one_apply, Matrix.one_apply]
  by_cases ht : p.1 = q.1
  · have hpq : (p = q) ↔ (p.2 = q.2) := by rw [Prod.ext_iff]; simp [ht]
    simp [ht, hpq]
  · have hpq : p ≠ q := fun h => ht (congrArg Prod.fst h)
    simp [ht, hpq]

lemma specNorm_historyA_le_one {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (kappa : ℝ) (hk : 2 < kappa) :
    specNorm (historyA G kappa) ≤ 1 := by
  set α : ℝ := 1 - 2 / kappa
  have hκ0 : 0 < kappa := by linarith
  have hα0 : 0 < α := sub_pos.mpr ((div_lt_one hκ0).mpr hk)
  have hα1 : α < 1 := sub_lt_self 1 (div_pos (by norm_num) hκ0)
  have hU : ‖historyU G‖ ≤ 1 := specNorm_unitary_le_one (historyU_mem_unitaryGroup hG)
  have h1 : ‖(1 : Matrix (Fin (3 * L) × ι) (Fin (3 * L) × ι) ℂ)‖ ≤ 1 := specNorm_one_le
  change ‖historyA G kappa‖ ≤ 1
  unfold historyA
  rw [norm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hsub : ‖(1 : Matrix (Fin (3 * L) × ι) (Fin (3 * L) × ι) ℂ) - ((α : ℝ) : ℂ) • historyU G‖ ≤
      1 + α := by
    calc ‖(1 : Matrix (Fin (3 * L) × ι) (Fin (3 * L) × ι) ℂ) - ((α : ℝ) : ℂ) • historyU G‖
        ≤ ‖(1 : Matrix (Fin (3 * L) × ι) (Fin (3 * L) × ι) ℂ)‖ +
            ‖((α : ℝ) : ℂ) • historyU G‖ := norm_sub_le _ _
      _ = ‖(1 : Matrix (Fin (3 * L) × ι) (Fin (3 * L) × ι) ℂ)‖ + α * ‖historyU G‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0]
      _ ≤ 1 + α * 1 := add_le_add h1 (mul_le_mul_of_nonneg_left hU (le_of_lt hα0))
      _ = 1 + α := by ring
  rw [hhalf]
  linarith

noncomputable def historyInv {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Fin L → Matrix ι ι ℂ) (kappa : ℝ) :
    Matrix (Fin (3 * L) × ι) (Fin (3 * L) × ι) ℂ :=
  ((2 / (1 - (1 - 2 / kappa) ^ (3 * L)) : ℝ) : ℂ) •
    ∑ k ∈ Finset.range (3 * L), (((1 - 2 / kappa : ℝ) : ℂ) ^ k) • (historyU G) ^ k

private lemma historyA_mul_historyInv {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (kappa : ℝ) (hk : 2 < kappa) :
    historyA G kappa * historyInv G kappa = 1 := by
  set α : ℝ := 1 - 2 / kappa
  have hκ0 : 0 < kappa := by linarith
  have hα0 : 0 < α := sub_pos.mpr ((div_lt_one hκ0).mpr hk)
  have hα1 : α < 1 := sub_lt_self 1 (div_pos (by norm_num) hκ0)
  have hαn1 : α ^ (3 * L) < 1 := pow_lt_one₀ (le_of_lt hα0) hα1 (by omega)
  have hden : (1 - α ^ (3 * L)) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hαn1)
  have hgeom : (1 - (α : ℂ) • historyU G) *
      ∑ k ∈ Finset.range (3 * L), ((α : ℂ) ^ k) • (historyU G) ^ k =
      ((1 - α ^ (3 * L) : ℝ) : ℂ) • (1 : Matrix (Fin (3 * L) × ι) (Fin (3 * L) × ι) ℂ) := by
    have hsmul : (∑ k ∈ Finset.range (3 * L), ((α : ℂ) ^ k) • (historyU G) ^ k) =
        ∑ k ∈ Finset.range (3 * L), ((α : ℂ) • historyU G) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_pow]
    rw [hsmul, mul_neg_geom_sum, smul_pow, historyU_pow_three_mul_L hL G hG]
    push_cast
    rw [sub_smul, one_smul]
  have hreal : (1 / 2 : ℝ) * (2 / (1 - α ^ (3 * L))) * (1 - α ^ (3 * L)) = 1 := by
    field_simp
  have hcoeff : (1 / 2 : ℂ) * ((2 / (1 - α ^ (3 * L)) : ℝ) : ℂ) *
      ((1 - α ^ (3 * L) : ℝ) : ℂ) = 1 := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf]
    exact_mod_cast hreal
  unfold historyA historyInv
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hgeom, smul_smul, hcoeff, one_smul]

lemma isUnit_historyA {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (kappa : ℝ) (hk : 2 < kappa) :
    IsUnit (historyA G kappa) :=
  _root_.isUnit_iff_exists_inv.mpr ⟨historyInv G kappa, historyA_mul_historyInv hL G hG kappa hk⟩

lemma historyA_inv_eq {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (kappa : ℝ) (hk : 2 < kappa) :
    (historyA G kappa)⁻¹ = historyInv G kappa :=
  Matrix.inv_eq_right_inv (historyA_mul_historyInv hL G hG kappa hk)

lemma specNorm_historyInv_le {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (kappa : ℝ) (hk : 2 < kappa) :
    specNorm (historyInv G kappa) ≤ kappa := by
  set α : ℝ := 1 - 2 / kappa
  have hκ0 : 0 < kappa := by linarith
  have hα0 : 0 < α := sub_pos.mpr ((div_lt_one hκ0).mpr hk)
  have hα1 : α < 1 := sub_lt_self 1 (div_pos (by norm_num) hκ0)
  have hαn1 : α ^ (3 * L) < 1 := pow_lt_one₀ (le_of_lt hα0) hα1 (by omega)
  have hden_pos : 0 < 1 - α ^ (3 * L) := sub_pos.mpr hαn1
  have hU := historyU_mem_unitaryGroup hG
  change ‖historyInv G kappa‖ ≤ kappa
  unfold historyInv
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) hden_pos)]
  have hsum : ‖∑ k ∈ Finset.range (3 * L), (((α : ℝ) : ℂ) ^ k) • (historyU G) ^ k‖ ≤
      ∑ k ∈ Finset.range (3 * L), α ^ k := by
    calc ‖∑ k ∈ Finset.range (3 * L), (((α : ℝ) : ℂ) ^ k) • (historyU G) ^ k‖
        ≤ ∑ k ∈ Finset.range (3 * L), ‖(((α : ℝ) : ℂ) ^ k) • (historyU G) ^ k‖ :=
            norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (3 * L), α ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0]
            have hUk : ‖(historyU G) ^ k‖ ≤ 1 := specNorm_unitary_le_one (pow_mem hU k)
            calc α ^ k * ‖(historyU G) ^ k‖ ≤ α ^ k * 1 :=
                  mul_le_mul_of_nonneg_left hUk (pow_nonneg (le_of_lt hα0) k)
              _ = α ^ k := mul_one _
  have h1mα : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hα1)
  have hgeom_sum : ∑ k ∈ Finset.range (3 * L), α ^ k = (1 - α ^ (3 * L)) / (1 - α) := by
    rw [geom_sum_eq (ne_of_lt hα1), div_eq_div_iff hαm1 h1mα]
    ring
  have hcancel : (2 / (1 - α ^ (3 * L))) * ((1 - α ^ (3 * L)) / (1 - α)) = kappa := by
    have h1 : (2 / (1 - α ^ (3 * L))) * ((1 - α ^ (3 * L)) / (1 - α)) = 2 / (1 - α) := by
      field_simp [ne_of_gt hden_pos, h1mα]
    rw [h1]
    have h2 : 1 - α = 2 / kappa := by dsimp [α]; ring
    rw [h2]
    field_simp [ne_of_gt hκ0]
  calc (2 / (1 - α ^ (3 * L))) *
        ‖∑ k ∈ Finset.range (3 * L), (((α : ℝ) : ℂ) ^ k) • (historyU G) ^ k‖
      ≤ (2 / (1 - α ^ (3 * L))) * ∑ k ∈ Finset.range (3 * L), α ^ k :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num) (le_of_lt hden_pos))
    _ = (2 / (1 - α ^ (3 * L))) * ((1 - α ^ (3 * L)) / (1 - α)) := by rw [hgeom_sum]
    _ = kappa := hcancel

lemma historyInv_mulVec_historyB_eval {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (psi0 : ι → ℂ) (kappa : ℝ)
    (t : Fin (3 * L)) (x : ι) :
    (historyInv G kappa *ᵥ historyB hL psi0) (t, x) =
      (((2 / (1 - (1 - 2 / kappa) ^ (3 * L)) : ℝ) : ℂ) * ((1 - 2 / kappa : ℝ) : ℂ) ^ t.val) *
        (clockProd G t.val ⟨0, by omega⟩ *ᵥ psi0) x := by
  unfold historyInv
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply]
  have hterm : ∀ k ∈ Finset.range (3 * L),
      ((((1 - 2 / kappa : ℝ) : ℂ) ^ k • (historyU G) ^ k) *ᵥ historyB hL psi0) (t, x) =
        if k = t.val then
          ((1 - 2 / kappa : ℝ) : ℂ) ^ k * (clockProd G k ⟨0, by omega⟩ *ᵥ psi0) x
        else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hgate : (((historyU G) ^ k) *ᵥ historyB hL psi0) (t, x) =
        if k = t.val then (clockProd G k ⟨0, by omega⟩ *ᵥ psi0) x else 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, by omega⟩]
      · have hrot : (t = (finRotate (3 * L))^[k] ⟨0, by omega⟩) ↔ (k = t.val) := by
          rw [Fin.ext_iff, finRotate_iterate_zero (by omega), Nat.mod_eq_of_lt hk]
          exact eq_comm
        by_cases hkt : k = t.val
        · have ht_rot : t = (finRotate (3 * L))^[k] ⟨0, by omega⟩ := hrot.mpr hkt
          rw [if_pos hkt]
          simp only [historyU_pow_apply, historyB, if_true, if_pos ht_rot]
        · have ht_rot : t ≠ (finRotate (3 * L))^[k] ⟨0, by omega⟩ := fun h => hkt (hrot.mp h)
          rw [if_neg hkt]
          simp only [historyU_pow_apply, historyB, if_true, if_neg ht_rot, zero_mul,
            Finset.sum_const_zero]
      · intro s _ hs
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [historyB, hs]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hgate]
    by_cases hkt : k = t.val
    · simp [hkt]
    · simp [hkt]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single t.val]
  · simp [smul_eq_mul, mul_assoc]
  · intro k _ hne
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr t.isLt))

lemma slice_norm_sq {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (psi0 : ι → ℂ) (hpsi : ∑ x, ‖psi0 x‖ ^ 2 = 1) (kappa : ℝ) (hk : 2 < kappa)
    (t : Fin (3 * L)) :
    ∑ x : ι, ‖(historyInv G kappa *ᵥ historyB hL psi0) (t, x)‖ ^ 2 =
      ‖((2 / (1 - (1 - 2 / kappa) ^ (3 * L)) : ℝ) : ℂ)‖ ^ 2 *
        ((1 - 2 / kappa) ^ 2) ^ t.val := by
  set α : ℝ := 1 - 2 / kappa
  have hκ0 : 0 < kappa := by linarith
  have hα0 : 0 < α := sub_pos.mpr ((div_lt_one hκ0).mpr hk)
  have hu := clockProd_mem_unitaryGroup hG t.val ⟨0, by omega⟩
  have hnorm : ∑ x : ι, ‖(clockProd G t.val ⟨0, by omega⟩ *ᵥ psi0) x‖ ^ 2 = 1 := by
    rw [unitary_mulVec_norm_sq hu psi0, hpsi]
  have hα_norm : ‖((α : ℝ) : ℂ)‖ = α := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0]
  have hscalar : ‖((2 / (1 - α ^ (3 * L)) : ℝ) : ℂ) * ((α : ℂ) ^ t.val)‖ ^ 2 =
      ‖((2 / (1 - α ^ (3 * L)) : ℝ) : ℂ)‖ ^ 2 * (α ^ 2) ^ t.val := by
    rw [norm_mul, mul_pow, norm_pow, hα_norm]
    congr 1
    rw [← pow_mul, Nat.mul_comm t.val 2, pow_mul]
  calc ∑ x : ι, ‖(historyInv G kappa *ᵥ historyB hL psi0) (t, x)‖ ^ 2
      = ∑ x : ι, ‖((2 / (1 - α ^ (3 * L)) : ℝ) : ℂ) * ((α : ℂ) ^ t.val)‖ ^ 2 *
          ‖(clockProd G t.val ⟨0, by omega⟩ *ᵥ psi0) x‖ ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [historyInv_mulVec_historyB_eval hL G psi0 kappa t x, norm_mul, mul_pow]
    _ = ‖((2 / (1 - α ^ (3 * L)) : ℝ) : ℂ) * ((α : ℂ) ^ t.val)‖ ^ 2 *
          ∑ x : ι, ‖(clockProd G t.val ⟨0, by omega⟩ *ᵥ psi0) x‖ ^ 2 := by
            rw [← Finset.mul_sum]
    _ = ‖((2 / (1 - α ^ (3 * L)) : ℝ) : ℂ)‖ ^ 2 * (α ^ 2) ^ t.val := by
            rw [hnorm, mul_one, hscalar]

lemma alpha_geom_ineq (L : ℕ) (hL : 0 < L) (kappa : ℝ) (hk : 2 < kappa) (Csq : ℝ)
    (hCsq : 0 ≤ Csq) :
    (1 - 2 / kappa) ^ (4 * L) / 3 * (Csq * ∑ k ∈ Finset.range (3 * L), ((1 - 2 / kappa) ^ 2) ^ k) ≤
      Csq * ∑ k ∈ Finset.Ico L (2 * L), ((1 - 2 / kappa) ^ 2) ^ k := by
  set α : ℝ := 1 - 2 / kappa
  have hκ0 : 0 < kappa := by linarith
  have hα0 : 0 < α := sub_pos.mpr ((div_lt_one hκ0).mpr hk)
  have hα1 : α < 1 := sub_lt_self 1 (div_pos (by norm_num) hκ0)
  have hα2_0 : 0 ≤ α ^ 2 := sq_nonneg α
  have hα2_1 : α ^ 2 ≤ 1 := by
    have hle : α ≤ 1 := le_of_lt hα1
    nlinarith
  have hupper : ∑ k ∈ Finset.range (3 * L), (α ^ 2) ^ k ≤ (3 * L : ℝ) := by
    calc ∑ k ∈ Finset.range (3 * L), (α ^ 2) ^ k
        ≤ ∑ _k ∈ Finset.range (3 * L), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => pow_le_one₀ hα2_0 hα2_1
      _ = (3 * L : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            push_cast
            rfl
  have hlower : (L : ℝ) * α ^ (4 * L) ≤ ∑ k ∈ Finset.Ico L (2 * L), (α ^ 2) ^ k := by
    have h4L : α ^ (4 * L) = (α ^ 2) ^ (2 * L) := by
      rw [← pow_mul]
      congr 1
      omega
    calc (L : ℝ) * α ^ (4 * L)
        = ((Finset.Ico L (2 * L)).card : ℝ) * α ^ (4 * L) := by
            rw [Nat.card_Ico]
            have heq : 2 * L - L = L := by omega
            rw [heq]
      _ = ∑ _k ∈ Finset.Ico L (2 * L), α ^ (4 * L) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico L (2 * L), (α ^ 2) ^ k := by
            refine Finset.sum_le_sum fun k hkmem => ?_
            rw [Finset.mem_Ico] at hkmem
            rw [h4L]
            exact pow_le_pow_of_le_one hα2_0 hα2_1 (by omega)
  have hpref : 0 ≤ α ^ (4 * L) / 3 :=
    div_nonneg (pow_nonneg (le_of_lt hα0) _) (by norm_num)
  have hfac : α ^ (4 * L) / 3 * (Csq * (3 * L : ℝ)) = Csq * ((L : ℝ) * α ^ (4 * L)) := by ring
  calc α ^ (4 * L) / 3 * (Csq * ∑ k ∈ Finset.range (3 * L), (α ^ 2) ^ k)
      ≤ α ^ (4 * L) / 3 * (Csq * (3 * L : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hupper hCsq) hpref
    _ = Csq * ((L : ℝ) * α ^ (4 * L)) := hfac
    _ ≤ Csq * ∑ k ∈ Finset.Ico L (2 * L), (α ^ 2) ^ k :=
          mul_le_mul_of_nonneg_left hlower hCsq

private lemma clockProd_idle {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) {m : ℕ} (hm : m ≤ L) :
    clockProd G (L + m) ⟨0, by omega⟩ = clockProd G L ⟨0, by omega⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmL : m ≤ L := Nat.le_of_succ_le hm
    rw [← Nat.add_assoc, clockProd, ih hmL]
    have hval : ((finRotate (3 * L))^[L + m] ⟨0, by omega⟩).val = L + m := by
      rw [finRotate_iterate_zero (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [stageGate_idle G (by omega) (by omega), one_mul]

private lemma clockProd_compute_mulVec {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (psi0 : ι → ℂ) {k : ℕ} (hk : k ≤ L) :
    clockProd G k ⟨0, by omega⟩ *ᵥ psi0 =
      (List.ofFn fun i : Fin k => G ⟨i.val, by omega⟩).foldl (fun v g => g *ᵥ v) psi0 := by
  induction k with
  | zero =>
    simp [clockProd, Matrix.one_mulVec]
  | succ k ih =>
    have hkL : k ≤ L := Nat.le_of_succ_le hk
    have hval : ((finRotate (3 * L))^[k] ⟨0, by omega⟩).val = k := by
      rw [finRotate_iterate_zero (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hgate : stageGate G ((finRotate (3 * L))^[k] ⟨0, by omega⟩) = G ⟨k, hk⟩ := by
      rw [stageGate_compute G (by omega)]
      exact congrArg G (Fin.ext (by dsimp; rw [hval]))
    rw [clockProd, hgate, ← Matrix.mulVec_mulVec, ih hkL, List.ofFn_succ_last, List.foldl_concat]
    simp only [Fin.val_castSucc, Fin.val_last]

lemma middleClock_clockProd_mulVec {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : 0 < L) (G : Fin L → Matrix ι ι ℂ) (psi0 : ι → ℂ)
    {t : Fin (3 * L)} (ht : IsMiddleClock t) :
    clockProd G t.val ⟨0, by omega⟩ *ᵥ psi0 = circuitApply G psi0 := by
  have h1 : L ≤ t.val := ht.1
  have h2 : t.val < 2 * L := ht.2
  have hsplit : t.val = L + (t.val - L) := by omega
  rw [hsplit, clockProd_idle hL G (by omega), clockProd_compute_mulVec hL G psi0 le_rfl]
  rfl

end Lemma11Proof

section
attribute [local instance] Classical.propDecidable

private lemma filter_prod_middleClock {ι : Type} [Fintype ι] (L : ℕ)
    (f : Fin (3 * L) × ι → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (3 * L) × ι => IsMiddleClock p.1), f p =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (3 * L) => IsMiddleClock t), ∑ x : ι, f (t, x) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rfl
  · simp

private lemma filter_middleClock_eq_Ico (L : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin (3 * L) => IsMiddleClock t), g t.val =
      ∑ k ∈ Finset.Ico L (2 * L), g k := by
  rw [Finset.sum_filter]
  have h1 : (∑ t : Fin (3 * L), if IsMiddleClock t then g t.val else 0) =
      ∑ t : Fin (3 * L), if L ≤ t.val ∧ t.val < 2 * L then g t.val else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : IsMiddleClock t
    · have ht' : L ≤ t.val ∧ t.val < 2 * L := ht
      simp only [if_pos ht, if_pos ht']
    · have ht' : ¬ (L ≤ t.val ∧ t.val < 2 * L) := ht
      simp only [if_neg ht, if_neg ht']
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => if L ≤ k ∧ k < 2 * L then g k else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (L : ℕ) (hL : 0 < L)
    (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (psi0 : ι → ℂ) (hpsi : ∑ x, ‖psi0 x‖ ^ 2 = 1) (kappa : ℝ) (hk : 2 < kappa) :
    historyU G ∈ Matrix.unitaryGroup (Fin (3 * L) × ι) ℂ ∧
    specNorm (historyA G kappa) ≤ 1 ∧
    IsUnit (historyA G kappa) ∧
    specNorm (historyA G kappa)⁻¹ ≤ kappa ∧
    let v := (historyA G kappa)⁻¹ *ᵥ historyB hL psi0
    (1 - 2 / kappa) ^ (4 * L) / 3 * ∑ p, ‖v p‖ ^ 2 ≤
        ∑ p ∈ Finset.univ.filter (fun p : Fin (3 * L) × ι => IsMiddleClock p.1), ‖v p‖ ^ 2 ∧
    ∀ t : Fin (3 * L), IsMiddleClock t →
      ∃ c : ℂ, ∀ x, v (t, x) = c * circuitApply G psi0 x := by
  have hU : historyU G ∈ Matrix.unitaryGroup (Fin (3 * L) × ι) ℂ :=
    Lemma11Proof.historyU_mem_unitaryGroup hG
  have hA : specNorm (historyA G kappa) ≤ 1 :=
    Lemma11Proof.specNorm_historyA_le_one G hG kappa hk
  have hUnit : IsUnit (historyA G kappa) :=
    Lemma11Proof.isUnit_historyA hL G hG kappa hk
  have hInvEq : (historyA G kappa)⁻¹ = Lemma11Proof.historyInv G kappa :=
    Lemma11Proof.historyA_inv_eq hL G hG kappa hk
  have hInvNorm : specNorm (historyA G kappa)⁻¹ ≤ kappa := by
    rw [hInvEq]
    exact Lemma11Proof.specNorm_historyInv_le hL G hG kappa hk
  refine ⟨hU, hA, hUnit, hInvNorm, ?_, ?_⟩
  · rw [hInvEq]
    set Csq : ℝ := ‖((2 / (1 - (1 - 2 / kappa) ^ (3 * L)) : ℝ) : ℂ)‖ ^ 2
    have htotal : ∑ p : Fin (3 * L) × ι,
          ‖(Lemma11Proof.historyInv G kappa *ᵥ historyB hL psi0) p‖ ^ 2 =
        Csq * ∑ k ∈ Finset.range (3 * L), ((1 - 2 / kappa) ^ 2) ^ k := by
      rw [Fintype.sum_prod_type]
      simp_rw [Lemma11Proof.slice_norm_sq hL G hG psi0 hpsi kappa hk]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => ((1 - 2 / kappa) ^ 2) ^ k)]
    have hmid : ∑ p ∈ Finset.univ.filter (fun p : Fin (3 * L) × ι => IsMiddleClock p.1),
          ‖(Lemma11Proof.historyInv G kappa *ᵥ historyB hL psi0) p‖ ^ 2 =
        Csq * ∑ k ∈ Finset.Ico L (2 * L), ((1 - 2 / kappa) ^ 2) ^ k := by
      rw [filter_prod_middleClock]
      have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin (3 * L) => IsMiddleClock t),
            ∑ x : ι, ‖(Lemma11Proof.historyInv G kappa *ᵥ historyB hL psi0) (t, x)‖ ^ 2 =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (3 * L) => IsMiddleClock t),
            Csq * ((1 - 2 / kappa) ^ 2) ^ t.val := by
        refine Finset.sum_congr rfl fun t _ => ?_
        exact Lemma11Proof.slice_norm_sq hL G hG psi0 hpsi kappa hk t
      rw [hcongr, filter_middleClock_eq_Ico L (fun k => Csq * ((1 - 2 / kappa) ^ 2) ^ k),
        ← Finset.mul_sum]
    rw [htotal, hmid]
    exact Lemma11Proof.alpha_geom_ineq L hL kappa hk Csq (sq_nonneg _)
  · intro t ht
    refine ⟨((2 / (1 - (1 - 2 / kappa) ^ (3 * L)) : ℝ) : ℂ) *
        ((1 - 2 / kappa : ℝ) : ℂ) ^ t.val, fun x => ?_⟩
    rw [hInvEq, Lemma11Proof.historyInv_mulVec_historyB_eval hL G psi0 kappa t x,
      Lemma11Proof.middleClock_clockProd_mulVec hL G psi0 ht]

end
