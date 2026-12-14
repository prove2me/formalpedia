-- Prove2me | solution 1 for NoisyStorageOT.uncertainty_product
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:28:15.421457+00:00
-- url     : https://prove2.me/submissions/c96737e1-4aa4-4d94-8315-f52bf63b8dab

import Definitions.hex_d4.hex_9f.Def_NoisyStorageOT_Protocol1


open Matrix NoisyStorageOT
open scoped ComplexOrder

private theorem bb_data (z : Bool) (b : Basis) :
    (bb84 z b)ᴴ = bb84 z b ∧ bb84 z b * bb84 z b = bb84 z b ∧ (bb84 z b).trace = 1 := by
  cases z <;> cases b <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;> norm_num [bb84, Matrix.mul_apply, Fin.sum_univ_two])
    | norm_num [bb84, Matrix.trace, Fin.sum_univ_two]

private theorem pg_range {k : ℕ} (S : WildeQIT.QChannel (Fin 2) (Fin k)) (b : Basis) :
    1/2 ≤ PgBasis S.apply b ∧ PgBasis S.apply b ≤ 1 := by
  classical
  let ρ := fun z => S.apply (bb84 z b)
  have ht (z : Bool) : (ρ z).trace = 1 := by
    simp only [ρ, WildeQIT.QChannel.apply, Matrix.trace_sum, Matrix.trace_mul_cycle (S.K _) (bb84 z b)]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, S.complete, one_mul, (bb_data z b).2.2]
  have hn (z : Bool) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.PosSemidef) :
      0 ≤ (M * ρ z).trace.re := by
    dsimp only [ρ]
    rw [WildeQIT.QChannel.apply, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_nonneg
    intro j _
    let A := S.K j * bb84 z b
    have he : S.K j * bb84 z b * (S.K j)ᴴ = A * Aᴴ := by
      simp only [A, Matrix.conjTranspose_mul, (bb_data z b).1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (bb84 z b), (bb_data z b).2.1]
    rw [he, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    exact (RCLike.nonneg_iff.mp (hM.conjTranspose_mul_mul_same A).trace_nonneg).1
  let T := fun M : Bool → Matrix (Fin k) (Fin k) ℂ =>
    ∑ z, (M z * ((1/2 : ℂ) • ρ z)).trace.re
  have hub (M : Bool → Matrix (Fin k) (Fin k) ℂ) (hM : IsPOVM M) : T M ≤ 1 := by
    have hsum := hM.2
    rw [Fintype.sum_bool] at hsum
    have h (z : Bool) : (M z * ρ z).trace.re ≤ 1 := by
      have eqn := congrArg (fun A : Matrix (Fin k) (Fin k) ℂ => (A * ρ z).trace.re) hsum
      simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re, one_mul, ht, Complex.one_re] at eqn
      cases z <;> linarith [hn false (M true) (hM.1 _), hn true (M false) (hM.1 _)]
    simp [T, Matrix.trace_smul, Complex.mul_re] 
    linarith [h true, h false]
  let M0 := fun z : Bool => if z then (1 : Matrix (Fin k) (Fin k) ℂ) else 0
  have hp : IsPOVM M0 := by
    refine ⟨fun z => ?_, ?_⟩
    · cases z <;> simp [M0, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
    · simp [M0]
  have hw : T M0 = 1/2 := by simp [T,M0, Matrix.trace_smul, ht]
  change 1/2 ≤ sSup {p | ∃ M, IsPOVM M ∧ p = T M} ∧ _ ≤ 1
  have mem : (1/2 : ℝ) ∈ {p | ∃ M, IsPOVM M ∧ p = T M} := ⟨M0,hp,hw.symm⟩
  have ub : (1:ℝ) ∈ upperBounds {p | ∃ M, IsPOVM M ∧ p = T M} := by
    rintro p ⟨M,hM,rfl⟩; exact hub M hM
  exact ⟨le_csSup ⟨1,ub⟩ mem,csSup_le ⟨_,mem⟩ ub⟩

theorem solution {n : ℕ} (_hn : 1 ≤ n) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
    ∏ i, PgBasis (S i).apply (choiceC' S).other ≤ ∏ i, Delta (S i) ∧
      ∏ i, Delta (S i) ≤ DeltaMax S ^ n := by
  classical
  let p := fun i => PgBasis (S i).apply .plus
  let q := fun i => PgBasis (S i).apply .cross
  have pos (i : Fin n) (b : Basis) : 0 ≤ PgBasis (S i).apply b :=
    (by norm_num : (0:ℝ) ≤ 1/2).trans (pg_range _ _).1
  have p0 : 0 ≤ ∏ i, p i := Finset.prod_nonneg fun i _ => pos i _
  have q0 : 0 ≤ ∏ i, q i := Finset.prod_nonneg fun i _ => pos i _
  have e : ∏ i, Delta (S i) = Real.sqrt ((∏ i,p i)*(∏ i,q i)) := by
    rw [← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun i _ => mul_nonneg (pos i _) (pos i _))]
    rfl
  constructor
  · rw [e]
    by_cases h : (∏ i,q i) ≤ ∏ i,p i
    · change (∏ i, PgBasis (S i).apply (if (∏ i,q i) ≤ ∏ i,p i then Basis.plus else Basis.cross).other) ≤ _
      rw [if_pos h]
      apply Real.le_sqrt_of_sq_le
      change (∏ i,q i)^2 ≤ _
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) q0]
    · change (∏ i, PgBasis (S i).apply (if (∏ i,q i) ≤ ∏ i,p i then Basis.plus else Basis.cross).other) ≤ _
      rw [if_neg h]
      apply Real.le_sqrt_of_sq_le
      change (∏ i,p i)^2 ≤ _
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) p0]
  · calc
      _ ≤ ∏ _i : Fin n, DeltaMax S := Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg _) fun i _ =>
        le_ciSup (Finite.bddAbove_range (fun j => Delta (S j))) i
      _ = _ := by simp

