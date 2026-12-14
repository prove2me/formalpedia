-- Prove2me | solution 1 for NoisyStorageOT.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:30:31.977515+00:00
-- url     : https://prove2.me/submissions/f9ac29ee-a5d4-4f5c-ab1a-f53ec5b0bf84

import Theorems.hex_8f.hex_06.Thm_NoisyStorageOT_lemma_4
import Theorems.hex_1a.hex_e5.Thm_NoisyStorageOT_uncertainty_product
import Theorems.hex_67.hex_a2.Thm_NoisyStorageOT_syndrome_basis_privacy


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

private theorem delta_nonneg {k : ℕ} (S : WildeQIT.QChannel (Fin 2) (Fin k)) : 0 ≤ Delta S :=
  Real.sqrt_nonneg _

private theorem average_bound {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
    Real.sqrt ((1/2^n : ℝ) * ∏ i, (1 + PgBasis (S i).apply (choiceC' S).other)) ≤
      DeltaMax S ^ (Real.logb 2 (4/3)/2 * (n:ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hp : 0 ≤ DeltaMax S := (delta_nonneg (S (Classical.arbitrary _))).trans
    (le_ciSup (Finite.bddAbove_range (fun i => Delta (S i))) _)
  have hu := uncertainty_product hn S
  have h := lemma_4 n (DeltaMax S) hp _ (fun i => pg_range (S i) _) (hu.1.trans hu.2)
  calc
    _ ≤ Real.sqrt (DeltaMax S ^ (Real.logb 2 (4/3)*(n:ℝ))) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp]; congr 1; ring

private theorem basis_average {n : ℕ} (b : Basis) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (1/2^n : ℝ) * (∑ θ : Fin n → Basis, Real.sqrt (∏ i ∈ indexSet θ b,q i)) ≤
      Real.sqrt ((1/2^n : ℝ) * ∏ i, (1+q i)) := by
  classical
  have hu : (Finset.univ : Finset Basis) = {.plus,.cross} := rfl
  have card : Fintype.card Basis = 2 := by rw [Fintype.card,hu]; decide
  let p := fun θ : Fin n → Basis => ∏ i ∈ indexSet θ b,q i
  have hsum : (∑ θ, p θ) = ∏ i, (1+q i) := by
    have h1 (i : Fin n) : (∑ t : Basis, if t = b then q i else 1) = 1+q i := by
      cases b <;> simp [hu, add_comm]
    simp_rw [← h1]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun θ _ => by simp [p,indexSet,Finset.prod_filter]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n → Basis)))
    (fun _ => (1:ℝ)) (fun θ => Real.sqrt (p θ))
  have hp (θ) : 0 ≤ p θ := Finset.prod_nonneg fun i _ => hq i
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Real.sq_sqrt (hp _), Fintype.card_fun,card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  apply Real.le_sqrt_of_sq_le
  rw [← hsum]
  change ((1/2^n : ℝ) * ∑ θ, Real.sqrt (p θ))^2 ≤ _
  have hp2 : 0 < (2:ℝ)^n := by positivity
  field_simp
  linarith only [h]

theorem solution {m ℓ k k' : ℕ} (hm : 1 ≤ m) (𝓕 : Finset (Hash m ℓ)) (h𝓕 : IsTwoUniversal 𝓕)
    {d : Fin m → ℕ} (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i)))
    (synBar : (Fin m → Basis) → (Fin m → Bool) → (Fin k → Bool))
    (synC : (Fin m → Basis) → (Fin m → Bool) → (Fin k' → Bool))
    (perr : ℝ) (_hp0 : 0 ≤ perr) (_hp1 : perr < 1 / 2)
    (hk : (k : ℝ) ≤ (m : ℝ) * WildeQIT.binaryEntropy perr / 2) :
    deltaSecSyn 𝓕 S synBar synC ≤
      (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1 + WildeQIT.binaryEntropy perr * (m : ℝ) / 4) *
        DeltaMax S ^ (Real.logb 2 (4 / 3) / 2 * (m : ℝ)) := by
  have h := syndrome_basis_privacy 𝓕 h𝓕 S synBar synC
  have hq (i : Fin m) : 0 ≤ PgBasis (S i).apply (choiceC' S).other :=
    (by norm_num : (0:ℝ) ≤ 1/2).trans (pg_range _ _).1
  apply h.trans
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [hk]
  · exact (basis_average _ _ hq).trans (average_bound hm S)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  · positivity

