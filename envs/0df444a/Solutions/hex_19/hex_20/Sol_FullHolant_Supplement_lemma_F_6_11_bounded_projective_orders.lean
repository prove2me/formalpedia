-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_11_bounded_projective_orders
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:30.687212+00:00
-- url     : https://prove2.me/submissions/4a05c207-a0a2-479b-afaf-01013dddf4ac

import Mathlib

set_option autoImplicit false

namespace FullHolantOrd

open Polynomial

/-- If `φ m ≤ N` and `m > 0` then `m ∣ ((N+1)!)^(N+1)`. -/
theorem dvd_of_totient_le (N m : ℕ) (hm : 0 < m) (h : m.totient ≤ N) :
    m ∣ ((N + 1).factorial) ^ (N + 1) := by
  have hM : ((N + 1).factorial) ^ (N + 1) ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  rw [← Nat.factorization_le_iff_dvd hm.ne' hM]
  intro p
  by_cases hk : m.factorization p = 0
  · rw [hk]; exact Nat.zero_le _
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hk)
  set k := m.factorization p with hkdef
  have hdvd : p ^ k ∣ m := Nat.ordProj_dvd m p
  have htot : (p ^ k).totient ≤ N :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hdvd)).trans h
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  rw [Nat.totient_prime_pow hp hkpos] at htot
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hpk : p ^ (k - 1) ≤ N := by
    calc p ^ (k - 1) = p ^ (k - 1) * 1 := by ring
      _ ≤ p ^ (k - 1) * (p - 1) := Nat.mul_le_mul_left _ hp1
      _ ≤ N := htot
  have hpN : p ≤ N + 1 := by
    have : p - 1 ≤ N := by
      calc p - 1 = 1 * (p - 1) := by ring
        _ ≤ p ^ (k - 1) * (p - 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp.pos)
        _ ≤ N := htot
    omega
  have hkN : k ≤ N := by
    have h2 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (k - 1) ≤ p ^ (k - 1) := Nat.pow_le_pow_left hp.two_le _
    omega
  have hfac : 1 ≤ ((N + 1).factorial).factorization p :=
    hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hpN)
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  nlinarith

/-- The Cayley–Hamilton sequence `a k = ∑_{i<k} α^i β^(k-1-i)`. -/
def aseq (α β : ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => α ^ k + β * aseq α β k

theorem aseq_mul (α β : ℂ) (k : ℕ) : aseq α β k * (α - β) = α ^ k - β ^ k := by
  induction k with
  | zero => simp [aseq]
  | succ k ih => simp only [aseq]; linear_combination β * ih

theorem aseq_eq (α : ℂ) (k : ℕ) : aseq α α (k + 1) = (k + 1 : ℂ) * α ^ k := by
  induction k with
  | zero => simp [aseq]
  | succ k ih =>
    simp only [aseq] at ih ⊢
    rw [ih]; push_cast; ring

theorem pow_formula (T : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (hsum : α + β = T.trace) (hprod : α * β = T.det) (k : ℕ) :
    T ^ (k + 1) = aseq α β (k + 1) • T - (T.det * aseq α β k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hCH : T * T = T.trace • T - T.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  induction k with
  | zero => simp [aseq]
  | succ k ih =>
    rw [pow_succ', ih, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hCH]
    have hrec : aseq α β (k + 2) = T.trace * aseq α β (k + 1) - T.det * aseq α β k := by
      rw [← hsum, ← hprod]
      show α ^ (k + 1) + β * (α ^ k + β * aseq α β k) =
        (α + β) * (α ^ k + β * aseq α β k) - α * β * aseq α β k
      ring
    rw [hrec]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem scalar_iff (T : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (hsum : α + β = T.trace) (hprod : α * β = T.det)
    (hT : ¬ ∃ c : ℂ, T = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (k : ℕ) :
    (∃ c : ℂ, T ^ (k + 1) = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔ aseq α β (k + 1) = 0 := by
  rw [pow_formula T α β hsum hprod k]
  constructor
  · rintro ⟨c, hc⟩
    by_contra ha
    apply hT
    refine ⟨(c + T.det * aseq α β k) / aseq α β (k + 1), ?_⟩
    have h2 : aseq α β (k + 1) • T = (c + T.det * aseq α β k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [add_smul, ← hc]; abel
    have h3 := congrArg (fun M => (aseq α β (k + 1))⁻¹ • M) h2
    simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at h3
    rw [div_eq_inv_mul]; exact h3
  · intro ha
    exact ⟨-(T.det * aseq α β k), by rw [ha, zero_smul, zero_sub, neg_smul]⟩

end FullHolantOrd

open FullHolantOrd Polynomial in
theorem solution (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] :
    (∀ (T : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ), (∀ i j, T i j ∈ L) → T.det ≠ 0 → 0 < m →
      (∃ c : ℂ, T ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      (∀ k, 0 < k → k < m → ¬ ∃ c : ℂ, T ^ k = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      m.totient ≤ 2 * Module.finrank ℚ L) ∧
    ∃ M₀ : ℕ, ∀ (T : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ), (∀ i j, T i j ∈ L) → T.det ≠ 0 → 0 < m →
      (∃ c : ℂ, T ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      (∀ k, 0 < k → k < m → ¬ ∃ c : ℂ, T ^ k = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      m ≤ M₀ := by
  have hδ : 0 < Module.finrank ℚ L := Module.finrank_pos
  have part1 : ∀ (T : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ), (∀ i j, T i j ∈ L) → T.det ≠ 0 → 0 < m →
      (∃ c : ℂ, T ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      (∀ k, 0 < k → k < m → ¬ ∃ c : ℂ, T ^ k = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      m.totient ≤ 2 * Module.finrank ℚ L := by
    intro T m hL hdet hm hscal hmin
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have : m = 1 := by omega
      subst this; simp; omega
    -- T is not scalar
    have hT : ¬ ∃ c : ℂ, T = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have := hmin 1 one_pos (by omega)
      simpa using this
    -- eigenvalues
    obtain ⟨α, hα'⟩ := Complex.exists_root (f := C 1 * X ^ 2 + C (-T.trace) * X + C T.det)
      (by rw [degree_quadratic one_ne_zero]; norm_num)
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hα'
    have hα : α ^ 2 - T.trace * α + T.det = 0 := by linear_combination hα'
    set β := T.trace - α with hβ
    have hsum : α + β = T.trace := by rw [hβ]; ring
    have hprod : α * β = T.det := by rw [hβ]; linear_combination -hα
    have hα0 : α ≠ 0 := by rintro rfl; apply hdet; rw [← hprod]; ring
    have hβ0 : β ≠ 0 := by intro h; apply hdet; rw [← hprod, h]; ring
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have ham : aseq α β (m' + 1) = 0 := (scalar_iff T α β hsum hprod hT m').mp hscal
    have hab : α ≠ β := by
      intro h
      rw [← h, aseq_eq] at ham
      rcases mul_eq_zero.mp ham with h1 | h1
      · norm_cast at h1
      · exact hα0 (pow_eq_zero_iff'.mp h1).1
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hab
    have hzero_iff : ∀ k : ℕ, aseq α β k = 0 ↔ (α / β) ^ k = 1 := by
      intro k
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hβ0)]
      have hm := aseq_mul α β k
      constructor
      · intro h; rw [h, zero_mul] at hm; exact sub_eq_zero.mp hm.symm
      · intro h; rw [h, sub_self] at hm; exact (mul_eq_zero.mp hm).resolve_right hsub
    have hprim : IsPrimitiveRoot (α / β) (m' + 1) := by
      refine IsPrimitiveRoot.mk_of_lt _ (by omega) ((hzero_iff _).mp ham) ?_
      intro l hl0 hlm hl1
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      exact hmin (l' + 1) (by omega) hlm ((scalar_iff T α β hsum hprod hT l').mpr
        ((hzero_iff _).mpr hl1))
    -- degree bound
    have htrL : T.trace ∈ L := by
      rw [Matrix.trace_fin_two]; exact L.add_mem (hL 0 0) (hL 1 1)
    have hdetL : T.det ∈ L := by
      rw [Matrix.det_fin_two]
      exact L.sub_mem (L.mul_mem (hL 0 0) (hL 1 1)) (L.mul_mem (hL 0 1) (hL 1 0))
    let t : L := ⟨T.trace, htrL⟩
    let d : L := ⟨T.det, hdetL⟩
    let p : L[X] := C 1 * X ^ 2 + C (-t) * X + C d
    have hpdeg : p.degree = 2 := degree_quadratic one_ne_zero
    have hp0 : p ≠ 0 := by
      intro h; rw [h, degree_zero] at hpdeg; exact absurd hpdeg (by decide)
    have hpα : aeval α p = 0 := by
      simp only [p, map_add, map_mul, aeval_C, aeval_X, map_pow, map_one, map_neg]
      show 1 * α ^ 2 + -T.trace * α + T.det = 0
      linear_combination hα
    have hint : IsIntegral L α := (show IsAlgebraic L α from ⟨p, hp0, hpα⟩).isIntegral
    have hdegmin : (minpoly L α).natDegree ≤ 2 := by
      have := minpoly.degree_le_of_ne_zero L α hp0 hpα
      rw [hpdeg] at this
      exact natDegree_le_of_degree_le this
    have : FiniteDimensional L (IntermediateField.adjoin L {α}) :=
      IntermediateField.adjoin.finiteDimensional hint
    have : FiniteDimensional ℚ (IntermediateField.adjoin L {α}) := Module.Finite.trans L _
    have hEfin : Module.finrank L (IntermediateField.adjoin L {α}) ≤ 2 := by
      rw [IntermediateField.adjoin.finrank hint]; exact hdegmin
    have htower : Module.finrank ℚ (IntermediateField.adjoin L {α}) =
        Module.finrank ℚ L * Module.finrank L (IntermediateField.adjoin L {α}) :=
      (Module.finrank_mul_finrank ℚ L _).symm
    have hαE : α ∈ IntermediateField.adjoin L {α} := IntermediateField.mem_adjoin_simple_self L α
    have htE : T.trace ∈ IntermediateField.adjoin L {α} := by
      have := IntermediateField.algebraMap_mem (IntermediateField.adjoin L {α}) t
      exact this
    have hζE : α / β ∈ IntermediateField.adjoin L {α} :=
      IntermediateField.div_mem _ hαE (IntermediateField.sub_mem _ htE hαE)
    let ζE : IntermediateField.adjoin L {α} := ⟨α / β, hζE⟩
    have hprimE : IsPrimitiveRoot ζE (m' + 1) :=
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap (IntermediateField.adjoin L {α}) ℂ)
        hprim (algebraMap (IntermediateField.adjoin L {α}) ℂ).injective
    have key := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) hprimE hprimE
      (by rw [Nat.lcm_self]; exact cyclotomic.irreducible_rat (by omega))
    rw [Nat.lcm_self] at key
    calc (m' + 1).totient ≤ Module.finrank ℚ (IntermediateField.adjoin L {α}) := key
      _ = Module.finrank ℚ L * Module.finrank L (IntermediateField.adjoin L {α}) := htower
      _ ≤ Module.finrank ℚ L * 2 := Nat.mul_le_mul_left _ hEfin
      _ = 2 * Module.finrank ℚ L := by ring
  refine ⟨part1, ((2 * Module.finrank ℚ L + 1).factorial) ^ (2 * Module.finrank ℚ L + 1), ?_⟩
  intro T m hL hdet hm hscal hmin
  exact Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _)
    (dvd_of_totient_le _ m hm (part1 T m hL hdet hm hscal hmin))
