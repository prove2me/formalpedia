-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P38.dephasingCharacterizations
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:38:56.775915+00:00
-- url     : https://prove2.me/submissions/53603566-9fba-456d-b41e-6e81212becb5

import Definitions.hex_a6.hex_97.Def_QAlgorithms_Papers_Independent_Bridge50_P38

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open QAlgorithms

open QAlgorithms.Papers.Independent.Bridge50.P38


open QAlgorithms.Papers.Independent.Information100.P80 (log2)

open QAlgorithms.Papers.Independent.Information100.P63 (normalQuantile)

open QAlgorithms.Papers.Independent.Dependency50.P36
  (relativeEntropyFinite pairInformationVariance)

open QAlgorithms.Papers.Independent.Dependency50.P35
  (columnProjector pinch marginalAB marginalAC)

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification singleUseInformation coherentInformation)

open QAlgorithms.Papers.Independent.Gap48.P23 (CompletelyPositive)

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B C : Type} [Fintype A] [DecidableEq A]

variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]


lemma p38_rootSum (d : ℕ) [NeZero d] (a b : Fin d) :
    ∑ j : Fin d, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a.val + 1 : ℕ) : ℂ) / (d : ℂ)) *
      conj (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((b.val + 1 : ℕ) : ℂ) / (d : ℂ)))) ^ (j : ℕ) =
      if a = b then (d : ℂ) else 0 := by
  have hd : d ≠ 0 := NeZero.ne d
  set ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have he : ∀ k : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / (d : ℂ)) = ζ ^ k := by
    intro k
    rw [hζdef, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hc : conj ζ = ζ⁻¹ := by
    rw [hζdef, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [map_div₀, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
    ring
  rw [he, he, map_pow, hc, inv_pow]
  set w := ζ ^ (a.val + 1) * (ζ ^ (b.val + 1))⁻¹ with hw
  rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j) d]
  by_cases hab : a = b
  · subst hab
    have : w = 1 := by rw [hw]; exact mul_inv_cancel₀ (pow_ne_zero _ hζ0)
    simp [this]
  · rw [if_neg hab]
    have hw1 : w ≠ 1 := by
      intro h1
      apply hab
      have h2 : ζ ^ (a.val + 1) = ζ ^ (b.val + 1) := by
        rw [hw] at h1
        exact (mul_inv_eq_one₀ (pow_ne_zero _ hζ0)).mp h1
      rw [pow_succ, pow_succ] at h2
      have h3 := mul_right_cancel₀ hζ0 h2
      exact Fin.ext (hζ.pow_inj a.isLt b.isLt h3)
    have hwd : w ^ d = 1 := by
      rw [hw, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (a.val+1), mul_comm (b.val+1),
        pow_mul, pow_mul, hζ.pow_eq_one]
      simp
    rw [geom_sum_eq hw1, hwd, sub_self, zero_div]

lemma p38_clause1 (d : ℕ) [NeZero d]
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    firstAction (T := Fin d) (pinch (U : Matrix (Fin d) (Fin d) ℂ)) (pureDensity (finiteMaxEntangled (Fin d))) =
      ((d : ℂ)⁻¹) • ∑ i, Matrix.kronecker (columnProjector (U : Matrix (Fin d) (Fin d) ℂ) i)
        (fun a b => conj (columnProjector (U : Matrix (Fin d) (Fin d) ℂ) i a b)) := by
  have hs : ((Real.sqrt (d:ℝ) : ℂ))⁻¹ * ((Real.sqrt (d:ℝ) : ℂ))⁻¹ = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  generalize (U : Matrix (Fin d) (Fin d) ℂ) = V
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  have hblk : (fun i j => pureDensity (finiteMaxEntangled (Fin d)) (i, p2) (j, q2) :
      Matrix (Fin d) (Fin d) ℂ) = Matrix.of (fun i j => if i = p2 ∧ j = q2 then (d : ℂ)⁻¹ else 0) := by
    ext i j
    simp only [pureDensity, finiteMaxEntangled, Matrix.of_apply, Fintype.card_fin]
    by_cases hi : i = p2 <;> by_cases hj : j = q2 <;> simp [hi, hj, ← hs]
  simp only [firstAction]
  rw [hblk]
  have hcp : ∀ k, columnProjector V k =
      Matrix.of (fun i j => V i k * conj (V j k)) :=
    fun k => rfl
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  unfold pinch
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hcp x]
  simp only [Matrix.kronecker, Matrix.kroneckerMap, Matrix.mul_apply, Matrix.of_apply, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul, Complex.conj_conj, ite_and]
  ring

lemma p38_clause2 (d : ℕ) [NeZero d]
    (U : Matrix.unitaryGroup (Fin d) ℂ) : ∀ rho : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix rho →
      pinch (U : Matrix (Fin d) (Fin d) ℂ) rho = ((d : ℂ)⁻¹) •
        ∑ j : Fin d, conjSuperop (basisClock U ^ j.val) rho := by
  intro rho _
  set W : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ) with hWdef
  have h1 : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have h2 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  set e : Fin d → ℂ := fun k => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k.val + 1 : ℕ) : ℂ) / (d : ℂ)) with he
  have hD : QAlgorithms.Papers.Independent.Gap48.P03.clockUnitary d = Matrix.diagonal e := rfl
  have hpow : ∀ j : ℕ, basisClock U ^ j = W * Matrix.diagonal (fun k => e k ^ j) * Wᴴ := by
    intro j
    induction j with
    | zero => simp [h2]
    | succ j ih =>
      rw [pow_succ, ih, basisClock, hD, ← hWdef]
      have : Matrix.diagonal (fun k => e k ^ (j+1)) = Matrix.diagonal (fun k => e k ^ j) * Matrix.diagonal e := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1
      rw [this]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul]
  set M := Wᴴ * rho * W with hM
  have hrho : rho = W * M * Wᴴ := by
    rw [hM]; simp only [← Matrix.mul_assoc]; rw [h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hcp : ∀ k, columnProjector W k = W * Matrix.single k k 1 * Wᴴ := by
    intro k; ext a b
    simp [columnProjector, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and]
  have hL : pinch W rho = W * (∑ k, Matrix.single k k (1:ℂ) * M * Matrix.single k k 1) * Wᴴ := by
    rw [pinch, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcp, hrho]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul]
  have hR : ∀ j : Fin d, conjSuperop (basisClock U ^ j.val) rho =
      W * (Matrix.diagonal (fun k => e k ^ j.val) * M * (Matrix.diagonal (fun k => e k ^ j.val))ᴴ) * Wᴴ := by
    intro j
    rw [hpow, conjSuperop, hrho]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul]
  rw [hL]
  simp_rw [hR]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, smul_eq_mul, Pi.star_apply, star_pow]
  have hrs : ∑ j : Fin d, (e a * conj (e b)) ^ (j : ℕ) = if a = b then (d : ℂ) else 0 :=
    p38_rootSum d a b
  have hR2 : ∑ x : Fin d, e a ^ (x:ℕ) * M a b * star (e b) ^ (x:ℕ) =
      M a b * ∑ x : Fin d, (e a * conj (e b)) ^ (x:ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow]; simp only [Complex.star_def]; ring
  rw [hR2, hrs]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [Matrix.mul_apply, Matrix.single_apply, ite_and]
  by_cases hab : a = b
  · subst hab; simp [hd]; field_simp
  · simp [hab]; intro h; exact absurd h.symm hab

theorem solution (d : ℕ) [NeZero d]
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    firstAction (T := Fin d) (pinch (U : Matrix (Fin d) (Fin d) ℂ)) (pureDensity (finiteMaxEntangled (Fin d))) =
      ((d : ℂ)⁻¹) • ∑ i, Matrix.kronecker (columnProjector (U : Matrix (Fin d) (Fin d) ℂ) i)
        (fun a b => conj (columnProjector (U : Matrix (Fin d) (Fin d) ℂ) i a b)) ∧
    ∀ rho : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix rho →
      pinch (U : Matrix (Fin d) (Fin d) ℂ) rho = ((d : ℂ)⁻¹) •
        ∑ j : Fin d, conjSuperop (basisClock U ^ j.val) rho :=
  ⟨p38_clause1 d U, p38_clause2 d U⟩

end
