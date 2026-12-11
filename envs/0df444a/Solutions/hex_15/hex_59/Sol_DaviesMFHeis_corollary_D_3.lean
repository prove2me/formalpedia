-- Prove2me | solution 1 for DaviesMFHeis.corollary_D_3
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T21:00:14.546906+00:00
-- url     : https://prove2.me/submissions/4c60734e-63a1-4a8e-8119-100d9c1b133b

/- Adapted from the Apache-2.0 Formal Papers formalization of arXiv:2607.21798v1. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_6c.hex_f8.Thm_DaviesMFHeis_proposition_3_10

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Energy conventions in the mean-field Heisenberg model

The energies in Appendix A.3.3 refer to the Hamiltonian in Eq. (1.1). Section 2
uses a shifted and rescaled energy. The following identities compare their Gibbs
weights and the Metropolis factors in Definition 2.5 on common spin sectors.
-/

namespace Papers.arxiv_2607_21798

section

/-- Energy in a spin-`s` sector from the last display of Appendix A.3.3. -/
noncomputable def pairEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  3 / 8 - s * (s + 1) / (2 * (n : ℕ))

/-- Shifted and rescaled energy in Proposition 2.3 and Remark 2.4. -/
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)

/-- Formula for the working sector energy. -/
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl

/-- Working energy gap between adjacent spin sectors. -/
theorem workingEnergy_sub_succ (n : ℕ+) (s : ℝ) :
    workingEnergy n s - workingEnergy n (s + 1) = 2 * (s + 1) / (n : ℕ) := by
  simp only [workingEnergy]
  ring

/-- Exact relation between the sector energy conventions. -/
theorem pairEnergy_eq (n : ℕ+) (s : ℝ) :
    pairEnergy n s = 3 / 8 + workingEnergy n s / 2 := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  unfold pairEnergy workingEnergy
  field_simp
  ring

/-- The additive shift disappears from a Bohr frequency. -/
theorem pairEnergy_sub (n : ℕ+) (s t : ℝ) :
    pairEnergy n s - pairEnergy n t = (workingEnergy n s - workingEnergy n t) / 2 := by
  rw [pairEnergy_eq, pairEnergy_eq]
  ring

/-- The unnormalized Gibbs weights differ by a sector-independent factor at matched temperatures. -/
theorem pairEnergy_boltzmann (n : ℕ+) (β s : ℝ) :
    Real.exp (-β * pairEnergy n s) =
      Real.exp (-β * (3 / 8)) * Real.exp (-(β / 2) * workingEnergy n s) := by
  rw [← Real.exp_add, pairEnergy_eq]
  congr 1
  ring

/-- Equality of each Metropolis coefficient after matching the inverse temperatures. -/
theorem pairEnergy_metropolis (n : ℕ+) (β s t : ℝ) :
    min 1 (Real.exp (-β * (pairEnergy n s - pairEnergy n t))) =
      min 1 (Real.exp (-(β / 2) * (workingEnergy n s - workingEnergy n t))) := by
  rw [pairEnergy_sub]
  ring_nf

/-- For two qubits the spin-zero to spin-one level spacing distinguishes the conventions. -/
theorem two_qubit_level_spacings :
    pairEnergy 2 0 - pairEnergy 2 1 = 1 / 2 ∧ workingEnergy 2 0 - workingEnergy 2 1 = 1 := by
  norm_num [pairEnergy, workingEnergy]

end

end Papers.arxiv_2607_21798

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-!
# Spin-sector weights in Appendix D.1

Set `k = n/2 - s` and `j = 2s`. Then `n = 2k + j` and every pair of
natural numbers gives an admissible spin, including both parities of the system size.
-/

namespace Papers.arxiv_2607_21798

section

/-- The multiplicity in Theorem 2.2(iii), written in integer spin coordinates. -/
def spinMultiplicity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, j =>
    (2 * (k + 1) + j).choose (k + 1) - (2 * (k + 1) + j).choose k

/-- A uniform formula including the one-dimensional symmetric sector at `k=0`. -/
theorem spinMultiplicity_eq_binomialDifference (k j : ℕ) :
    spinMultiplicity k j = (2 * k + j).choose k -
      (if k = 0 then 0 else (2 * k + j).choose (k - 1)) := by
  cases k <;> simp [spinMultiplicity]

/-- The product of the two dimensions in Theorem 2.2(ii–iii). -/
def spinSectorDimension (k j : ℕ) : ℕ :=
  (j + 1) * spinMultiplicity k j

/-- The dimension counts one spin multiplet per multiplicity-space dimension. -/
theorem spinSectorDimension_def (k j : ℕ) :
    spinSectorDimension k j = (j + 1) * spinMultiplicity k j := by
  simp [spinSectorDimension]

/-- Equation (D.13) in integer spin coordinates. Multiplication by the positive
denominator also expresses the identity exactly over the natural numbers. -/
theorem spinSectorDimension_mul (k j : ℕ) :
    spinSectorDimension k j * (k + j + 1) = (j + 1) ^ 2 * (2 * k + j).choose k := by
  cases k with
  | zero => simp [spinSectorDimension, spinMultiplicity, sq]
  | succ k =>
    let n := 2 * (k + 1) + j
    have hle : n.choose k ≤ n.choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [n]; omega)
    have hratio := Nat.choose_succ_right_eq n k
    have hn : n - k = k + 1 + j + 1 := by dsimp [n]; omega
    rw [hn] at hratio
    change ((j + 1) * (n.choose (k + 1) - n.choose k)) * _ = _ * n.choose (k + 1)
    have hd := Nat.sub_add_cancel hle
    have h : (n.choose (k + 1) - n.choose k) * (k + 1 + j + 1) =
        (j + 1) * n.choose (k + 1) := by
      let d := n.choose (k + 1) - n.choose k
      change d * _ = _
      have he : d * (k + 1 + j + 1) + n.choose k * (k + 1 + j + 1) =
          n.choose (k + 1) * (k + 1 + j + 1) := by
        rw [← Nat.add_mul, hd]
      nlinarith only [he, hratio]
    calc
      _ = (j + 1) * ((n.choose (k + 1) - n.choose k) * (k + 1 + j + 1)) := by ring
      _ = _ := by rw [h]; ring

/-- Exact real-valued version of the spin-sector dimension formula. -/
theorem spinSectorDimension_eq (k j : ℕ) :
    (spinSectorDimension k j : ℝ) =
      ((j : ℝ) + 1) ^ 2 / ((k : ℝ) + j + 1) * (2 * k + j).choose k := by
  have h : (spinSectorDimension k j : ℝ) * (k + j + 1 : ℝ) =
      ((j : ℝ) + 1) ^ 2 * (2 * k + j).choose k := by
    exact_mod_cast spinSectorDimension_mul k j
  have hpos : (0 : ℝ) < k + j + 1 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  exact h

/-- At maximal spin, the symmetric sector has dimension `n+1`. -/
theorem spinSectorDimension_max (n : ℕ) : spinSectorDimension 0 n = n + 1 := by
  simp [spinSectorDimension, spinMultiplicity]

/-- The printed reciprocal comparison in the proof of the dimension estimate
fails at the valid pair `n=2, s=0`; both denominators are positive. -/
theorem printed_spin_smoothing_counterexample :
    ¬ (1 / (((2 : ℝ) / 2 + 0) * (2 / 2 - 0)) ≤ 2 / ((2 / 2) ^ 2 - 0 ^ 2 + 2)) := by
  norm_num

/-- For interior spins both `a=n/2-s` and `b=n/2+s` are at least one.
Replacing `ab` by `ab+n` costs at most a factor of three in the reciprocal. -/
theorem spin_reciprocal_smoothing {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 / (a * b + (a + b)) ≤ 1 / (a * b) ∧
      1 / (a * b) ≤ 3 / (a * b + (a + b)) := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hp : 0 < a * b := mul_pos hap hbp
  have hq : 0 < a * b + (a + b) := by positivity
  constructor
  · exact one_div_le_one_div_of_le hp (by linarith)
  · rw [div_le_div_iff₀ hp hq]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hbp.le, mul_nonneg (sub_nonneg.mpr hb) hap.le]

/-- The best universal factor is attained at `n=2, s=0`. -/
theorem spin_reciprocal_smoothing_sharp {C : ℝ}
    (h : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 1 / (a * b) ≤ C / (a * b + (a + b))) :
    3 ≤ C := by
  have hh := h 1 1 le_rfl le_rfl
  norm_num at hh
  linarith

/-- The corrected unscaled denominator gives precisely the printed denominator
in the statement of the dimension estimate. -/
theorem spin_scaled_smoothing {n s : ℝ} (hn : 0 < n) :
    1 - (2 * s / n) ^ 2 + 4 / n =
      (4 / n ^ 2) * ((n / 2 - s) * (n / 2 + s) + n) := by
  field_simp
  ring

/-- At maximal spin the corrected square-root factor is exactly one. -/
theorem spin_smoothed_endpoint {n : ℝ} (hn : 0 < n) :
    Real.sqrt (n / ((n / 2) ^ 2 - (n / 2) ^ 2 + n)) = 1 := by
  simp [hn.ne']

/-- The uncorrected square-root factor has no uniform upper bound at maximal
spin, where the binomial coefficient is identically one. -/
theorem printed_spin_endpoint_unbounded (C : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ C < Real.sqrt (n / (((n : ℝ) / 2) ^ 2 - (n / 2) ^ 2 + 2)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 1)
  refine ⟨2 * m ^ 2, ?_, ?_⟩
  · have hm' : (1 : ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
    have hm'' : 1 < m := by exact_mod_cast hm'
    nlinarith
  · simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, sub_self, zero_add,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.sqrt_sq (Nat.cast_nonneg _)]
    exact lt_of_le_of_lt (le_max_left _ _) hm

/-- The multiplicity difference is positive in every admissible sector. -/
theorem spinSectorDimension_pos (k j : ℕ) : 0 < spinSectorDimension k j := by
  have h := spinSectorDimension_mul k j
  have hb : 0 < (2 * k + j).choose k := Nat.choose_pos (by omega)
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, Nat.zero_mul] at h
  have : 0 < (j + 1) ^ 2 * (2 * k + j).choose k := by positivity
  omega

/-- Explicit uniform constants in the last comparison of (D.20). -/
theorem spin_dimension_prefactor_bounds {n s : ℝ} (hn : 2 ≤ n) (hs : 0 ≤ s)
    (hsn : s ≤ n / 2) :
    (1 / 2) * n * (2 * s / n + 1 / n) ^ 2 ≤ (2 * s + 1) ^ 2 / (n / 2 + s + 1) ∧
      (2 * s + 1) ^ 2 / (n / 2 + s + 1) ≤ 2 * n * (2 * s / n + 1 / n) ^ 2 := by
  have hn' : 0 < n := by linarith
  have hd : 0 < n / 2 + s + 1 := by linarith
  have h : n * (2 * s / n + 1 / n) ^ 2 = (2 * s + 1) ^ 2 / n := by
    field_simp
  rw [mul_assoc, mul_assoc, h]
  constructor
  · calc
      _ = (2 * s + 1) ^ 2 / (2 * n) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hd (by linarith)
  · rw [div_le_iff₀ hd]
    calc
      (2 * s + 1) ^ 2 = (2 * s + 1) ^ 2 / n * n := by field_simp
      _ ≤ (2 * s + 1) ^ 2 / n * (2 * (n / 2 + s + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

/-- The factorization of the Gibbs exponential following (D.11). -/
theorem spin_boltzmann_factorization (β : ℝ) {n : ℝ} (hn : 0 < n) (s : ℝ) :
    Real.exp ((β / n) * s * (s + 1)) =
      Real.exp (n * (β / 4) * (2 * s / n) ^ 2) * Real.exp ((β / 2) * (2 * s / n)) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

end

end Papers.arxiv_2607_21798

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/

/-!
# The spin-chain rates in Proposition 3.10

The second index of a transition matrix is its source. The first two cases in the printed
formula instead put the source first. We test that mismatch at two qubits and prove detailed
balance of the transposed off-diagonal formulas with the explicit spin Gibbs weights.
Identification of these rates with the Davies restriction requires the separate twirl calculation.
-/

namespace Papers.arxiv_2607_21798

section

/-- The spin grid, indexed downwards by `k = n/2 − s`. -/
abbrev SpinLevel (n : ℕ+) := Fin ((n : ℕ) / 2 + 1)

/-- Twice the spin at grid position `k`. Its parity agrees with the number of qubits. -/
def twiceSectorSpin (n : ℕ+) (k : SpinLevel n) : ℕ := (n : ℕ) - 2 * (k : ℕ)

/-- The spin label and grid position reconstruct the system size without rounding. -/
theorem twiceSectorSpin_add (n : ℕ+) (k : SpinLevel n) :
    2 * (k : ℕ) + twiceSectorSpin n k = (n : ℕ) := by
  have := k.isLt
  unfold twiceSectorSpin
  omega

/-- Metropolis acceptance for a proposed change in energy. -/
noncomputable def spinAcceptance (β ω : ℝ) := min 1 (Real.exp (-β * ω))

/-- The proposal coefficient for moving one spin upwards, written with `n=2k+j`, `j=2s`. -/
noncomputable def spinUpProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) + 3) / (j + 1) * k / 2

/-- The proposal coefficient for a valid downward step, in the same coordinates. -/
noncomputable def spinDownProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) - 1) / (j + 1) * (k + j + 1) / 2

/-- Unnormalized Gibbs weight of a spin sector for the working Hamiltonian. -/
noncomputable def spinGibbsWeight (n : ℕ+) (β : ℝ) (k : SpinLevel n) : ℝ :=
  spinSectorDimension k (twiceSectorSpin n k) *
    Real.exp (-β * workingEnergy n ((twiceSectorSpin n k : ℝ) / 2))

/-- Transposed off-diagonal rules of Proposition 3.10, with source `u` and destination `v`.
The two tests enforce valid boundary steps on both the integer and half-integer grids. -/
noncomputable def spinJumpRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  let j := twiceSectorSpin n u
  let proposal := if u.val = v.val + 1 then spinUpProposal u j
    else if v.val = u.val + 1 then spinDownProposal u j else 0
  proposal * spinAcceptance β
    (workingEnergy n ((twiceSectorSpin n v : ℝ) / 2) - workingEnergy n ((j : ℝ) / 2))

/-- Recomputed diagonal of the corrected column generator. -/
noncomputable def spinRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  spinJumpRate n β v u - if v = u then ∑ w, spinJumpRate n β w u else 0

/-- At each spin the exit rate is the sum of the rates to its valid neighbors. -/
theorem spinRate_column_sum (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    ∑ v, spinRate n β v u = 0 := by
  simp [spinRate, Finset.sum_sub_distrib]

/-- Spin dimensions intertwine the two neighboring proposal coefficients. -/
theorem spinProposal_balance (k j : ℕ) :
    (spinSectorDimension (k + 1) j : ℝ) * spinUpProposal (k + 1) j =
      (spinSectorDimension k (j + 2) : ℝ) * spinDownProposal k (j + 2) := by
  let n := 2 * (k + 1) + j
  have hn : 2 * k + (j + 2) = n := by dsimp [n]; omega
  have hk : n - k = k + j + 2 := by dsimp [n]; omega
  have h := Nat.choose_succ_right_eq n k
  rw [hk] at h
  have hr : (n.choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * (k + j + 2) := by
    exact_mod_cast h
  rw [spinSectorDimension_eq, spinSectorDimension_eq, hn]
  change _ * (n.choose (k + 1) : ℝ) * _ = _
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hc : (0 : ℝ) < k + j + 2 := by positivity
  calc
    _ = ((j : ℝ) + 1) * (j + 3) / 2 * ((n.choose (k + 1) : ℝ) * (k + 1) / (k + j + 2)) := by
      field_simp
      ring
    _ = _ := by
      rw [hr]
      field_simp
      ring

private theorem boltzmann_acceptance (β a b : ℝ) :
    Real.exp (-β * a) * spinAcceptance β (b - a) =
      Real.exp (-β * b) * spinAcceptance β (a - b) := by
  simp only [spinAcceptance, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  rw [show -β * a + -β * (b - a) = -β * b by ring,
    show -β * b + -β * (a - b) = -β * a by ring, min_comm]

private theorem spinJumpRate_balance_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    spinGibbsWeight n β u * spinJumpRate n β v u =
      spinGibbsWeight n β v * spinJumpRate n β u v := by
  have hv : v.val ≠ u.val + 1 := by omega
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  let a := workingEnergy n ((twiceSectorSpin n u : ℝ) / 2)
  let b := workingEnergy n ((twiceSectorSpin n v : ℝ) / 2)
  simp only [spinGibbsWeight, spinJumpRate, if_pos hu, if_neg hv]
  have hp : (spinSectorDimension u (twiceSectorSpin n u) : ℝ) *
      spinUpProposal u (twiceSectorSpin n u) =
      (spinSectorDimension v (twiceSectorSpin n v) : ℝ) *
        spinDownProposal v (twiceSectorSpin n v) :=
    by rw [hj, hu]; exact spinProposal_balance _ _
  change _ * Real.exp (-β * a) * (_ * spinAcceptance β (b - a)) =
    _ * Real.exp (-β * b) * (_ * spinAcceptance β (a - b))
  simpa only [mul_mul_mul_comm] using congrArg₂ (· * ·) hp (boltzmann_acceptance β a b)

/-- Detailed balance for every pair of spins, including the diagonal and both boundaries. -/
theorem spinRate_detailed_balance (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinGibbsWeight n β u * spinRate n β v u = spinGibbsWeight n β v * spinRate n β u v := by
  by_cases heq : v = u
  · subst v; rfl
  simp only [spinRate, if_neg heq, if_neg (Ne.symm heq), sub_zero]
  by_cases hup : u.val = v.val + 1
  · exact spinJumpRate_balance_up n β v u hup
  by_cases hdown : v.val = u.val + 1
  · exact (spinJumpRate_balance_up n β u v hdown).symm
  simp [spinJumpRate, hup, hdown]

/-- The unnormalized Gibbs vector is stationary for the corrected generator. -/
theorem spinRate_stationary (n : ℕ+) (β : ℝ) (v : SpinLevel n) :
    ∑ u, spinGibbsWeight n β u * spinRate n β v u = 0 := by
  simp_rw [spinRate_detailed_balance n β v]
  rw [← Finset.mul_sum, spinRate_column_sum, mul_zero]

/-- Frequency of an upward move for the working Hamiltonian. The reflected move has its negative. -/
theorem workingEnergy_spin_step (n : ℕ+) (j : ℕ) :
    workingEnergy n (((j : ℝ) + 2) / 2) - workingEnergy n (j / 2) = -(j + 2) / (n : ℕ) := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  rw [workingEnergy_def, workingEnergy_def]
  field_simp
  ring

/-- Explicit off-diagonal rate for an upward transition. -/
theorem spinJumpRate_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hu : u.val = v.val + 1) :
    spinJumpRate n β v u = spinUpProposal u (twiceSectorSpin n u) *
      spinAcceptance β (-((twiceSectorSpin n u : ℝ) + 2) / (n : ℕ)) := by
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  simp only [spinJumpRate, if_pos hu, hj, Nat.cast_add, Nat.cast_ofNat,
    workingEnergy_spin_step]

/-- Explicit off-diagonal rate for a downward transition. -/
theorem spinJumpRate_down (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hv : v.val = u.val + 1) :
    spinJumpRate n β v u = spinDownProposal u (twiceSectorSpin n u) *
      spinAcceptance β ((twiceSectorSpin n u : ℝ) / (n : ℕ)) := by
  have hu : u.val ≠ v.val + 1 := by omega
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
  simp only [spinJumpRate, if_neg hu, if_pos hv, hj, Nat.cast_add, Nat.cast_ofNat]
  congr 2
  linear_combination -(workingEnergy_spin_step n (twiceSectorSpin n v))

/-- Positivity of the mass of every parity-admissible spin. -/
theorem spinGibbsWeight_pos (n : ℕ+) (β : ℝ) (u : SpinLevel n) : 0 < spinGibbsWeight n β u :=
  mul_pos (Nat.cast_pos.mpr (spinSectorDimension_pos _ _)) (Real.exp_pos _)

/-- Normalized Gibbs probability of a spin sector. -/
noncomputable def spinProbability (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  spinGibbsWeight n β u / ∑ w, spinGibbsWeight n β w

/-- The sector probabilities sum to one for all positive qubit counts. -/
theorem spinProbability_sum (n : ℕ+) (β : ℝ) : ∑ u, spinProbability n β u = 1 := by
  have hz : 0 < ∑ u, spinGibbsWeight n β u :=
    Finset.sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) Finset.univ_nonempty
  simp only [spinProbability, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hz.ne']

/-- The normalized Gibbs spin distribution is stationary. -/
theorem spinProbability_stationary (n : ℕ+) (β : ℝ) (v : SpinLevel n) :
    ∑ u, spinProbability n β u * spinRate n β v u = 0 := by
  simp only [spinProbability, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, spinRate_stationary, zero_mul]

/-- Each off-diagonal rate is nonnegative. At the bottom spin there is no downward move. -/
theorem spinJumpRate_nonneg (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : 0 ≤ spinJumpRate n β v u := by
  have hacc (ω : ℝ) : 0 ≤ spinAcceptance β ω := le_min zero_le_one (Real.exp_pos _).le
  apply mul_nonneg _ (hacc _)
  split_ifs with hup hdown
  · unfold spinUpProposal
    positivity
  · have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hj : 1 ≤ twiceSectorSpin n u := by omega
    have hj' : (1 : ℝ) ≤ twiceSectorSpin n u := by exact_mod_cast hj
    unfold spinDownProposal
    have := sub_nonneg.mpr hj'
    positivity
  · exact le_rfl

/-- Every legal downward edge has rate at least `n exp(−β)/12`. Reversibility therefore
permits the conductance argument preceding Corollary D.3 to use the upper spin's mass. -/
theorem spinRate_down_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (v u : SpinLevel n)
    (hv : v.val = u.val + 1) :
    (n : ℕ) * Real.exp (-β) / 12 ≤ spinRate n β v u := by
  have hne : v ≠ u := by intro he; subst v; omega
  rw [spinRate, if_neg hne, sub_zero, spinJumpRate_down n β v u hv]
  let j := twiceSectorSpin n u
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hjNat : 2 ≤ j := by dsimp [j]; omega
  have hj : (2 : ℝ) ≤ j := by exact_mod_cast hjNat
  have hnr : 2 * (u.val : ℝ) + j = (n : ℕ) := by exact_mod_cast h₁
  have hnp : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hq : (j : ℝ) / (n : ℕ) ≤ 1 :=
    (div_le_one hnp).mpr (by linarith [show (0 : ℝ) ≤ u.val by positivity])
  have hacc : Real.exp (-β) ≤ spinAcceptance β (j / (n : ℕ)) := by
    apply le_min (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_le_exp.mpr _)
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hq)]
  have hfrac : (1/3 : ℝ) ≤ ((j : ℝ) - 1) / (j + 1) := by
    rw [le_div_iff₀ (show (0 : ℝ) < j + 1 by positivity)]
    linarith
  have hprop : (n : ℕ) / 12 ≤ spinDownProposal u j := by
    unfold spinDownProposal
    calc
      ((n : ℕ) : ℝ) / 12 ≤ (1 / 3) * (u.val + (j : ℝ) + 1) / 2 := by linarith
      _ ≤ _ := by gcongr
  calc
    _ = (((n : ℕ) : ℝ) / 12) * Real.exp (-β) := by ring
    _ ≤ _ := mul_le_mul hprop hacc (Real.exp_pos _).le
      (le_trans (by positivity : (0 : ℝ) ≤ (n : ℕ) / 12) hprop)

/-- Separating the off-diagonal jumps from their total exit rate recovers the generator. -/
theorem spinRate_eq_jump_sub_exit (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinRate n β v u = spinJumpRate n β v u -
      if v = u then ∑ w, spinJumpRate n β w u else 0 := rfl

/-- The jump rates vanish off the two possible neighbors. -/
theorem spinJumpRate_eq_zero_of_nonadjacent (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (h₁ : u.val ≠ v.val + 1) (h₂ : v.val ≠ u.val + 1) :
    spinJumpRate n β v u = 0 := by simp [spinJumpRate, h₁, h₂]

/-- Each legal jump rate is bounded by the number of spins. -/
theorem spinJumpRate_le_size (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinJumpRate n β v u ≤ (n : ℝ) := by
  let j := twiceSectorSpin n u
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hcount : (2 : ℝ) * u.val + j = n := by exact_mod_cast twiceSectorSpin_add n u
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hk : (0 : ℝ) ≤ u.val := by positivity
  have hacc (ω : ℝ) : spinAcceptance β ω ≤ 1 := min_le_left ..
  by_cases h₁ : u.val = v.val + 1
  · rw [spinJumpRate_up n β v u h₁]
    have hprop : spinUpProposal u j ≤ n := by
      have hq : ((j : ℝ) + 3) / (j + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      unfold spinUpProposal
      linarith only [mul_le_mul_of_nonneg_right hq hk, hcount, hj, hk]
    exact (mul_le_of_le_one_right (by unfold spinUpProposal; positivity) (hacc _)).trans hprop
  by_cases h₂ : v.val = u.val + 1
  · rw [spinJumpRate_down n β v u h₂]
    have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hjp : 1 ≤ j := by dsimp [j]; omega
    have hpos : (0 : ℝ) ≤ j - 1 := sub_nonneg.mpr (by exact_mod_cast hjp)
    have hprop : spinDownProposal u j ≤ n := by
      have hq : ((j : ℝ) - 1) / (j + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      unfold spinDownProposal
      linarith only [mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ u.val + j + 1),
        hcount, hk, hn]
    exact (mul_le_of_le_one_right (by unfold spinDownProposal; positivity) (hacc _)).trans hprop
  rw [spinJumpRate_eq_zero_of_nonadjacent n β v u h₁ h₂]
  positivity

/-- As printed, the off-diagonal formulas put the source in the first index, followed by a
column-sum diagonal. This defines the literal rate table used in the two-qubit test. -/
noncomputable def printedSpinRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  spinJumpRate n β u v - if v = u then ∑ w, spinJumpRate n β u w else 0

/-- With two qubits at β=0 the singlet and triplet Gibbs weights are 1 and 3, respectively.
The printed column convention gives a nonzero singlet component on their normalized weights. -/
theorem printed_rates_two_qubit_counterexample :
    spinGibbsWeight 2 0 1 = 1 ∧ spinGibbsWeight 2 0 0 = 3 ∧
      (∑ u : SpinLevel 2, (spinGibbsWeight 2 0 u / 4) * printedSpinRate 2 0 1 u) = 1 := by
  have hsum (f : SpinLevel 2 → ℝ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
  have hne : (0 : SpinLevel 2) ≠ 1 := by
    intro h
    have hh : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hd0 : (spinSectorDimension 0 2 : ℝ) = 3 := by rw [spinSectorDimension_eq]; norm_num
  have hd1 : (spinSectorDimension 1 0 : ℝ) = 1 := by rw [spinSectorDimension_eq]; norm_num
  simp only [hsum, printedSpinRate, if_neg hne.symm, ↓reduceIte]
  norm_num [spinGibbsWeight, spinJumpRate, twiceSectorSpin, spinUpProposal, spinDownProposal,
    spinAcceptance, hd0, hd1]

end

end Papers.arxiv_2607_21798

end

section

/-! # Assembly from the spin-projector multiplicities

This reduction isolates the outstanding representation-theoretic facts: the
physical projectors on the spin grid sum to the identity, and each has the
binomial multiplicity. Its assumptions are independent of temperature.
-/

namespace DaviesPort
open MFHeisGibbs DaviesMFHeis Matrix Papers.arxiv_2607_21798

/-- The descending spin grid, in the real-spin convention of the mission. -/
noncomputable def gridSpin (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2

theorem gridSpin_eq (n : ℕ+) (u : SpinLevel n) :
    gridSpin n u = (n : ℝ) / 2 - u := by
  have h : 2 * (u : ℝ) + twiceSectorSpin n u = (n : ℝ) := by
    exact_mod_cast twiceSectorSpin_add n u
  unfold gridSpin
  linarith

/-- Reindex a sum over the platform's real spin labels by the paper's
integer-valued grid index. This includes even and odd qubit counts. -/
theorem sum_spins_eq {M : Type*} [AddCommMonoid M] (n : ℕ+) (f : ℝ → M) :
    ∑ s ∈ spins n, f s = ∑ u : SpinLevel n, f (gridSpin n u) := by
  classical
  rw [spins, Finset.sum_image ?_]
  · rw [← Fin.sum_univ_eq_sum_range]
    simp only [gridSpin_eq]
  · intro i _ j _ h
    exact_mod_cast (show (i : ℝ) = j by linarith)


end DaviesPort

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-!
# The free energy in Appendix D

The derivative identities use an open neighborhood of the physical region `[0,1)`.
At the singular endpoint `x=1`, only continuity is used.
-/

namespace Papers.arxiv_2607_21798

section

open Set
open scoped Topology ContDiff

/-- Equation (D.10), using Mathlib's natural-logarithm binary entropy. -/
noncomputable def spinFreeEnergy (β x : ℝ) : ℝ :=
  -β / 4 * x ^ 2 - Real.binEntropy ((1 + x) / 2)

/-- The explicit definition, including both endpoint values of binary entropy. -/
theorem spinFreeEnergy_def (β x : ℝ) :
    spinFreeEnergy β x = -β / 4 * x ^ 2 - Real.binEntropy ((1 + x) / 2) := rfl

/-- The free energy remains continuous at maximal spin. -/
theorem continuous_spinFreeEnergy (β : ℝ) : Continuous (spinFreeEnergy β) := by
  unfold spinFreeEnergy
  fun_prop

private theorem spinFreeEnergy_deriv_log (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (spinFreeEnergy β)
      (-β / 2 * x + (Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  have hplus : 0 < 1 + x := by linarith [hx.1]
  have hminus : 0 < 1 - x := by linarith [hx.2]
  have hp0 : (1 + x) / 2 ≠ 0 := by positivity
  have hp1 : (1 + x) / 2 ≠ 1 := by linarith
  have h := (((hasDerivAt_id x).pow 2).const_mul (-β / 4)).sub
    ((Real.hasDerivAt_binEntropy hp0 hp1).comp x (((hasDerivAt_id x).const_add 1).div_const 2))
  convert h using 1 <;> try rfl
  rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring]
  rw [Real.log_div hplus.ne' (by norm_num), Real.log_div hminus.ne' (by norm_num)]
  simp
  ring

/-- First derivative in Appendix D.3. -/
theorem deriv_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    deriv (spinFreeEnergy β) x = -β / 2 * x + Real.artanh x := by
  rw [(spinFreeEnergy_deriv_log β hx).deriv, Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
    Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  ring

private theorem spinFreeEnergy_deriv2_at (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (deriv (spinFreeEnergy β)) (-β / 2 + 1 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := ((hasDerivAt_id x).const_mul (-β / 2)).add
    (((((hasDerivAt_id x).const_add 1).log hp.ne').sub
      (((hasDerivAt_id x).const_sub 1).log hm.ne')).div_const 2)
  have heq : deriv (spinFreeEnergy β) =ᶠ[𝓝 x] fun y =>
      -β / 2 * y + (Real.log (1 + y) - Real.log (1 - y)) / 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (spinFreeEnergy_deriv_log β hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp
    ring

/-- Second derivative in Appendix D.3. -/
theorem deriv2_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 2 (spinFreeEnergy β) x = -β / 2 + 1 / (1 - x ^ 2) := by
  simpa [iteratedDeriv_succ] using (spinFreeEnergy_deriv2_at β hx).deriv

private theorem spinFreeEnergy_deriv3_at (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (iteratedDeriv 2 (spinFreeEnergy β)) (2 * x / (1 - x ^ 2) ^ 2) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := (((((hasDerivAt_id x).pow 2).const_sub 1).inv hd.ne').const_add (-β / 2))
  have heq : iteratedDeriv 2 (spinFreeEnergy β) =ᶠ[𝓝 x]
      fun y => -β / 2 + (1 - y ^ 2)⁻¹ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using
      by simpa [one_div] using deriv2_spinFreeEnergy β hy
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp

/-- Third derivative in Appendix D.3. -/
theorem deriv3_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 3 (spinFreeEnergy β) x = 2 * x / (1 - x ^ 2) ^ 2 := by
  simpa only [iteratedDeriv_succ] using (spinFreeEnergy_deriv3_at β hx).deriv

/-- Fourth derivative in Appendix D.3. -/
theorem deriv4_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 4 (spinFreeEnergy β) x = 2 * (3 * x ^ 2 + 1) / (1 - x ^ 2) ^ 3 := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := ((hasDerivAt_id x).const_mul 2).div
    ((((hasDerivAt_id x).pow 2).const_sub 1).pow 2) (pow_ne_zero _ hd.ne')
  have heq : iteratedDeriv 3 (spinFreeEnergy β) =ᶠ[𝓝 x] fun y => 2 * y / (1 - y ^ 2) ^ 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using deriv3_spinFreeEnergy β hy
  rw [show 4 = 3 + 1 by rfl, iteratedDeriv_succ, heq.deriv_eq]
  convert h.deriv using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp
    ring

/-- At the critical inverse temperature the first nonzero derivative at zero has order four. -/
theorem critical_spinFreeEnergy_derivatives :
    deriv (spinFreeEnergy 2) 0 = 0 ∧ iteratedDeriv 2 (spinFreeEnergy 2) 0 = 0 ∧
    iteratedDeriv 3 (spinFreeEnergy 2) 0 = 0 ∧ iteratedDeriv 4 (spinFreeEnergy 2) 0 = 2 := by
  have hx : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  rw [deriv_spinFreeEnergy 2 hx, deriv2_spinFreeEnergy 2 hx, deriv3_spinFreeEnergy 2 hx,
    deriv4_spinFreeEnergy 2 hx]
  norm_num

/-- The curvature is strictly increasing on the closed-left physical interval. -/
theorem strictMonoOn_curvature_spinFreeEnergy (β : ℝ) :
    StrictMonoOn (iteratedDeriv 2 (spinFreeEnergy β)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ioo (-1) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
  rw [deriv2_spinFreeEnergy β hx', deriv2_spinFreeEnergy β hy']
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt
  · nlinarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (sub_pos.mpr hy.2)]
  · nlinarith [sq_lt_sq' (by linarith [hx.1]) hxy]

/-- At and above the critical temperature the free energy has a unique minimum at zero. -/
theorem strictMonoOn_spinFreeEnergy_of_le_two {β : ℝ} (hβ : β ≤ 2) :
    StrictMonoOn (spinFreeEnergy β) (Icc 0 1) := by
  have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hz' : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hzero : 0 ≤ iteratedDeriv 2 (spinFreeEnergy β) 0 := by
    rw [deriv2_spinFreeEnergy β hz]
    simp
    linarith
  have hinc : StrictMonoOn (deriv (spinFreeEnergy β)) (Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · intro x hx
      exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hstrict := strictMonoOn_curvature_spinFreeEnergy β hz' ⟨hx.1.le, hx.2⟩ hx.1
      simpa [iteratedDeriv_succ] using hzero.trans_lt hstrict
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hlt := hinc hz' ⟨hx.1.le, hx.2⟩ hx.1
  simpa [deriv_spinFreeEnergy β hz] using hlt

/-- The fourth derivative in Lemma D.7(ii) is strictly increasing as well. -/
theorem strictMonoOn_fourth_spinFreeEnergy (β : ℝ) :
    StrictMonoOn (iteratedDeriv 4 (spinFreeEnergy β)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hxs : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [hx.1]) hxy
  have hyr : 0 < 1 - y ^ 2 := by
    nlinarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (sub_pos.mpr hy.2)]
  have hxr : 0 < 1 - x ^ 2 := by linarith
  rw [deriv4_spinFreeEnergy β ⟨by linarith [hx.1], hx.2⟩,
    deriv4_spinFreeEnergy β ⟨by linarith [hy.1], hy.2⟩]
  calc
    _ < 2 * (3 * y ^ 2 + 1) / (1 - x ^ 2) ^ 3 := by
      apply div_lt_div_of_pos_right _ (by positivity)
      linarith
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr

/-- At `β < 2`, every radius satisfies the displayed curvature condition defining
the maximum in D.2.1. Therefore there is no greatest admissible radius. -/
theorem no_greatest_high_temperature_radius {β : ℝ} (hβ : β < 2) :
    ¬ ∃ c : ℝ, IsGreatest
      {r | 0 ≤ r ∧ ∀ y ∈ Icc (-r) r ∩ Ico 0 1, iteratedDeriv 2 (spinFreeEnergy β) 0 / 2 ≤
        iteratedDeriv 2 (spinFreeEnergy β) y} c := by
  have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hz' : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hc : 0 < iteratedDeriv 2 (spinFreeEnergy β) 0 := by
    rw [deriv2_spinFreeEnergy β hz]
    simp
    linarith
  rintro ⟨c, hc'⟩
  have hbound : c + 1 ≤ c := hc'.2 ⟨by linarith [hc'.1.1], fun y hy => by
    have hle := (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn hz' hy.2 hy.2.1
    linarith⟩
  linarith

/-- Infinite differentiability on the interior, as in Lemma D.7(i). -/
theorem contDiffOn_spinFreeEnergy (β : ℝ) :
    ContDiffOn ℝ ∞ (spinFreeEnergy β) (Ioo (-1) 1) := by
  intro x hx
  have ha : (1 + x) / 2 ≠ 0 := by linarith [hx.1]
  have hb : 1 - (1 + x) / 2 ≠ 0 := by linarith [hx.2]
  apply ContDiffAt.contDiffWithinAt
  unfold spinFreeEnergy
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  fun_prop (disch := assumption)

private theorem spinFreeEnergy_deriv_continuousOn (β : ℝ) :
    ContinuousOn (deriv (spinFreeEnergy β)) (Ico 0 1) := by
  intro y hy
  exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt

/-- The trial point in the proof of Lemma D.7(iv) has positive slope. The logarithmic term
in its exact value involves `2 - exp(-β)`. -/
theorem spinFreeEnergy_slope_trial {β : ℝ} (hβ : 0 < β) :
    0 < deriv (spinFreeEnergy β) (1 - Real.exp (-β)) := by
  have h : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < Real.exp (-β) := Real.exp_pos _
  have hx : 1 - Real.exp (-β) ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  rw [(spinFreeEnergy_deriv_log β hx).deriv]
  rw [show 1 - (1 - Real.exp (-β)) = Real.exp (-β) by ring, Real.log_exp]
  have hl : 0 < Real.log (1 + (1 - Real.exp (-β))) := Real.log_pos (by linarith)
  nlinarith [mul_pos hβ hp]

/-- The low-temperature conclusions of Lemma D.7. The minimizer is interior, unique,
lies below the exponential bound, and has strictly positive curvature. -/
private theorem spinFreeEnergy_low_temperature_data {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)),
      (deriv (spinFreeEnergy β) m = 0 ∧ 0 < iteratedDeriv 2 (spinFreeEnergy β) m ∧
        ∀ x ∈ Icc 0 1, x ≠ m → spinFreeEnergy β m < spinFreeEnergy β x) ∧
        (∃ a ∈ Ioo (0 : ℝ) 1, deriv (spinFreeEnergy β) a < 0 ∧
          0 < iteratedDeriv 2 (spinFreeEnergy β) a) ∧ Real.sqrt (1 - 2 / β) < m ∧
          ∀ x ∈ Ioo 0 m, deriv (spinFreeEnergy β) x < 0 := by
  let t := Real.sqrt (1 - 2 / β)
  let r := 1 - Real.exp (-β)
  let f := spinFreeEnergy β
  have hβp : 0 < β := by linarith
  have ha : 0 < 1 - 2 / β := sub_pos.mpr ((div_lt_one hβp).mpr hβ)
  have ht0 : 0 < t := Real.sqrt_pos.mpr ha
  have htsq : t ^ 2 = 1 - 2 / β := Real.sq_sqrt ha.le
  have ht1 : t < 1 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hβp]
  have hr0 : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hr1 : r < 1 := sub_lt_self _ (Real.exp_pos _)
  have ht : t ∈ Ico 0 1 := ⟨ht0.le, ht1⟩
  have hcurv : iteratedDeriv 2 f t = 0 := by
    rw [deriv2_spinFreeEnergy β ⟨by linarith, ht1⟩, htsq]
    field_simp
    ring
  have hD0 : deriv f 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  have hc := spinFreeEnergy_deriv_continuousOn β
  have hd_eq {x : ℝ} : deriv (deriv f) x = iteratedDeriv 2 f x := by
    simp [iteratedDeriv_succ]
  have hleft : StrictAntiOn (deriv f) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono fun x hx => ⟨hx.1, hx.2.trans_lt ht1⟩)
    intro x hx
    rw [interior_Icc] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ⟨hx.1.le, hx.2.trans ht1⟩ ht hx.2
  have hright : StrictMonoOn (deriv f) (Ico t 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2⟩)
    intro x hx
    rw [interior_Ico] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ht0.le.trans hx.1.le, hx.2⟩ hx.1
  have hDt : deriv f t < 0 := (hleft ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0).trans_eq hD0
  have hDr : 0 < deriv f r := spinFreeEnergy_slope_trial hβp
  have htr : t < r := by
    by_contra! hrt
    have := hleft ⟨le_rfl, ht0.le⟩ ⟨hr0.le, hrt⟩ hr0
    linarith
  have hct : ContinuousOn (deriv f) (Icc t r) :=
    hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2.trans_lt hr1⟩
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc htr.le hct ⟨hDt.le, hDr.le⟩
  have htm : t < m := lt_of_le_of_ne hm.1 (fun h => by rw [← h] at hm0; linarith)
  have hmr : m < r := lt_of_le_of_ne hm.2 (fun h => by rw [h] at hm0; linarith)
  have hm1 := hmr.trans hr1
  have hmp := ht0.trans htm
  have hneg : StrictAntiOn f (Icc 0 m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
  have hpos : StrictMonoOn f (Icc m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hm0.symm.trans_lt (hright ⟨htm.le, hm1⟩ ⟨(htm.trans hx.1).le, hx.2⟩ hx.1)
  refine ⟨m, ⟨hmp, hmr⟩, ⟨hm0, ?_, ?_⟩, ?_, htm, ?_⟩
  · rw [← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨hmp.le, hm1⟩ htm
  · intro x hx hxm
    rcases lt_or_gt_of_ne hxm with hlt | hgt
    · exact hneg ⟨hx.1, hlt.le⟩ ⟨hmp.le, le_rfl⟩ hlt
    · exact hpos ⟨le_rfl, hm1.le⟩ ⟨hgt.le, hx.2⟩ hgt
  · obtain ⟨a, hta, ham⟩ := exists_between htm
    have ha0 := ht0.trans hta
    have ha1 := ham.trans hm1
    refine ⟨a, ⟨ha0, ha1⟩, ?_, ?_⟩
    · exact (hright ⟨hta.le, ha1⟩ ⟨htm.le, hm1⟩ ham).trans_eq hm0
    · rw [← hcurv]
      exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ha0.le, ha1⟩ hta
  · intro x hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0

/-- The low-temperature conclusions of Lemma D.7. The minimizer is interior, unique,
lies below the exponential bound, and has strictly positive curvature. -/
theorem spinFreeEnergy_low_temperature {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)),
      deriv (spinFreeEnergy β) m = 0 ∧ 0 < iteratedDeriv 2 (spinFreeEnergy β) m ∧
        ∀ x ∈ Icc 0 1, x ≠ m → spinFreeEnergy β m < spinFreeEnergy β x := by
  obtain ⟨m, hm, hd, _⟩ := spinFreeEnergy_low_temperature_data hβ
  exact ⟨m, hm, hd⟩

private theorem spinFreeEnergy_slope_on_left {β a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : deriv (spinFreeEnergy β) a < 0) :
    ∃ d > 0, ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  have hcon : ConvexOn ℝ (Ico 0 1) (deriv (spinFreeEnergy β)) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _) (spinFreeEnergy_deriv_continuousOn β)
    · intro y hy
      rw [interior_Ico] at hy
      exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ico]
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn.mono Ioo_subset_Ico_self
  have hzero : deriv (spinFreeEnergy β) 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  refine ⟨-deriv (spinFreeEnergy β) a / a, div_pos (neg_pos.mpr hs) ha.1, ?_⟩
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [hzero]
  have hh := hcon.secant_mono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1, hy.2.trans_lt ha.2⟩
    ⟨ha.1.le, ha.2⟩ hy0.ne' ha.1.ne' hy.2
  rw [hzero, sub_zero, sub_zero, sub_zero, sub_zero, div_le_iff₀ hy0] at hh
  simpa [neg_div] using hh

/-- Below the critical temperature there is a point of positive curvature while the
free-energy slope is still negative. On the interval up to this point its magnitude is
bounded below by a positive multiple of the scaled spin. -/
theorem exists_spinFreeEnergy_drift_cut {β : ℝ} (hβ : 2 < β) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ d > 0, 0 < iteratedDeriv 2 (spinFreeEnergy β) a ∧
      ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  obtain ⟨_, _, _, ⟨a, ha, hs, hc⟩, _⟩ := spinFreeEnergy_low_temperature_data hβ
  obtain ⟨d, hd, h⟩ := spinFreeEnergy_slope_on_left ha hs
  exact ⟨a, ha, d, hd, hc, h⟩

/-- For every left cutoff strictly below the low-temperature minimizer the slope has a
negative linear upper bound on the entire preceding interval. The inflection point lies
strictly before the minimizer, so it can itself be used as such a cutoff. -/
theorem exists_low_temperature_left_cutoffs {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)), IsMinOn (spinFreeEnergy β) (Icc 0 1) m ∧
      Real.sqrt (1 - 2 / β) < m ∧ ∀ a ∈ Ioo 0 m, ∃ d > 0,
        ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  obtain ⟨m, hm, ⟨_, _, hmin⟩, _, ht, hneg⟩ := spinFreeEnergy_low_temperature_data hβ
  refine ⟨m, hm, isMinOn_iff.mpr (fun x hx ↦ ?_), ht, fun a ha ↦ ?_⟩
  · rcases eq_or_ne x m with rfl | h
    · exact le_rfl
    · exact (hmin x hx h).le
  · exact spinFreeEnergy_slope_on_left ⟨ha.1, (ha.2.trans hm.2).trans
      (sub_lt_self _ (Real.exp_pos _))⟩ (hneg a ha)

/-- Lemma D.7(iii–iv). For every physical temperature there is a unique minimizer on
the full closed interval, and it satisfies the stated exponential upper bound. -/
theorem spinFreeEnergy_unique_minimum {β : ℝ} (hβ : 0 ≤ β) :
    ∃ m ∈ Icc 0 (1 - Real.exp (-β)),
      IsMinOn (spinFreeEnergy β) (Icc 0 1) m ∧
        ∀ y ∈ Icc 0 1, IsMinOn (spinFreeEnergy β) (Icc 0 1) y → y = m := by
  by_cases hb : β ≤ 2
  · have h := strictMonoOn_spinFreeEnergy_of_le_two hb
    have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨0, ⟨le_rfl, sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))⟩, ?_, ?_⟩
    · exact isMinOn_iff.mpr fun x hx => h.monotoneOn hz hx hx.1
    · intro y hy hmin
      by_contra hy0
      exact (h hz hy (lt_of_le_of_ne hy.1 (Ne.symm hy0))).not_ge (isMinOn_iff.mp hmin 0 hz)
  · obtain ⟨m, hm, _, _, hmin⟩ := spinFreeEnergy_low_temperature (lt_of_not_ge hb)
    have hm' : m ∈ Icc 0 1 :=
      ⟨hm.1.le, hm.2.le.trans (sub_le_self _ (Real.exp_pos _).le)⟩
    refine ⟨m, ⟨hm.1.le, hm.2.le⟩, ?_, ?_⟩
    · apply isMinOn_iff.mpr
      intro x hx
      rcases eq_or_ne x m with rfl | hxm
      · exact le_rfl
      · exact (hmin x hx hxm).le
    · intro y hy hmin'
      by_contra hym
      exact (hmin y hy hym).not_ge (isMinOn_iff.mp hmin' m hm')

/-- The physical free energy has no ordinary finite derivative at the right endpoint.
In particular a uniform positive derivative estimate must use `x < 1`. -/
theorem spinFreeEnergy_not_differentiableAt_one (β : ℝ) :
    ¬ DifferentiableAt ℝ (spinFreeEnergy β) 1 := by
  intro h
  have hq : DifferentiableAt ℝ (fun x : ℝ => -β / 4 * x ^ 2) 1 := by fun_prop
  have hEnt : DifferentiableAt ℝ (fun x : ℝ => Real.binEntropy ((1 + x) / 2)) 1 := by
    convert hq.sub h using 1 <;> try rfl
    ext x
    rw [Pi.sub_apply, spinFreeEnergy_def]
    ring
  have hlin : DifferentiableAt ℝ (fun y : ℝ => 2 * y - 1) 1 := by fun_prop
  have hcomp : DifferentiableAt ℝ ((fun x : ℝ => Real.binEntropy ((1 + x) / 2)) ∘
      (fun y : ℝ => 2 * y - 1)) 1 := by
    apply DifferentiableAt.comp 1 _ hlin
    norm_num
    exact hEnt
  have hid : (fun x : ℝ => Real.binEntropy ((1 + x) / 2)) ∘ (fun y => 2 * y - 1) =
      Real.binEntropy := by
    ext y
    change Real.binEntropy _ = _
    congr 1
    ring
  rw [hid] at hcomp
  exact (Real.differentiableAt_binEntropy_iff_ne_zero_one.mp hcomp).2 rfl

private theorem spinFreeEnergy_min_derivatives {β m : ℝ} (hm : m ∈ Icc 0 1)
    (hmin : IsMinOn (spinFreeEnergy β) (Icc 0 1) m) :
    deriv (spinFreeEnergy β) m = 0 ∧ 0 ≤ iteratedDeriv 2 (spinFreeEnergy β) m := by
  by_cases hβ : β ≤ 2
  · have hmono := strictMonoOn_spinFreeEnergy_of_le_two hβ
    have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hzero : m = 0 := by
      by_contra hm0
      exact (hmono hz hm (lt_of_le_of_ne hm.1 (Ne.symm hm0))).not_ge (isMinOn_iff.mp hmin 0 hz)
    subst m
    have hx : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
    rw [deriv_spinFreeEnergy β hx, deriv2_spinFreeEnergy β hx]
    simp
    linarith
  · obtain ⟨z, hz, hz₁, hz₂, hzmin⟩ := spinFreeEnergy_low_temperature (lt_of_not_ge hβ)
    have hz' : z ∈ Icc 0 1 := ⟨hz.1.le, hz.2.le.trans (sub_le_self _ (Real.exp_pos _).le)⟩
    have heq : m = z := by
      by_contra hmz
      exact (hzmin m hm hmz).not_ge (isMinOn_iff.mp hmin z hz')
    exact heq.symm ▸ ⟨hz₁, hz₂.le⟩

/-- Lemma D.8 on its differentiability domain. The uniform lower bound is achieved
at the left endpoint of the half-open interval. -/
theorem spinFreeEnergy_right_slope_lower {β m c : ℝ} (hm : m ∈ Icc 0 1)
    (hmin : IsMinOn (spinFreeEnergy β) (Icc 0 1) m) (hc : 0 < c) (hmc : m + c < 1) :
    0 < deriv (spinFreeEnergy β) (m + c) ∧ ∀ x ∈ Ico (m + c) 1,
      deriv (spinFreeEnergy β) (m + c) ≤ deriv (spinFreeEnergy β) x := by
  obtain ⟨hz, hcurv⟩ := spinFreeEnergy_min_derivatives hm hmin
  have hm1 : m < 1 := by linarith
  have hinc : StrictMonoOn (deriv (spinFreeEnergy β)) (Ico m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      ((spinFreeEnergy_deriv_continuousOn β).mono fun x hx => ⟨hm.1.trans hx.1, hx.2⟩)
    intro x hx
    rw [interior_Ico] at hx
    have hlt := strictMonoOn_curvature_spinFreeEnergy β ⟨hm.1, hm1⟩
      ⟨hm.1.trans hx.1.le, hx.2⟩ hx.1
    simpa [iteratedDeriv_succ] using hcurv.trans_lt hlt
  have hlt : m < m + c := by linarith
  exact ⟨hz.symm.trans_lt (hinc ⟨le_rfl, hm1⟩ ⟨hlt.le, hmc⟩ hlt), fun x hx =>
    hinc.monotoneOn ⟨hlt.le, hmc⟩ ⟨hlt.le.trans hx.1, hx.2⟩ hx.1⟩

/-- Replacing the derivative domain in Lemma D.8 by the full closed interval includes
the point where the free energy is not differentiable. -/
theorem spinFreeEnergy_right_slope_closed_failure {β a : ℝ} (ha : a ≤ 1) :
    ¬ ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Icc a 1, d ≤ deriv (spinFreeEnergy β) x := by
  rintro ⟨d, hd, h⟩
  have he := h 1 ⟨ha, le_rfl⟩
  rw [deriv_zero_of_not_differentiableAt (spinFreeEnergy_not_differentiableAt_one β)] at he
  exact hd.not_ge he

/-- Lemma D.10 with an explicit sufficient size threshold. The upper endpoint of the
interval is precisely the zero of the second derivative. -/
theorem spinFreeEnergy_left_slope_lower {β : ℝ} (hβ : 2 < β) {n : ℕ}
    (hn : 2 ≤ n) (hsize : β + 2 ≤ (β - 2) * n) {x : ℝ}
    (hx : x ∈ Icc (1 / Real.sqrt n) (Real.sqrt (1 - 2 / β))) :
    |iteratedDeriv 2 (spinFreeEnergy β) 0| / 2 * (1 / Real.sqrt n) ≤
      |deriv (spinFreeEnergy β) x| := by
  let h := 1 / Real.sqrt n
  let t := Real.sqrt (1 - 2 / β)
  let f := spinFreeEnergy β
  change x ∈ Icc h t at hx
  have hβp : 0 < β := by linarith
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < h := by dsimp [h]; positivity
  have hh : h ^ 2 = 1 / (n : ℝ) := by
    dsimp [h]
    rw [div_pow, Real.sq_sqrt hnp.le, one_pow]
  have ht' : 0 < 1 - 2 / β := sub_pos.mpr ((div_lt_one hβp).mpr hβ)
  have htsq : t ^ 2 = 1 - 2 / β := Real.sq_sqrt ht'.le
  have ht1 : t < 1 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hβp]
  have ht0 := hp.le.trans (hx.1.trans hx.2)
  have hh1 := (hx.1.trans hx.2).trans_lt ht1
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hcurv : iteratedDeriv 2 f t = 0 := by
    rw [deriv2_spinFreeEnergy β ⟨by linarith, ht1⟩, htsq]
    field_simp
    ring
  have hD0 : deriv f 0 = 0 := by simp [f, deriv_spinFreeEnergy β hzero]
  have hD20 : iteratedDeriv 2 f 0 = 1 - β / 2 := by
    rw [deriv2_spinFreeEnergy β hzero]
    simp
    ring
  have hc := spinFreeEnergy_deriv_continuousOn β
  have hanti : StrictAntiOn (deriv f) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono fun y hy => ⟨hy.1, hy.2.trans_lt ht1⟩)
    intro y hy
    rw [interior_Icc] at hy
    have := strictMonoOn_curvature_spinFreeEnergy β ⟨hy.1.le, hy.2.trans ht1⟩ ⟨ht0, ht1⟩ hy.2
    simpa [iteratedDeriv_succ] using this.trans_eq hcurv
  have hdh : iteratedDeriv 2 f h ≤ (1 - β / 2) / 2 := by
    have hpos : 0 < 1 - 1 / (n : ℝ) := by
      apply sub_pos.mpr ((div_lt_one hnp).mpr _)
      linarith
    rw [deriv2_spinFreeEnergy β ⟨by linarith, hh1⟩, hh]
    have hz : 1 / (1 - 1 / (n : ℝ)) ≤ (β + 2) / 4 := by
      rw [div_le_iff₀ hpos]
      field_simp
      linarith only [hsize]
    linarith only [hz]
  obtain ⟨c, hcm, hc'⟩ := exists_deriv_eq_slope (deriv f) hp
    (hc.mono fun y hy => ⟨hy.1, hy.2.trans_lt hh1⟩)
    (fun y hy => (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1],
      hy.2.trans hh1⟩).differentiableAt.differentiableWithinAt)
  rw [hD0, sub_zero, sub_zero] at hc'
  have hle := (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn
    (show c ∈ Ico 0 1 from ⟨hcm.1.le, hcm.2.trans hh1⟩) ⟨hp.le, hh1⟩ hcm.2.le
  have hc'' : iteratedDeriv 2 f c = deriv f h / h := by simpa [iteratedDeriv_succ] using hc'
  rw [hc''] at hle
  have hle' := (div_le_iff₀ hp).mp (hle.trans hdh)
  have hx' := hanti.antitoneOn ⟨hp.le, hx.1.trans hx.2⟩ ⟨hp.le.trans hx.1, hx.2⟩ hx.1
  change |iteratedDeriv 2 f 0| / 2 * h ≤ |deriv f x|
  rw [hD20, abs_of_neg (by linarith)]
  exact (show -(1 - β / 2) / 2 * h ≤ -(deriv f x) by linarith).trans (neg_le_abs _)

/-- The size condition in the explicit form of Lemma D.10 holds eventually for every
fixed low-temperature parameter. -/
theorem eventually_spinFreeEnergy_left_slope_lower {β : ℝ} (hβ : 2 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ Icc (1 / Real.sqrt n) (Real.sqrt (1 - 2 / β)),
      |iteratedDeriv 2 (spinFreeEnergy β) 0| / 2 * (1 / Real.sqrt n) ≤
        |deriv (spinFreeEnergy β) x| := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((β + 2) / (β - 2))
  apply Filter.eventually_atTop.mpr
  refine ⟨max 2 N, fun n hn x hx => spinFreeEnergy_left_slope_lower hβ ?_ ?_ hx⟩
  · exact (le_max_left _ _).trans hn
  · have hnn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have h := (div_le_iff₀ (sub_pos.mpr hβ)).mp (hN.trans hnn)
    linarith only [h]


private theorem critical_quartic_comparison {a ε q : ℝ} (ha : a ≤ 1)
    (hc : ∀ y ∈ Ioo 0 a, 0 ≤ ε * (iteratedDeriv 2 (spinFreeEnergy 2) y - q * y ^ 2)) :
    MonotoneOn (fun y => ε * (spinFreeEnergy 2 y - q * y ^ 4 / 12)) (Icc 0 a) := by
  let g := fun y => ε * (deriv (spinFreeEnergy 2) y - q * y ^ 3 / 3)
  have hmono : MonotoneOn g (Ico 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · have hf := (spinFreeEnergy_deriv_continuousOn 2).mono fun y (hy : y ∈ Ico 0 a) =>
        ⟨hy.1, hy.2.trans_le ha⟩
      exact (continuousOn_const.mul (hf.sub (by fun_prop)))
    · intro y hy
      rw [interior_Ico] at hy
      have hh := (spinFreeEnergy_deriv2_at 2 ⟨by linarith [hy.1], hy.2.trans_le ha⟩)
      exact ((hh.sub ((((hasDerivAt_id y).pow 3).const_mul q).div_const 3)).const_mul ε)
        |>.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have hz : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2.trans_le ha⟩
      have hd := (((spinFreeEnergy_deriv2_at 2 hz).sub
        ((((hasDerivAt_id y).pow 3).const_mul q).div_const 3)).const_mul ε).deriv
      change 0 ≤ deriv (fun z => ε * (deriv (spinFreeEnergy 2) z - q * z ^ 3 / 3)) y
      change 0 ≤ deriv (fun z => ε * (deriv (spinFreeEnergy 2) -
        fun x => q * (id ^ 3) x / 3) z) y
      rw [hd]
      have hh := hc y hy
      rw [deriv2_spinFreeEnergy 2 hz] at hh
      simp only [id_eq, Nat.cast_ofNat, mul_one, Nat.reduceSub]
      convert hh using 1 <;> first | rfl | ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact continuousOn_const.mul ((continuous_spinFreeEnergy 2).continuousOn.sub (by fun_prop))
  · intro y hy
    rw [interior_Icc] at hy
    have hh := spinFreeEnergy_deriv_log 2 ⟨by linarith [hy.1], hy.2.trans_le ha⟩
    exact ((hh.sub ((((hasDerivAt_id y).pow 4).const_mul q).div_const 12)).const_mul ε)
      |>.differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hz : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2.trans_le ha⟩
    have hd := (((spinFreeEnergy_deriv_log 2 hz).sub
      ((((hasDerivAt_id y).pow 4).const_mul q).div_const 12)).const_mul ε).deriv
    have hh := hmono ⟨le_rfl, hy.1.trans hy.2⟩ ⟨hy.1.le, hy.2⟩ hy.1.le
    have h0 := (critical_spinFreeEnergy_derivatives).1
    dsimp only [g] at hh
    rw [h0, (spinFreeEnergy_deriv_log 2 hz).deriv] at hh
    change 0 ≤ deriv (fun z => ε * (spinFreeEnergy 2 - fun x => q * (id ^ 4) x / 12) z) y
    rw [hd]
    simp at hh ⊢
    linarith only [hh]

/-- The fourth-order comparison from the critical Laplace region holds up to the
singular endpoint. Its coefficient follows from the exact critical curvature. -/
theorem critical_spinFreeEnergy_quartic_lower {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1) :
    (y - x) ^ 4 / 12 ≤ spinFreeEnergy 2 y - spinFreeEnergy 2 x := by
  have h := critical_quartic_comparison (a := 1) (ε := 1) (q := 1) le_rfl (by
    intro z hz
    rw [deriv2_spinFreeEnergy 2 ⟨by linarith [hz.1], hz.2⟩]
    have hp : 0 < 1 - z ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < 1 + z by linarith [hz.1])]
    have hh : 1 + z ^ 2 ≤ 1 / (1 - z ^ 2) := by
      rw [le_div_iff₀ hp]
      nlinarith [sq_nonneg (z ^ 2)]
    linarith) ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  simp only [one_mul] at h
  have hxy' : (y - x) ^ 4 + x ^ 4 ≤ y ^ 4 := by
    have hle := pow_add_pow_le hx (sub_nonneg.mpr hxy) (by decide : 4 ≠ 0)
    convert hle using 1 <;> first | rfl | ring
  linarith

/-- Upper half of the local quartic comparison on a compact critical region. -/
theorem critical_spinFreeEnergy_quartic_upper {a x : ℝ} (ha : a < 1)
    (hx : x ∈ Icc 0 a) :
    spinFreeEnergy 2 x - spinFreeEnergy 2 0 ≤ x ^ 4 / (12 * (1 - a ^ 2)) := by
  have ha0 := hx.1.trans hx.2
  have hp : 0 < 1 - a ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < 1 + a by linarith)]
  have h := critical_quartic_comparison (a := a) (ε := -1) (q := 1 / (1 - a ^ 2)) ha.le (by
    intro z hz
    rw [deriv2_spinFreeEnergy 2 ⟨by linarith [hz.1], hz.2.trans ha⟩]
    have hza : 1 - a ^ 2 ≤ 1 - z ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.2.le) (add_nonneg ha0 hz.1.le)]
    have hpz := hp.trans_le hza
    have heq : -2 / 2 + 1 / (1 - z ^ 2) = z ^ 2 / (1 - z ^ 2) := by
      field_simp
      ring
    rw [heq]
    have hh := div_le_div_of_nonneg_left (sq_nonneg z) hp hza
    linarith only [show z ^ 2 / (1 - z ^ 2) ≤ 1 / (1 - a ^ 2) * z ^ 2 by
      convert hh using 1 <;> first | rfl | ring]) ⟨le_rfl, ha0⟩ hx hx.1
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero,
    zero_div, sub_zero, neg_one_mul, neg_le_neg_iff, one_div] at h
  have hl : x ^ 4 / (12 * (1 - a ^ 2)) = (1 - a ^ 2)⁻¹ * x ^ 4 / 12 := by
    rw [div_mul_eq_div_div, div_eq_inv_mul]
    ring
  rw [hl]
  linarith

end

end Papers.arxiv_2607_21798

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-! # Adjacent Gibbs mass ratios and their change over the spin grid -/

namespace Papers.arxiv_2607_21798

section

open Set

/-- Logarithm of the adjacent mass ratio, interpolated in the doubled upper spin. -/
noncomputable def spinLogRatio (n β t : ℝ) : ℝ :=
  β * t / n + Real.log (n + 2 - t) - Real.log (n + 2 + t) +
    2 * (Real.log (t + 1) - Real.log (t - 1))

/-- Exact derivative of the interpolated log ratio on the physical edges. -/
theorem hasDerivAt_spinLogRatio {n β t : ℝ} (hn : 0 < n) (ht : 1 < t) (htn : t ≤ n) :
    HasDerivAt (spinLogRatio n β)
      (β / n - 2 * (n + 2) / ((n + 2) ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1)) t := by
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have htp : 0 < t + 1 := by linarith
  have htm : 0 < t - 1 := by linarith
  have h := (((((hasDerivAt_id t).const_mul β).div_const n).add
    (((hasDerivAt_id t).const_sub (n + 2)).log hm.ne')).sub
    (((hasDerivAt_id t).const_add (n + 2)).log hp.ne')).add
    (((((hasDerivAt_id t).add_const 1).log htp.ne').sub
      (((hasDerivAt_id t).sub_const 1).log htm.ne')).const_mul 2)
  change HasDerivAt _ _ _ at h
  convert h using 1 <;> first | rfl | skip
  · simp only [id_eq, mul_one]
    rw [show (n + 2) ^ 2 - t ^ 2 = (n + 2 - t) * (n + 2 + t) by ring,
      show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
    field_simp
    ring

/-- Uniform curvature of the log ratio, including the critical scale. The positive
finite-size correction from replacing `n` by `n+2` is retained explicitly in the proof. -/
theorem deriv_spinLogRatio_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t ≤ n) :
    deriv (spinLogRatio n β) t ≤ (β - 2) / n - 1 / (n * Real.sqrt n) := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < t := by linarith
  let a := n + 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hta : t < a := by dsimp [a]; linarith
  have hden : 0 < a ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hta) (add_pos ha ht0)]
  have hdent : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have h₁ : 2 / a + 2 * t ^ 2 / a ^ 3 ≤ 2 * a / (a ^ 2 - t ^ 2) := by
    rw [le_div_iff₀ hden]
    field_simp
    nlinarith [sq_nonneg (t ^ 2)]
  have h₂ : 4 / t ^ 2 ≤ 4 / (t ^ 2 - 1) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  have ha' : a ^ 3 ≤ 8 * n ^ 3 := by
    have hle : a ≤ 2 * n := by dsimp [a]; linarith
    calc
      _ ≤ (2 * n) ^ 3 := pow_le_pow_left₀ ha.le hle 3
      _ = _ := by ring
  have h₃ : t ^ 2 / (4 * n ^ 3) ≤ 2 * t ^ 2 / a ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg t)]
  let u := Real.sqrt n
  have hu : 0 < u := Real.sqrt_pos.mpr hn0
  have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
  have hu4 : 4 ≤ u := by nlinarith
  have h₄ : 2 / (n * u) ≤ t ^ 2 / (4 * n ^ 3) + 4 / t ^ 2 := by
    rw [← hsq]
    field_simp
    nlinarith only [sq_nonneg (t ^ 2 - 4 * u ^ 3)]
  have h₅ : 2 / n - 1 / (n * u) ≤ 2 / a := by
    rw [sub_le_iff_le_add]
    field_simp
    dsimp only [a]
    nlinarith [sq_nonneg (u - 2)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * a / (a ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  rw [sub_div]
  change _ ≤ β / n - 2 / n - 1 / (n * u)
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅

/-- Every consecutive pair of actual spin probabilities has the interpolated log ratio,
including the first and last edges of odd and even qubit grids. -/
theorem log_spinProbability_sub_log (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    Real.log (spinProbability n β v) - Real.log (spinProbability n β u) =
      spinLogRatio n β (twiceSectorSpin n u + 2) := by
  let j := twiceSectorSpin n u
  let t : ℝ := j + 2
  let N : ℝ := n
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = j + 2 := by dsimp [j]; omega
  have hN : 2 * (v : ℕ) + (j + 2) = (n : ℕ) := by dsimp [j]; omega
  have hNr : (2 : ℝ) * (v : ℕ) + ((j : ℝ) + 2) = N := by dsimp only [N]; exact_mod_cast hN
  have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have htn : t ≤ N := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) v.val]
  let a : ℝ := spinSectorDimension (v.val + 1) j
  let b : ℝ := spinSectorDimension v.val (j + 2)
  have hp := spinProposal_balance v.val j
  change a * spinUpProposal (v.val + 1) j = b * spinDownProposal v.val (j + 2) at hp
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hp
  have hel : a * ((N + 2 - t) * (t + 1) ^ 2) = b * ((N + 2 + t) * (t - 1) ^ 2) := by
    have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (j : ℝ) + 2 + 1 ≠ 0 := by positivity
    field_simp at hp
    rw [← hNr]
    dsimp only [t]
    linear_combination 2 * hp
  have hA : 0 < N + 2 - t := by linarith
  have hB : 0 < N + 2 + t := by linarith
  have hC : 0 < t + 1 := by linarith
  have hD : 0 < t - 1 := by linarith
  have ha : 0 < a := by dsimp [a]; exact_mod_cast spinSectorDimension_pos _ _
  have hb : 0 < b := by dsimp [b]; exact_mod_cast spinSectorDimension_pos _ _
  have hlog := congrArg Real.log hel
  rw [Real.log_mul ha.ne' (by positivity), Real.log_mul hb.ne' (by positivity),
    Real.log_mul hA.ne' (by positivity), Real.log_mul hB.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hz : 0 < ∑ i, spinGibbsWeight n β i :=
    Finset.sum_pos (fun i _ => spinGibbsWeight_pos n β i) Finset.univ_nonempty
  have hw := workingEnergy_spin_step n j
  unfold spinProbability
  rw [Real.log_div (spinGibbsWeight_pos n β v).ne' hz.ne',
    Real.log_div (spinGibbsWeight_pos n β u).ne' hz.ne']
  unfold spinGibbsWeight
  rw [hj, hu]
  change Real.log (b * Real.exp (-β * workingEnergy n (((j + 2 : ℕ) : ℝ) / 2))) - _ -
    (Real.log (a * Real.exp (-β * workingEnergy n ((j : ℝ) / 2))) - _) = spinLogRatio N β t
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  simp only [Nat.cast_add, Nat.cast_ofNat] at *
  unfold spinLogRatio
  have hmul : -β * workingEnergy n (((j : ℝ) + 2) / 2) + β * workingEnergy n ((j : ℝ) / 2) =
      β * t / N := by
    dsimp only [t, N]
    linear_combination -β * hw
  linarith only [hlog, hmul]

/-- Consecutive values of the interpolated log ratio have uniform downward drift through
the entire grid at high and critical temperatures. -/
theorem spinLogRatio_step_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t + 2 ≤ n) :
    spinLogRatio n β (t + 2) ≤ spinLogRatio n β t +
      2 * ((β - 2) / n - 1 / (n * Real.sqrt n)) := by
  have hh (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
    hasDerivAt_spinLogRatio (β := β) (by linarith : 0 < n)
      (ht.trans_le hy.1) (hy.2.trans htn)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
    (fun y hy => (hh y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hh y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt)
  have hle := deriv_spinLogRatio_le (β := β) hn (ht.trans hc.1) (hc.2.le.trans htn)
  rw [he, show t + 2 - t = 2 by ring] at hle
  linarith only [hle]

/-- The log probabilities have a uniform second difference, stated in the original
downward index order. -/
theorem spinProbability_log_second_difference (n : ℕ+) (hn : 16 ≤ (n : ℕ)) (β : ℝ)
    (a b c : SpinLevel n) (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1) :
    Real.log (spinProbability n β c) - Real.log (spinProbability n β b) ≤
      Real.log (spinProbability n β b) - Real.log (spinProbability n β a) +
        2 * ((β - 2) / n - 1 / ((n : ℝ) * Real.sqrt n)) := by
  have ha := twiceSectorSpin_add n a
  have hb := twiceSectorSpin_add n b
  have hc := twiceSectorSpin_add n c
  have h₁ : twiceSectorSpin n b = twiceSectorSpin n c + 2 := by omega
  have h₂ : twiceSectorSpin n c + 2 + 2 ≤ (n : ℕ) := by omega
  have h₃ : (1 : ℝ) < (twiceSectorSpin n c : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n c)]
  have h := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) h₃
    (by exact_mod_cast h₂)
  have hr := log_spinProbability_sub_log n β a b hab
  rw [h₁, Nat.cast_add, Nat.cast_ofNat] at hr
  linarith only [hr, log_spinProbability_sub_log n β b c hbc, h]

end

end Papers.arxiv_2607_21798

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-! # The two ranges of Gibbs log-ratio drift below the critical temperature -/

namespace Papers.arxiv_2607_21798

section

open Set

/-- Positive log-mass drift up to a cutoff with negative free-energy slope. -/
theorem spinLogRatio_left {β n a d t : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n) (ht : 1 < t)
    (ha : a < 1) (hd : 0 < d) (hcut : t / (n + 2) ≤ a)
    (hdrift : ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y) :
    min d 1 / Real.sqrt n ≤ spinLogRatio n β t := by
  let x := t / (n + 2)
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n + 2 := by linarith
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := div_pos ht0 hn2
  have hx1 : x < 1 := hcut.trans_lt ha
  have htm : 0 < t - 1 := by linarith
  have htp : 0 < t + 1 := by linarith
  have htn : t < n + 2 := (div_lt_one hn2).mp hx1
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have hx : x ∈ Ioo (-1) 1 := ⟨by linarith, hx1⟩
  have hform : 2 * Real.artanh x = Real.log (n + 2 + t) - Real.log (n + 2 - t) := by
    rw [Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩]
    have he : (1 + x) / (1 - x) = (n + 2 + t) / (n + 2 - t) := by
      dsimp [x]
      field_simp
    rw [he, Real.log_div hp.ne' hm.ne']
    ring
  have hphys := hdrift x ⟨hx0.le, hcut⟩
  rw [deriv_spinFreeEnergy β hx] at hphys
  have htemp : β * x ≤ β * t / n := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht0.le hn0 (by linarith)) hβ
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos htp htm)
  rw [Real.log_div htp.ne' htm.ne', inv_div] at hlog
  have hpoly : 2 / t ≤ 2 * (Real.log (t + 1) - Real.log (t - 1)) := by
    have hq : 1 / t ≤ 1 - (t - 1) / (t + 1) := by
      field_simp
      linarith
    linear_combination 2 * hq + 2 * hlog
  have hlarge : d * t / n ≤ 2 * d * x := by
    dsimp only [x]
    field_simp
    linarith only [hn]
  have hu : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsq := Real.sq_sqrt hn0.le
  have hscale : min d 1 / Real.sqrt n ≤ d * t / n + 2 / t := by
    rcases le_or_gt t (Real.sqrt n) with h | h
    · have hh : min d 1 / Real.sqrt n ≤ 1 / t :=
        div_le_div₀ (by norm_num) (min_le_right _ _) ht0 h
      linear_combination hh + (div_nonneg (mul_nonneg hd.le ht0.le) hn0.le) +
        (div_nonneg zero_le_one ht0.le)
    · have hh : min d 1 / Real.sqrt n ≤ d * t / n := by
        calc
          _ ≤ d / Real.sqrt n := div_le_div_of_nonneg_right (min_le_left _ _) hu.le
          _ = d * Real.sqrt n / n := by field_simp; nlinarith only [hsq]
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.le hd.le) hn0.le
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
  unfold spinLogRatio
  linarith only [hscale, hlarge, hpoly, hphys, hform, htemp]

private theorem spinLogRatio_right_deriv {β n a t H : ℝ} (hn : 2 ≤ n)
    (ht : 1 < t) (htn : t ≤ n) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hcut : a ≤ t / (n + 2)) (hH : 0 < H) (hdef : β + H = 2 / (1 - a ^ 2))
    (hsize : 4 * β ≤ H * n) : deriv (spinLogRatio n β) t ≤ -H / (4 * n) := by
  have hn0 : 0 < n := by linarith
  let A := n + 2
  have hA : 0 < A := by dsimp [A]; linarith
  have htA : t < A := by dsimp [A]; linarith
  have ht0 : 0 < t := by linarith
  have hgap : 0 < 1 - a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0 < 1 + a by linarith [ha.1])]
  have hmat : 0 < A ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr htA) (add_pos hA ht0)]
  have hc : a * A ≤ t := (le_div_iff₀ hA).mp hcut
  have hmain : (β + H) / A ≤ 2 * A / (A ^ 2 - t ^ 2) := by
    rw [hdef, div_div, div_le_div_iff₀ (mul_pos hgap hA) hmat]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg ha.1.le hA.le) hc 2]
  have hd : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have hbase : β / n - (β + H) / A ≤ -H / (4 * n) := by
    field_simp
    dsimp only [A]
    nlinarith only [hsize, mul_nonneg hH.le (sub_nonneg.mpr hn)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * A / (A ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  linarith only [hbase, hmain, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd.le]

/-- Below the critical temperature, every edge has uniformly positive drift to the
right or lies in the region where the log-ratio decreases by order `1/n` per step. -/
theorem exists_low_temperature_logRatio_drift {β : ℝ} (hβ : 2 < β) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  obtain ⟨a, ha, d, hd, hcurv, hdrift⟩ := exists_spinFreeEnergy_drift_cut hβ
  have hβp : 0 < β := by linarith
  let H := 2 / (1 - a ^ 2) - β
  have hH : 0 < H := by
    dsimp [H]
    rw [deriv2_spinFreeEnergy β ⟨by linarith [ha.1], ha.2⟩] at hcurv
    linear_combination 2 * hcurv
  have hdef : β + H = 2 / (1 - a ^ 2) := by dsimp [H]; ring
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * β / H)
  let c := min (min d 1) (H / 2)
  have hc : 0 < c := lt_min (lt_min hd zero_lt_one) (by positivity)
  refine ⟨c, hc, max 2 K, ?_⟩
  intro n hn t ht htn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hsize : 4 * β ≤ H * n := by
    have h := (div_le_iff₀ hH).mp (hK.trans hKn)
    linarith only [h]
  have hn0 : 0 < (n : ℝ) := by linarith
  by_cases hcut : t / (n + 2 : ℝ) ≤ a
  · exact Or.inl ((div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      (spinLogRatio_left hβp.le hn2 ht ha.2 hd hcut hdrift))
  · right
    have hda (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
      hasDerivAt_spinLogRatio (β := β) hn0 (ht.trans_le hy.1) (hy.2.trans htn)
    obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
      (fun z hz => (hda z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hda z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
    have hyc : a ≤ y / (n + 2 : ℝ) := (le_of_not_ge hcut).trans
      (div_le_div_of_nonneg_right hy.1.le (by positivity))
    have hle := spinLogRatio_right_deriv hn2 (ht.trans hy.1) (hy.2.le.trans htn)
      ha hyc hH hdef hsize
    rw [he, show t + 2 - t = 2 by ring] at hle
    have hch : c / (n : ℝ) ≤ (H / 2) / n :=
      div_le_div_of_nonneg_right (min_le_right _ _) hn0.le
    have hh : 2 * (-H / (4 * n)) = -((H / 2) / (n : ℝ)) := by ring
    linarith only [hle, hch, hh]

private theorem exists_noncritical_logRatio_drift {β : ℝ} (hβ : β ≠ 2) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  rcases lt_or_gt_of_ne hβ with h | h
  · refine ⟨2 * (2 - β), by linarith, 16, fun n hn t ht htn => Or.inr ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hh := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) ht htn
    have hz : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    linear_combination hh + 2 * hz
  · exact exists_low_temperature_logRatio_drift h

/-- The window from Proposition D.2, with a temperature-dependent coefficient. -/
noncomputable def spinCDFWidth (n : ℕ+) (β A : ℝ) : ℝ :=
  A * (n : ℝ) ^ (if β = 2 then 3 / 4 else 1 / 2 : ℝ)

/-- The normalized Gibbs law meets the drift criterion for a smaller-tail bound. Edges
are oriented towards increasing spin. The width has critical exponent three quarters
and noncritical exponent one half. -/
theorem exists_spinProbability_drift (β : ℝ) :
    ∃ A > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      let W := spinCDFWidth n β A
      1 ≤ W ∧ ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
        1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
        Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
          Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2 := by
  by_cases hb : β = 2
  · subst β
    refine ⟨1, zero_lt_one, 16, fun n hn => ?_⟩
    let w := (n : ℝ) ^ (3 / 4 : ℝ)
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    have he : spinCDFWidth n 2 1 = w := by simp [spinCDFWidth, w]
    have hsq : w ^ 2 = (n : ℝ) * Real.sqrt n := by
      dsimp only [w]
      rw [← Real.rpow_mul_natCast hn0.le, Real.sqrt_eq_rpow,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hn0.ne']
      ring
    rw [he]
    refine ⟨Real.one_le_rpow hn1 (by norm_num), fun v u z hv hu => Or.inr ?_⟩
    have h := spinProbability_log_second_difference n hn 2 z u v hu hv
    have hpos : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    rw [hsq]
    linear_combination h + hpos
  · obtain ⟨c, hc, N, hdrift⟩ := exists_noncritical_logRatio_drift hb
    let A := max 1 (1 / c)
    have hA : 1 ≤ A := le_max_left _ _
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    have hAc : 1 ≤ c * A := by
      have := (div_le_iff₀ hc).mp (le_max_right 1 (1 / c))
      linarith only [this]
    have hAc2 : 1 ≤ c * A ^ 2 := by
      have hm : A ≤ A ^ 2 := by nlinarith [mul_nonneg hA0.le (sub_nonneg.mpr hA)]
      exact hAc.trans (mul_le_mul_of_nonneg_left hm hc.le)
    refine ⟨A, hA0, N, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    let u := Real.sqrt (n : ℝ)
    have hu : 0 < u := Real.sqrt_pos.mpr hn0
    have hu1 : 1 ≤ u := (Real.one_le_sqrt).mpr hn1
    have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
    have he : spinCDFWidth n β A = A * u := by simp [spinCDFWidth, hb, u, Real.sqrt_eq_rpow]
    rw [he]
    refine ⟨one_le_mul_of_one_le_of_one_le hA hu1, fun v y z hv hy => ?_⟩
    have hvn := twiceSectorSpin_add n v
    have hyn := twiceSectorSpin_add n y
    have hzn := twiceSectorSpin_add n z
    let t : ℝ := twiceSectorSpin n v + 2
    have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n v)]
    have htn : t + 2 ≤ n := by
      dsimp only [t]
      exact_mod_cast (show twiceSectorSpin n v + 2 + 2 ≤ (n : ℕ) by omega)
    have hj : twiceSectorSpin n y = twiceSectorSpin n v + 2 := by omega
    have hlog₁ := log_spinProbability_sub_log n β y v hv
    have hlog₂ := log_spinProbability_sub_log n β z y hy
    rw [hj, Nat.cast_add, Nat.cast_ofNat] at hlog₂
    rcases hdrift n hn t ht htn with hl | hr
    · left
      rw [hlog₁]
      refine le_trans ?_ hl
      change 1 / (A * u) ≤ c / u
      field_simp
      linarith only [hAc]
    · right
      rw [hlog₁, hlog₂]
      apply le_trans hr
      have hs : 1 / (A * u) ^ 2 ≤ c / n := by
        rw [mul_pow, hsq]
        field_simp
        linarith only [hAc2]
      linarith only [hs]

end

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-!
# A tail estimate from discrete logarithmic slopes

For positive weights on a finite interval, suppose that each logarithmic slope below
`1 / W` is followed by a drop of at least `1 / W²`. At each site the smaller of the
two inclusive tails then has mass at most `4 * W` times the weight of the site.

In the direction where the weights are decreasing, their logarithmic decay rate reaches
`1 / W` after at most `⌈W⌉` steps, unless that endpoint of the interval is reached first.
-/

section

namespace PaperLib

open Finset Real

private theorem sum_range_le_of_eventual_ratio {f : ℕ → ℝ} {n A : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hf : ∀ k ≤ n, 0 ≤ f k) (hmono : ∀ k < n, f (k + 1) ≤ f k)
    (hratio : ∀ k < n, A ≤ k → (W + 1) * f (k + 1) ≤ W * f k) :
    ∑ k ∈ range (n + 1), f k ≤ (W + 1 + A) * f 0 := by
  suffices bound : ∀ r k : ℕ, k + r ≤ n →
      ∑ j ∈ range (r + 1), f (k + j) ≤ (W + 1 + (↑(A - k) : ℝ)) * f k by
    simpa using bound n 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro k hk
    simp only [Nat.zero_add, sum_range_one, Nat.add_zero]
    have hfk := hf k (by omega)
    have hA : (0 : ℝ) ≤ ↑(A - k) := by positivity
    nlinarith [mul_nonneg hfk (add_nonneg hW hA)]
  | succ r ih =>
    intro k hk
    rw [sum_range_succ' _ (r + 1)]
    simp only [Nat.add_zero, ← Nat.add_assoc]
    have hb := ih (k + 1) (by omega)
    simp only [Nat.add_right_comm k 1] at hb
    apply (add_le_add_left hb (f k)).trans
    by_cases hAk : A ≤ k
    · simp only [Nat.sub_eq_zero_of_le hAk,
        Nat.sub_eq_zero_of_le (show A ≤ k + 1 by omega), Nat.cast_zero, add_zero]
      linarith [hratio k (by omega) hAk]
    · have hdiff : A - k = (A - (k + 1)) + 1 := by omega
      rw [hdiff, Nat.cast_add, Nat.cast_one]
      have hc : 0 ≤ W + 1 + (↑(A - (k + 1)) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hmono k (by omega)) hc]

private theorem sum_range_le_of_log_decay {f : ℕ → ℝ} {n : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hf : ∀ k ≤ n, 0 < f k)
    (hstart : 0 < n → 0 ≤ log (f 0) - log (f 1))
    (hstep : ∀ k, k + 1 < n → 0 ≤ log (f k) - log (f (k + 1)) →
      1 / W ≤ log (f (k + 1)) - log (f (k + 2)) ∨
      log (f k) - log (f (k + 1)) + 1 / W ^ 2 ≤ log (f (k + 1)) - log (f (k + 2))) :
    ∑ k ∈ range (n + 1), f k ≤ 4 * W * f 0 := by
  have hWp : 0 < W := by linarith
  let d (k : ℕ) := log (f k) - log (f (k + 1))
  have hd (k) (hk : k < n) : 1 / W ≤ d k ∨ (k : ℝ) / W ^ 2 ≤ d k := by
    induction k with
    | zero => exact Or.inr (by simpa [d] using hstart hk)
    | succ k ih =>
      obtain ha | ha := ih (by omega)
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · exact Or.inl (by dsimp [d] at *; linarith [show 0 ≤ 1 / W ^ 2 by positivity])
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · right
          rw [Nat.cast_succ, add_div]
          exact (add_le_add_left ha _).trans hb
  have hnonneg (k) (hk : k < n) : 0 ≤ d k := by
    obtain ha | ha := hd k hk <;> exact le_trans (by positivity) ha
  have hmono (k) (hk : k < n) : f (k + 1) ≤ f k :=
    (Real.log_le_log_iff (hf _ (by omega)) (hf _ (by omega))).mp (sub_nonneg.mp (hnonneg k hk))
  have hratio (k) (hk : k < n) (hA : ⌈W⌉₊ ≤ k) : (W + 1) * f (k + 1) ≤ W * f k := by
    have hWk : W ≤ k := (Nat.le_ceil W).trans (by exact_mod_cast hA)
    have hrate : 1 / W ≤ d k := by
      obtain ha | ha := hd k hk
      · exact ha
      · apply le_trans _ ha
        apply (le_div_iff₀ (by positivity : 0 < W ^ 2)).2
        rwa [pow_two, ← mul_assoc, one_div_mul_cancel hWp.ne', one_mul]
    have hr := (Real.add_one_le_exp (d k))
    have he : Real.exp (d k) = f k / f (k + 1) := by
      dsimp [d]
      rw [← Real.log_div (hf _ (by omega)).ne' (hf _ (by omega)).ne',
        Real.exp_log (div_pos (hf _ (by omega)) (hf _ (by omega)))]
    rw [he] at hr
    have hb := (le_div_iff₀ (hf (k + 1) (by omega))).mp ((add_le_add_left hrate 1).trans hr)
    have hc := mul_le_mul_of_nonneg_left hb hWp.le
    calc
      (W + 1) * f (k + 1) = W * ((1 / W + 1) * f (k + 1)) := by
        rw [← mul_assoc, mul_add, mul_one_div_cancel hWp.ne', mul_one, add_comm]
      _ ≤ W * f k := hc
  apply (sum_range_le_of_eventual_ratio hWp.le (fun k hk ↦ (hf k hk).le) hmono hratio).trans
  apply mul_le_mul_of_nonneg_right _ (hf 0 (by omega)).le
  linarith [Nat.ceil_lt_add_one hWp.le]

/-- If every log slope below `1/W` drops by at least `1/W²` at the next edge, at least
one inclusive tail at each site has mass at most `4 W` times the weight at that site. -/
theorem min_sum_Icc_le_of_logSlope_drop {w : ℕ → ℝ} {m N : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hm : m ≤ N) (hw : ∀ i ≤ N, 0 < w i)
    (hdrop : ∀ i, i + 1 < N →
      1 / W ≤ log (w (i + 1)) - log (w i) ∨
      log (w (i + 2)) - log (w (i + 1)) ≤ log (w (i + 1)) - log (w i) - 1 / W ^ 2) :
    min (∑ i ∈ Icc 0 m, w i) (∑ i ∈ Icc m N, w i) ≤ 4 * W * w m := by
  have hWp : 0 < W := by linarith
  by_cases hmN : m = N
  · subst N
    apply (min_le_right ..).trans
    simp only [Icc_self, sum_singleton]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * W - 1) (hw m (by omega)).le]
  by_cases hdir : log (w (m + 1)) ≤ log (w m)
  · apply (min_le_right ..).trans
    have hr := sum_range_le_of_log_decay (f := fun k ↦ w (m + k)) (n := N - m) hW
      (fun k hk ↦ hw _ (by omega)) (fun _ ↦ by simpa using sub_nonneg.mpr hdir) (by
        intro k hk hs
        right
        obtain h | h := hdrop (m + k) (by omega)
        · exfalso
          simp only [Nat.add_assoc] at h
          linarith [show 0 < 1 / W by positivity]
        · simp only [Nat.add_assoc] at h
          linarith)
    have he : Icc m N = Ico m (N + 1) := by ext k; simp
    rw [he, sum_Ico_eq_sum_range, show N + 1 - m = N - m + 1 by omega]
    simpa using hr
  · apply (min_le_left ..).trans
    have hl := sum_range_le_of_log_decay (f := fun k ↦ w (m - k)) (n := m) hW
      (fun k _ ↦ hw _ (by omega)) (by
        intro hpos
        obtain h | h := hdrop (m - 1) (by omega)
        all_goals rw [show m - 1 + 1 = m by omega] at h
        · simp only [Nat.sub_zero]
          linarith [show 0 < 1 / W by positivity]
        · rw [show m - 1 + 2 = m + 1 by omega] at h
          simp only [Nat.sub_zero]
          linarith [show 0 ≤ 1 / W ^ 2 by positivity]) (by
        intro k hk _
        obtain h | h := hdrop (m - (k + 2)) (by omega)
        all_goals rw [show m - (k + 2) + 1 = m - (k + 1) by omega] at h
        · exact Or.inl h
        · rw [show m - (k + 2) + 2 = m - k by omega] at h
          exact Or.inr (by linarith))
    rw [← Nat.range_succ_eq_Icc_zero, ← sum_range_reflect w]
    simpa using hl

end PaperLib

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-! # The smaller cumulative Gibbs mass in Proposition D.2 -/

namespace Papers.arxiv_2607_21798

section

open Finset

/-- Every finite-temperature Gibbs sector has strictly positive probability. -/
theorem spinProbability_pos (n : ℕ+) (β : ℝ) (m : SpinLevel n) : 0 < spinProbability n β m :=
  div_pos (spinGibbsWeight_pos n β m)
    (sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) univ_nonempty)

/-- Spin level at a given number of upward steps from minimal spin, capped at maximal spin. -/
def spinLevelFromBottom (n : ℕ+) (i : ℕ) : SpinLevel n :=
  ⟨(n : ℕ) / 2 - i, by omega⟩

private theorem spinCDF_of_drift {n : ℕ+} {β W : ℝ} (hW : 1 ≤ W)
    (hd : ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
      1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
      Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
        Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2)
    (m : SpinLevel n) :
    min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
      4 * W * spinProbability n β m := by
  let N := (n : ℕ) / 2
  let j := N - m.val
  let w := fun i ↦ spinProbability n β (spinLevelFromBottom n i)
  have hm : m.val ≤ N := Nat.le_of_lt_succ m.isLt
  have h := PaperLib.min_sum_Icc_le_of_logSlope_drop (w := w) (N := N) hW
    (show j ≤ N from Nat.sub_le ..) (fun i _ ↦ spinProbability_pos ..) (by
      intro i hi
      apply hd
      all_goals dsimp [spinLevelFromBottom, N] at *; omega)
  have hleft : (∑ i ∈ Icc 0 j, w i) = ∑ u ∈ Ici m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      simp only [mem_Icc] at hi
      apply mem_Ici.mpr
      change m.val ≤ N - i
      dsimp [j] at hi
      omega
    · intro u hu
      replace hu := mem_Ici.mp hu
      change m.val ≤ u.val at hu
      exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le_sub_left hu _⟩
    · intro i hi
      change N - (N - i) = i
      have := (mem_Icc.mp hi).2
      dsimp [j] at this
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hright : (∑ i ∈ Icc j N, w i) = ∑ u ∈ Iic m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      apply mem_Iic.mpr
      change N - i ≤ m.val
      have hh := (mem_Icc.mp hi).1
      dsimp [j] at hh
      omega
    · intro u hu
      replace hu := mem_Iic.mp hu
      change u.val ≤ m.val at hu
      exact mem_Icc.mpr ⟨Nat.sub_le_sub_left hu _, Nat.sub_le ..⟩
    · intro i hi
      change N - (N - i) = i
      have hh := (mem_Icc.mp hi).2
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hm' : spinLevelFromBottom n j = m := by
    apply Fin.ext
    change N - (N - m.val) = m.val
    omega
  rw [hleft, hright] at h
  simpa only [w, hm'] using h

/-- Proposition D.2. A single constant at each fixed temperature controls both parities
and every positive size, with power three quarters at criticality and one half elsewhere.
Here `Ici m` denotes the lower-spin tail because the index increases as spin decreases. -/
theorem spinProbability_cumulative_bound (β : ℝ) :
    ∃ C > 0, ∀ (n : ℕ+) (m : SpinLevel n),
      min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
        spinCDFWidth n β C * spinProbability n β m := by
  obtain ⟨A, hA, N, hd⟩ := exists_spinProbability_drift β
  let B (n : ℕ+) := ∑ u, 1 / spinProbability n β u
  have hB n : 0 ≤ B n := sum_nonneg fun _ _ ↦ (one_div_pos.mpr (spinProbability_pos ..)).le
  let S := ∑ k ∈ range N, B k.succPNat
  let C := 4 * A + S
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ hB _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n m ↦ ?_⟩
  let p := spinProbability n β
  have hp := spinProbability_pos n β m
  let r : ℝ := if β = 2 then 3 / 4 else 1 / 2
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  have hr : 1 ≤ (n : ℝ) ^ r := Real.one_le_rpow hn₁ (by dsimp [r]; split <;> norm_num)
  by_cases hn : N ≤ (n : ℕ)
  · obtain ⟨hw, hdrop⟩ := hd n hn
    refine (spinCDF_of_drift hw hdrop m).trans ?_
    apply mul_le_mul_of_nonneg_right _ hp.le
    change 4 * (A * (n : ℝ) ^ r) ≤ C * (n : ℝ) ^ r
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) (by positivity)
  · have hni := n.natPred_add_one
    have hk : n.natPred ∈ range N := mem_range.mpr (by omega)
    have hb := single_le_sum (fun k (_ : k ∈ range N) ↦ hB k.succPNat) hk
    rw [PNat.succPNat_natPred] at hb
    have hm := single_le_sum (fun u (_ : u ∈ univ) ↦
      (one_div_pos.mpr (spinProbability_pos n β u)).le) (mem_univ m)
    have hmc : 1 / (p m) ≤ C := by change _ ≤ B n at hm; dsimp [C]; linarith only [hm, hb, hA]
    have htot : (∑ u ∈ Ici m, p u) ≤ 1 := by
      rw [← spinProbability_sum n β]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ (spinProbability_pos ..).le)
    refine (min_le_left ..).trans (htot.trans ?_)
    change 1 ≤ (C * (n : ℝ) ^ r) * p m
    exact ((div_le_iff₀ hp).mp hmc).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hr) hp.le)

end

end Papers.arxiv_2607_21798

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-! # Prefix cuts in the one-dimensional Cheeger bound, Proposition D.1 -/

namespace Papers.arxiv_2607_21798

section

open Finset

private theorem sum_consecutive_pairs {N : ℕ} (f : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (∑ u, ∑ v, if v.val = u.val + 1 then f u v else 0) =
      ∑ i : Fin N, f i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have hz : (∑ v : Fin (N + 1), if v.val = (Fin.last N).val + 1 then f (Fin.last N) v else 0) = 0 :=
    sum_eq_zero fun v _ ↦ if_neg (by have := v.isLt; simp only [Fin.val_last]; omega)
  rw [hz, add_zero]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single i.succ]
  · simp
  · intro j _ hj
    exact if_neg (fun h ↦ hj (Fin.ext h))
  · simp

/-- Splitting an ordered-pair sum supported on the adjacent edges into the two orientations. -/
theorem path_sum_adjacent {N : ℕ} (T : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hT : ∀ u v, u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → T u v = 0) :
    (∑ u, ∑ v, T u v) = (∑ i : Fin N, T i.castSucc i.succ) + ∑ i : Fin N, T i.succ i.castSucc := by
  have hsplit (u v : Fin (N + 1)) : T u v =
      (if v.val = u.val + 1 then T u v else 0) + (if u.val = v.val + 1 then T u v else 0) := by
    by_cases h₁ : v.val = u.val + 1
    · have h₂ : u.val ≠ v.val + 1 := by omega
      rw [if_neg h₂, if_pos h₁, add_zero]
    by_cases h₂ : u.val = v.val + 1
    · rw [if_neg h₁, if_pos h₂, zero_add]
    simp only [if_neg h₁, if_neg h₂, add_zero, hT u v h₂ h₁]
  trans ∑ u, ∑ v, ((if v.val = u.val + 1 then T u v else 0) +
    (if u.val = v.val + 1 then T u v else 0))
  · exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ hsplit u v
  simp only [sum_add_distrib]
  rw [sum_consecutive_pairs, Finset.sum_comm (f := fun u v : Fin (N + 1) ↦
    if u.val = v.val + 1 then T u v else 0), sum_consecutive_pairs]

private def edgeIndicator {N : ℕ} (i : Fin N) (x : Fin (N + 1)) : ℝ :=
  if i.castSucc < x then 1 else 0

private theorem path_telescope {N : ℕ} (g : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    ∑ i, edgeIndicator i x * (g i.succ - g i.castSucc) = g x - g 0 := by
  induction x using Fin.induction with
  | zero => simp [edgeIndicator]
  | succ i ih =>
    have hstep (j : Fin N) : edgeIndicator j i.succ = edgeIndicator j i.castSucc +
        if j = i then 1 else 0 := by
      simp only [edgeIndicator, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.le, h.ne]
      · simp
      · simp [h.not_ge, h.not_gt, h.ne']
    simp_rw [hstep, add_mul, sum_add_distrib]
    rw [ih]
    simp [ite_mul]

private theorem path_partition {N : ℕ} (p : Fin (N + 1) → ℝ) (i : Fin N) :
    (∑ u ∈ Iic i.castSucc, p u) + (∑ u ∈ Ici i.succ, p u) = ∑ u, p u := by
  rw [← sum_union]
  · congr 1
    ext u
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    change u.val ≤ i.val ∨ i.val + 1 ≤ u.val
    omega
  · apply disjoint_left.mpr
    intro u hl hr
    have h₁ := mem_Iic.mp hl
    have h₂ := mem_Ici.mp hr
    exact (not_le_of_gt Fin.castSucc_lt_succ) (h₂.trans h₁)

private theorem path_median {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) :
    ∃ m : Fin (N + 1), ∀ i : Fin N,
      (i.castSucc < m →
        ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc →
        ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u) := by
  classical
  let A := univ.filter fun x : Fin (N + 1) ↦ 1 / 2 ≤ ∑ u ∈ Iic x, p u
  have hlast : (Iic (Fin.last N)) = univ := by ext u; simp [Fin.le_last]
  have hA : A.Nonempty := ⟨Fin.last N, mem_filter.mpr ⟨mem_univ _, by rw [hlast, hnorm]; norm_num⟩⟩
  let m := A.min' hA
  have hm : 1 / 2 ≤ ∑ u ∈ Iic m, p u := (mem_filter.mp (A.min'_mem hA)).2
  refine ⟨m, fun i ↦ ?_⟩
  have hpart := (path_partition p i).trans hnorm
  constructor
  · intro hlt
    have hn : i.castSucc ∉ A := fun h ↦ hlt.not_ge (A.min'_le _ h)
    have hh : ∑ u ∈ Iic i.castSucc, p u < 1 / 2 :=
      lt_of_not_ge (fun h ↦ hn (mem_filter.mpr ⟨mem_univ _, h⟩))
    linarith
  · intro hle
    have hh := sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hle) (fun u _ _ ↦ hp u)
    linarith only [hh, hpart, hm]

private theorem path_anchored_sum {N : ℕ} (p g : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    ∑ x, p x * (g x - g m) =
      ∑ i : Fin N, (∑ x, p x * (edgeIndicator i x - edgeIndicator i m)) *
        (g i.succ - g i.castSucc) := by
  calc
    _ = ∑ x, ∑ i : Fin N, p x * (edgeIndicator i x - edgeIndicator i m) *
        (g i.succ - g i.castSucc) := by
      apply sum_congr rfl
      intro x _
      simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, path_telescope]
      ring
    _ = _ := by rw [sum_comm]; simp only [sum_mul]

private theorem path_coefficient {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) (m : Fin (N + 1)) (i : Fin N)
    (hm : (i.castSucc < m → ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc → ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u)) :
    |∑ x, p x * (edgeIndicator i x - edgeIndicator i m)| =
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := by
  have hset : univ.filter (fun x : Fin (N + 1) ↦ i.castSucc < x) = Ici i.succ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_Ici]
    change i.val < x.val ↔ i.val + 1 ≤ x.val
    omega
  have hright : (∑ x, p x * edgeIndicator i x) = ∑ u ∈ Ici i.succ, p u := by
    simp only [edgeIndicator, mul_ite, mul_one, mul_zero, ← sum_filter, hset]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hright, hnorm]
  have hpart := (path_partition p i).trans hnorm
  rcases lt_or_ge i.castSucc m with h | h
  · rw [edgeIndicator, if_pos h, one_mul, min_eq_left (hm.1 h)]
    have hh := sum_nonneg (s := Iic i.castSucc) (fun u _ ↦ hp u)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [edgeIndicator, if_neg (not_lt_of_ge h), mul_zero, sub_zero,
      abs_of_nonneg (sum_nonneg fun u _ ↦ hp u), min_eq_right (hm.2 h)]

/-- The one-dimensional Cheeger inequality in Dirichlet-form form. The edge masses
`c` are stationary currents. The weighted degree condition is the maximum total exit
rate bound, and the cut condition needs only the single-edge prefix cuts. -/
theorem path_dirichlet_cheeger {N : ℕ} (p : Fin (N + 1) → ℝ) (c : Fin N → ℝ)
    (hp : ∀ u, 0 ≤ p u) (hnorm : ∑ u, p u = 1) (hc : ∀ i, 0 ≤ c i)
    {Φ B : ℝ} (hΦ : 0 ≤ Φ) (hB : 0 ≤ B)
    (hcut : ∀ i : Fin N, Φ * min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) ≤ c i)
    (hdeg : ∀ u : Fin (N + 1),
      (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) ≤ B * p u)
    (f : Fin (N + 1) → ℝ) :
    Φ ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * B * ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2 := by
  obtain ⟨m, hm⟩ := path_median hp hnorm
  let g := fun u ↦ f u - f m
  let S := ∑ u, p u * (g u) ^ 2
  let E := ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2
  let K (i : Fin N) := ∑ x, p x * (edgeIndicator i x - edgeIndicator i m)
  let d (i : Fin N) := g i.succ - g i.castSucc
  let b (i : Fin N) := g i.succ + g i.castSucc
  have hS : 0 ≤ S := sum_nonneg fun u _ ↦ mul_nonneg (hp u) (sq_nonneg _)
  have hE : 0 ≤ E := sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have he : (∑ i, c i * (d i) ^ 2) = E := by
    dsimp [E, d, g]
    simp only [sub_sub_sub_cancel_right]
  have hrepr : S = ∑ i, K i * (d i * b i) := by
    have h := path_anchored_sum p (fun x ↦ (g x) ^ 2) m
    have h0 : g m = 0 := sub_self _
    have hadd (i : Fin N) : g i.succ ^ 2 - g i.castSucc ^ 2 = d i * b i := by
      dsimp [d, b]
      ring
    simpa only [h0, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero,
      hadd, S, K] using h
  have hL : Φ * S ≤ ∑ i, c i * |d i| * |b i| := by
    rw [hrepr, mul_sum]
    apply sum_le_sum
    intro i _
    have kk := (path_coefficient hp hnorm m i (hm i))
    have hi : Φ * |K i| ≤ c i := by dsimp only [K]; rw [kk]; exact hcut i
    calc
      _ ≤ Φ * |K i * (d i * b i)| := mul_le_mul_of_nonneg_left (le_abs_self _) hΦ
      _ = (Φ * |K i|) * (|d i| * |b i|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ c i * |d i| * |b i| := by
        rw [mul_assoc (c i)]
        exact mul_le_mul_of_nonneg_right hi (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsumB : (∑ i, c i * b i ^ 2) ≤ 2 * B * S := by
    have hpoint (i : Fin N) : b i ^ 2 ≤ 2 * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      dsimp [b]
      nlinarith only [sq_nonneg (g i.succ - g i.castSucc)]
    have hid (i : Fin N) :
        (∑ u, (if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2) =
          c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      have hf (u : Fin (N + 1)) : (if u = i.castSucc ∨ u = i.succ then c i else 0) =
          (if u = i.castSucc then c i else 0) + (if u = i.succ then c i else 0) := by
        have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
        by_cases hl : u = i.castSucc <;> by_cases hr : u = i.succ <;> simp_all
      simp only [hf, add_mul, ite_mul, zero_mul, sum_add_distrib]
      simp [mul_add]
    calc
      _ ≤ ∑ i, 2 * (c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2)) := by
        apply sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (hpoint i) (hc i)]
      _ = 2 * ∑ u, (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2 := by
        rw [← mul_sum]
        simp_rw [← hid, sum_mul]
        rw [sum_comm]
      _ ≤ 2 * ∑ u, B * p u * (g u) ^ 2 := by
        gcongr with u
        exact hdeg u
      _ = _ := by dsimp only [S]; simp only [mul_assoc, mul_sum]
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin N))
    (r := fun i ↦ c i * |d i| * |b i|) (f := fun i ↦ c i * (d i) ^ 2)
    (g := fun i ↦ c i * (b i) ^ 2) (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _))
    (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)) (by
      intro i _
      apply le_of_eq
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      ring)
  rw [he] at hCS
  have hfin : Φ ^ 2 * S ≤ 2 * B * E := by
    rcases hS.eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ hz
    calc
      _ = (Φ * S) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hΦ hS) hL 2
      _ ≤ _ := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumB hE
      _ = _ := by ring
  have hvar : (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤ S := by
    let μ := ∑ v, p v * f v
    have hh (a : ℝ) : ∑ u, p u * (f u - a) ^ 2 =
        (∑ u, p u * (f u) ^ 2) - 2 * a * μ + a ^ 2 := by
      have heq (u) : p u * (f u - a) ^ 2 =
          p u * (f u) ^ 2 - (2 * a) * (p u * f u) + a ^ 2 * p u := by ring
      simp only [heq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm, mul_one, μ]
    change (∑ u, p u * (f u - μ) ^ 2) ≤ ∑ u, p u * (f u - f m) ^ 2
    rw [hh, hh]
    nlinarith only [sq_nonneg (μ - f m)]
  exact (mul_le_mul_of_nonneg_left hvar (sq_nonneg Φ)).trans hfin

end

end Papers.arxiv_2607_21798

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-! # Conductance of the coarse-grained spin chain -/

namespace Papers.arxiv_2607_21798

section

open Finset

/-- Stationary probability current through the cut between two neighboring indices. -/
noncomputable def spinEdgeCapacity (n : ℕ+) (β : ℝ) (i : Fin ((n : ℕ) / 2)) : ℝ :=
  spinProbability n β i.castSucc * spinRate n β i.succ i.castSucc

/-- Opposite directions have the same stationary flux. -/
theorem spinProbability_detailed_balance (n : ℕ+) (β : ℝ) (u v : SpinLevel n) :
    spinProbability n β u * spinRate n β v u = spinProbability n β v * spinRate n β u v := by
  unfold spinProbability
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, spinRate_detailed_balance]

/-- Each edge has strictly positive stationary flux when β≥0. -/
theorem spinEdgeCapacity_pos (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (i : Fin ((n : ℕ) / 2)) :
    0 < spinEdgeCapacity n β i :=
  mul_pos (spinProbability_pos ..)
    (lt_of_lt_of_le (by positivity) (spinRate_down_lower n hβ i.succ i.castSucc rfl))

/-- All prefix cuts have conductance at least a fixed-temperature constant times
`n` divided by the width in Proposition D.2. Both boundary edges are included. -/
theorem spinEdgeCapacity_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (i : Fin ((n : ℕ) / 2)),
      c * n / spinCDFWidth n β 1 *
        min (∑ u ∈ Iic i.castSucc, spinProbability n β u)
          (∑ u ∈ Ici i.succ, spinProbability n β u) ≤
      spinEdgeCapacity n β i := by
  obtain ⟨C, hC, htail⟩ := spinProbability_cumulative_bound β
  refine ⟨Real.exp (-β) / (12 * C), by positivity, fun n i ↦ ?_⟩
  let p := spinProbability n β
  let m := i.castSucc
  let l := ∑ u ∈ Iic m, p u
  let r := ∑ u ∈ Ici i.succ, p u
  let w := spinCDFWidth n β 1
  have hw : 0 < w := by dsimp [w, spinCDFWidth]; positivity
  have hwC : spinCDFWidth n β C = C * w := by simp [spinCDFWidth, w]
  have hr : r ≤ ∑ u ∈ Ici m, p u := by
    apply sum_le_sum_of_subset_of_nonneg (Ici_subset_Ici.mpr (Fin.castSucc_le_succ i))
    exact fun j _ _ ↦ (spinProbability_pos n β j).le
  have hcut : min l r ≤ C * w * p m :=
    (min_comm l r).le.trans ((min_le_min_right _ hr).trans (hwC ▸ htail n m))
  have hscale : 0 ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w := by positivity
  calc
    _ ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w * (C * w * p m) :=
      mul_le_mul_of_nonneg_left hcut hscale
    _ = p m * ((n : ℝ) * Real.exp (-β) / 12) := by field_simp
    _ ≤ spinEdgeCapacity n β i :=
      mul_le_mul_of_nonneg_left (spinRate_down_lower n hβ _ _ rfl) (spinProbability_pos ..).le

end

end Papers.arxiv_2607_21798

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-! # The actual birth–death generator and its stationary Dirichlet form -/

namespace Papers.arxiv_2607_21798

section

open Finset

/-- The backward generator on real scalar observables, with the source in column `u`. -/
noncomputable def spinBackward (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ)
    (u : SpinLevel n) : ℝ := ∑ v, spinRate n β v u * f v

/-- Stationary variance of a scalar observable. -/
noncomputable def spinChainVariance (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ) : ℝ :=
  ∑ u, spinProbability n β u * (f u - ∑ v, spinProbability n β v * f v) ^ 2

/-- Dirichlet energy of the coarse-grained chain, summed once per edge. -/
noncomputable def spinChainEnergy (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ) : ℝ :=
  ∑ i, spinEdgeCapacity n β i * (f i.succ - f i.castSucc) ^ 2

private theorem sum_spinJumps (n : ℕ+) (β : ℝ) (f : SpinLevel n → SpinLevel n → ℝ) :
    (∑ u, ∑ v, spinJumpRate n β v u * f u v) =
      (∑ i : Fin ((n : ℕ) / 2), spinJumpRate n β i.succ i.castSucc * f i.castSucc i.succ) +
      ∑ i : Fin ((n : ℕ) / 2), spinJumpRate n β i.castSucc i.succ * f i.succ i.castSucc := by
  apply path_sum_adjacent
  intro u v h₁ h₂
  rw [spinJumpRate_eq_zero_of_nonadjacent n β v u h₁ h₂, zero_mul]

/-- The matrix acts by jumps of the observable away from its current value. -/
theorem spinBackward_eq_increment (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ) (u : SpinLevel n) :
    spinBackward n β f u = ∑ v, spinJumpRate n β v u * (f v - f u) := by
  simp only [spinBackward, spinRate_eq_jump_sub_exit, sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  rw [← sum_mul]
  simp [ite_mul]

/-- The stationary mean of the backward generator is zero. -/
theorem spinBackward_mean_zero (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ) :
    ∑ u, spinProbability n β u * spinBackward n β f u = 0 := by
  simp only [spinBackward, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, spinProbability_stationary, zero_mul, sum_const_zero]

private theorem capacity_jump (n : ℕ+) (β : ℝ) (i : Fin ((n : ℕ) / 2)) :
    spinProbability n β i.castSucc * spinJumpRate n β i.succ i.castSucc = spinEdgeCapacity n β i ∧
    spinProbability n β i.succ * spinJumpRate n β i.castSucc i.succ = spinEdgeCapacity n β i := by
  have hne : i.succ ≠ i.castSucc := Fin.ne_of_gt Fin.castSucc_lt_succ
  constructor
  · simp [spinEdgeCapacity, spinRate_eq_jump_sub_exit, hne]
  · rw [spinEdgeCapacity, spinProbability_detailed_balance, spinRate_eq_jump_sub_exit]
    simp [hne.symm]

/-- Each stationary edge current is bounded by the size times the mass at either endpoint. -/
theorem spinEdgeCapacity_le_endpoints (n : ℕ+) (β : ℝ) (i : Fin ((n : ℕ) / 2)) :
    spinEdgeCapacity n β i ≤ (n : ℝ) * spinProbability n β i.castSucc ∧
      spinEdgeCapacity n β i ≤ (n : ℝ) * spinProbability n β i.succ := by
  have h := capacity_jump n β i
  constructor
  · rw [← h.1, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (spinJumpRate_le_size ..) (spinProbability_pos ..).le
  · rw [← h.2, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (spinJumpRate_le_size ..) (spinProbability_pos ..).le

/-- The edge energy is exactly minus the stationary inner product with the true generator. -/
theorem spinChainEnergy_eq_neg_generator (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ) :
    spinChainEnergy n β f = -(∑ u, spinProbability n β u * f u * spinBackward n β f u) := by
  simp_rw [spinBackward_eq_increment, mul_sum]
  have hs := sum_spinJumps n β (fun u v ↦ spinProbability n β u * f u * (f v - f u))
  have heq (u v : SpinLevel n) : spinProbability n β u * f u *
      (spinJumpRate n β v u * (f v - f u)) = spinJumpRate n β v u *
      (spinProbability n β u * f u * (f v - f u)) := by ring
  simp_rw [heq]
  rw [hs, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have h := capacity_jump n β i
  linear_combination (f i.succ - f i.castSucc) * f i.castSucc * h.1 +
    (f i.castSucc - f i.succ) * f i.succ * h.2

end

end Papers.arxiv_2607_21798

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-! # The one-dimensional spectral lower bound in Corollary D.3 -/

namespace Papers.arxiv_2607_21798

section

open Finset

private theorem spin_total_edge_capacity_le (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    (∑ i : Fin ((n : ℕ) / 2), if u = i.castSucc ∨ u = i.succ then spinEdgeCapacity n β i else 0) ≤
      (2 * n) * spinProbability n β u := by
  let w := spinEdgeCapacity n β
  let p := spinProbability n β
  have split (i : Fin ((n : ℕ) / 2)) : (if u = i.castSucc ∨ u = i.succ then w i else 0) =
      (if u = i.castSucc then w i else 0) + (if u = i.succ then w i else 0) := by
    have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
    by_cases hl : u = i.castSucc <;> by_cases hr : u = i.succ <;> simp_all
  have h₁ : (∑ i : Fin ((n : ℕ) / 2), if u = i.castSucc then w i else 0) ≤ n * p u := by
    by_cases h : ∃ i : Fin ((n : ℕ) / 2), u = i.castSucc
    · obtain ⟨i, rfl⟩ := h
      simpa using (spinEdgeCapacity_le_endpoints n β i).1
    · push Not at h
      simpa only [if_neg (h _), sum_const_zero] using
        (show (0 : ℝ) ≤ n * p u from mul_nonneg (by positivity) (spinProbability_pos ..).le)
  have h₂ : (∑ i : Fin ((n : ℕ) / 2), if u = i.succ then w i else 0) ≤ n * p u := by
    by_cases h : ∃ i : Fin ((n : ℕ) / 2), u = i.succ
    · obtain ⟨i, rfl⟩ := h
      simpa using (spinEdgeCapacity_le_endpoints n β i).2
    · push Not at h
      simpa only [if_neg (h _), sum_const_zero] using
        (show (0 : ℝ) ≤ n * p u from mul_nonneg (by positivity) (spinProbability_pos ..).le)
  change (∑ i : Fin ((n : ℕ) / 2), if u = i.castSucc ∨ u = i.succ then w i else 0) ≤ 2 * n * p u
  simp only [split, sum_add_distrib]
  linarith only [h₁, h₂]

private theorem spin_width_square (n : ℕ+) (β : ℝ) :
    (spinCDFWidth n β 1) ^ 2 = (n : ℝ) * (if β = 2 then Real.sqrt n else 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  unfold spinCDFWidth
  split_ifs with h <;> simp only [one_mul, mul_one]
  · rw [← Real.rpow_mul_natCast hn.le, Real.sqrt_eq_rpow,
      show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hn.ne']
    ring
  · rw [← Real.rpow_mul_natCast hn.le]
    norm_num

/-- The lower bound of Corollary D.3 in variational form, valid even at sizes
where the scalar sector consists only of constants. -/
theorem spinChain_poincare_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (f : SpinLevel n → ℝ),
      c * (if β = 2 then (Real.sqrt n)⁻¹ else 1) * spinChainVariance n β f ≤
        spinChainEnergy n β f := by
  obtain ⟨a, ha, hcut⟩ := spinEdgeCapacity_lower hβ
  refine ⟨a ^ 2 / 4, by positivity, fun n f ↦ ?_⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  let w := spinCDFWidth n β 1
  have hw : 0 < w := by dsimp [w, spinCDFWidth]; positivity
  have hh := path_dirichlet_cheeger (spinProbability n β) (spinEdgeCapacity n β)
    (fun _ ↦ (spinProbability_pos ..).le) (spinProbability_sum n β)
    (fun _ ↦ (spinEdgeCapacity_pos n hβ _).le) (by positivity : 0 ≤ a * (n : ℝ) / w)
    (by positivity : 0 ≤ 2 * (n : ℝ)) (hcut n) (spin_total_edge_capacity_le n β) f
  change (a * (n : ℝ) / w) ^ 2 * spinChainVariance n β f ≤
    2 * (2 * (n : ℝ)) * spinChainEnergy n β f at hh
  have he : (a * (n : ℝ) / w) ^ 2 / (4 * (n : ℝ)) =
      a ^ 2 / 4 * (if β = 2 then (Real.sqrt n)⁻¹ else 1) := by
    rw [div_pow, show w ^ 2 = _ from spin_width_square n β]
    split_ifs <;> field_simp
  rw [← he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hh]

/-- Every nonzero eigenvector at a positive eigenvalue of the negative backward
generator has strictly positive stationary variance. -/
private theorem spin_eigenfunction_centered {n : ℕ+} {β r : ℝ} (hr : 0 < r)
    {f : SpinLevel n → ℝ} (hf : f ≠ 0) (heig : ∀ u, spinBackward n β f u = -r * f u) :
    (∑ u, spinProbability n β u * f u) = 0 ∧ 0 < spinChainVariance n β f := by
  have hm := spinBackward_mean_zero n β f
  have hz : (∑ u, spinProbability n β u * f u) = 0 := by
    simp_rw [heig, mul_left_comm (spinProbability n β _) (-r), ← mul_sum] at hm
    exact (mul_eq_zero.mp hm).resolve_left (neg_ne_zero.mpr hr.ne')
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! hh
    exact hf (funext hh)
  refine ⟨hz, ?_⟩
  unfold spinChainVariance
  simp only [hz, sub_zero]
  exact sum_pos' (fun i _ ↦ mul_nonneg (spinProbability_pos ..).le (sq_nonneg _))
    ⟨u, mem_univ _, mul_pos (spinProbability_pos ..) (sq_pos_of_ne_zero hu)⟩

/-- Corollary D.3 for every positive eigenvalue of the actual negative backward generator. -/
theorem spinBackward_eigenvalue_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (r : ℝ), 0 < r → ∀ f : SpinLevel n → ℝ, f ≠ 0 →
      (∀ u, spinBackward n β f u = -r * f u) →
      c * (if β = 2 then (Real.sqrt n)⁻¹ else 1) ≤ r := by
  obtain ⟨c, hc, hbound⟩ := spinChain_poincare_lower hβ
  refine ⟨c, hc, fun n r hr f hf heig ↦ ?_⟩
  obtain ⟨hz, hvar⟩ := spin_eigenfunction_centered hr hf heig
  have hh := hbound n f
  have he : spinChainEnergy n β f = r * spinChainVariance n β f := by
    rw [spinChainEnergy_eq_neg_generator]
    unfold spinChainVariance
    simp only [hz, sub_zero, heig, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun u _ ↦ by ring
  rw [he] at hh
  exact le_of_mul_le_mul_right hh hvar

end

end Papers.arxiv_2607_21798

end

section

/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-! # The matrix statement of Proposition D.1 -/

namespace Papers.arxiv_2607_21798

section

open Finset

variable {N : ℕ}

/-- The row-sum infinity norm in Proposition D.1. -/
noncomputable def pathGeneratorNorm (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  univ.sup' univ_nonempty fun u ↦ ∑ v, |L u v|

/-- The minimum of the prefix-cut stationary current divided by the smaller cut mass.
The matrix uses the column-source convention, and the path has at least one edge. -/
noncomputable def pathPrefixConductance [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : Fin (N + 1) → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i : Fin N ↦
    p i.castSucc * L i.succ i.castSucc /
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)

private theorem path_energy_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, (p i.castSucc * L i.succ i.castSucc) * (f i.succ - f i.castSucc) ^ 2) =
      -(∑ u, p u * f u * ∑ v, L v u * f v) := by
  have hinc (u) : (∑ v, L v u * f v) = ∑ v, L v u * (f v - f u) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hcol, zero_mul, sub_zero]
  simp_rw [hinc, mul_sum]
  let T (u v) := p u * f u * (L v u * (f v - f u))
  have hed := path_sum_adjacent T (by
    intro u v h₁ h₂
    by_cases he : u = v
    · simp [T, he]
    · simp [T, hband u v he h₁ h₂])
  change _ = -(∑ u, ∑ v, T u v)
  rw [hed, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [T]
  linear_combination f i.succ * (f i.succ - f i.castSucc) * hrev i.castSucc i.succ

private theorem path_degree_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (u : Fin (N + 1)) :
    (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then p i.castSucc * L i.succ i.castSucc else 0) =
      p u * (-L u u) := by
  let T (a b) := if u = a ∧ a ≠ b then p a * L b a else 0
  have hedge := path_sum_adjacent T (by
    intro a b h₁ h₂
    by_cases e : a = b
    · simp [T, e]
    · simp [T, hband a b e h₁ h₂])
  have hrow (a) : (∑ b, T a b) = (if u = a then p a * (-L a a) else 0) := by
    by_cases h : u = a
    · have hsplit (b) : L b a = (if a ≠ b then L b a else 0) + (if a = b then L b a else 0) := by
        by_cases e : a = b <;> simp [e]
      have hsum := sum_congr (s₁ := univ) rfl (fun b _ ↦ hsplit b)
      simp only [sum_add_distrib, hcol, sum_ite_eq, mem_univ, ite_true] at hsum
      have hneg : (∑ b, if a ≠ b then L b a else 0) = -L a a := by linarith only [hsum]
      rw [← hneg, mul_sum]
      simp [T, h, mul_ite]
    · simp [T, h]
  simp only [hrow, sum_ite_eq, mem_univ, ite_true] at hedge
  rw [← sum_add_distrib] at hedge
  rw [hedge]
  apply sum_congr rfl
  intro i _
  have hlr : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
  simp only [T, hrev i.succ i.castSucc]
  by_cases he : u = i.castSucc <;> by_cases he' : u = i.succ <;> simp_all

/-- Weighted Poincaré inequality for arbitrary real observables. -/
theorem pathGenerator_poincare [NeZero N] (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    pathPrefixConductance L p ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * pathGeneratorNorm L * (-(∑ u, p u * f u * ∑ v, L v u * f v)) := by
  let c (i : Fin N) := p i.castSucc * L i.succ i.castSucc
  let t (i : Fin N) := min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)
  let Φ := pathPrefixConductance L p
  let B := pathGeneratorNorm L
  have hc (i : Fin N) : 0 ≤ c i := mul_nonneg (hp _).le (hoff _ _ (ne_of_lt Fin.castSucc_lt_succ))
  have ht (i : Fin N) : 0 < t i := lt_min
    (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
    (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
  have hΦ : 0 ≤ Φ := le_inf' _ _ (fun i _ ↦ div_nonneg (hc i) (ht i).le)
  have hcut (i) : Φ * t i ≤ c i := (le_div_iff₀ (ht i)).mp
    (inf'_le (fun j : Fin N ↦ c j / t j) (mem_univ i))
  have hnormB (u) : -L u u ≤ B := calc
    _ ≤ |L u u| := neg_le_abs _
    _ ≤ ∑ v, |L u v| := single_le_sum (fun v _ ↦ abs_nonneg (L u v)) (mem_univ u)
    _ ≤ _ := le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ u)
  have hB : 0 ≤ B := (sum_nonneg (s := univ) (fun v _ ↦ abs_nonneg (L 0 v))).trans
    (le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ 0))
  have hCheeg := path_dirichlet_cheeger p c (fun u ↦ (hp u).le) hnorm hc hΦ hB hcut
    (fun u ↦ (path_degree_eq hcol hband hrev u).le.trans
      ((mul_le_mul_of_nonneg_left (hnormB u) (hp u).le).trans_eq (mul_comm ..))) f
  have henergy := path_energy_eq hcol hband hrev f
  rw [← henergy]
  exact hCheeg

/-- Proposition D.1 for an actual eigenvalue of an arbitrary reversible birth–death
column generator. Taking the least positive eigenvalue gives the printed spectral-gap bound. -/
theorem pathGenerator_cheeger [NeZero N] (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) {r : ℝ} (hr : 0 < r)
    (heig : Module.End.HasEigenvalue (-L.mulVecLin) r) :
    pathPrefixConductance L p ^ 2 / (2 * pathGeneratorNorm L) ≤ r := by
  let c (i : Fin N) := p i.castSucc * L i.succ i.castSucc
  let t (i : Fin N) := min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)
  let Φ := pathPrefixConductance L p
  let B := pathGeneratorNorm L
  have hc (i : Fin N) : 0 ≤ c i := mul_nonneg (hp _).le (hoff _ _ (ne_of_lt Fin.castSucc_lt_succ))
  have ht (i : Fin N) : 0 < t i := lt_min
    (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
    (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
  have hΦ : 0 ≤ Φ := le_inf' _ _ (fun i _ ↦ div_nonneg (hc i) (ht i).le)
  have hcut (i) : Φ * t i ≤ c i := (le_div_iff₀ (ht i)).mp
    (inf'_le (fun j : Fin N ↦ c j / t j) (mem_univ i))
  have hnormB (u) : -L u u ≤ B := calc
    _ ≤ |L u u| := neg_le_abs _
    _ ≤ ∑ v, |L u v| := single_le_sum (fun v _ ↦ abs_nonneg (L u v)) (mem_univ u)
    _ ≤ _ := le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ u)
  have hB : 0 ≤ B := (sum_nonneg (s := univ) (fun v _ ↦ abs_nonneg (L 0 v))).trans
    (le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ 0))
  rcases hB.eq_or_lt with hb | hb
  · dsimp only [B] at hb
    simp only [← hb, mul_zero, div_zero]
    exact hr.le
  obtain ⟨x, hx, hx₀⟩ := heig.exists_hasEigenvector
  let f (u) := x u / p u
  have hxv (u) : p u * f u = x u := mul_div_cancel₀ _ (hp u).ne'
  have hback (u) : (∑ v, L v u * f v) = -r * f u := by
    have h := congrFun (Module.End.mem_eigenspace_iff.mp hx) u
    change -(∑ v, L u v * x v) = r * x u at h
    have hw (v) : L u v * x v = p u * (L v u * f v) := by
      rw [← hxv v]
      linear_combination -f v * hrev u v
    simp only [hw, ← mul_sum] at h
    rw [← hxv u] at h
    apply mul_left_cancel₀ (hp u).ne'
    linear_combination -h
  have hmean : (∑ u, p u * f u) = 0 := by
    have hzero : (∑ u, p u * ∑ v, L v u * f v) = 0 := by
      have hh (u v) : p u * L v u * f v = (p v * f v) * L u v := by
        linear_combination f v * hrev u v
      simp only [mul_sum, ← mul_assoc, hh]
      rw [sum_comm]
      simp only [← mul_sum, hcol, mul_zero, sum_const_zero]
    simp only [hback, mul_left_comm (p _) (-r), ← mul_sum] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr hr.ne')
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx₀
  have hfu : f u ≠ 0 := div_ne_zero hu (hp u).ne'
  have hV : 0 < ∑ u, p u * (f u) ^ 2 := sum_pos' (fun v _ ↦ mul_nonneg (hp v).le (sq_nonneg _))
    ⟨u, mem_univ _, mul_pos (hp u) (sq_pos_of_ne_zero hfu)⟩
  have hCheeg := path_dirichlet_cheeger p c (fun u ↦ (hp u).le) hnorm hc hΦ hB hcut
    (fun u ↦ (path_degree_eq hcol hband hrev u).le.trans
      ((mul_le_mul_of_nonneg_left (hnormB u) (hp u).le).trans_eq (mul_comm ..))) f
  have henergy := path_energy_eq hcol hband hrev f
  have he : (∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2) = r * ∑ u, p u * (f u) ^ 2 := by
    rw [henergy]
    simp only [hback, ← sum_neg_distrib, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [hmean, sub_zero, he] at hCheeg
  rw [← mul_assoc] at hCheeg
  have h := le_of_mul_le_mul_right hCheeg hV
  exact (div_le_iff₀ (mul_pos two_pos hb)).mpr (h.trans_eq (mul_comm ..))

end

end Papers.arxiv_2607_21798

end

section

namespace Papers.arxiv_2607_21798
open Finset

/-- The path estimate applies to the real part of every nonzero complex
eigenvalue. The mixed imaginary terms cancel between the two real observables. -/
theorem pathGenerator_complex_bound {N : ℕ} [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v)
    (μ : ℂ) (hμ : μ ≠ 0) (x : Fin (N + 1) → ℂ) (hx : x ≠ 0)
    (he : ∀ u, ∑ v, (L u v : ℂ) * x v = μ * x u) :
    pathPrefixConductance L p ^ 2 / (2 * pathGeneratorNorm L) ≤ -μ.re := by
  classical
  let f (u) := x u / (p u : ℂ)
  have hpf (u) : (p u : ℂ) * f u = x u := mul_div_cancel₀ _ (by exact_mod_cast (hp u).ne')
  have hzero : ∑ u, x u = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hμ
    rw [mul_sum]
    simp_rw [← he, sum_comm (f := fun u v ↦ (L u v : ℂ) * x v), ← sum_mul,
      ← Complex.ofReal_sum, hcol, Complex.ofReal_zero, zero_mul, sum_const_zero]
  have center := hzero
  simp_rw [← hpf] at center
  have hR := congrArg Complex.re center
  have hI := congrArg Complex.im center
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hR
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at hI
  have back (u) : ∑ v, (L v u : ℂ) * f v = μ * f u := by
    have ht (v) : (L u v : ℂ) * x v = (p u : ℂ) * ((L v u : ℂ) * f v) := by
      rw [← hpf v, ← mul_assoc, ← mul_assoc, mul_comm (L u v : ℂ), ← Complex.ofReal_mul,
        ← hrev u v, Complex.ofReal_mul]
    have h := he u
    simp only [ht, ← mul_sum] at h
    rw [← hpf u, mul_left_comm] at h
    exact mul_left_cancel₀ (by exact_mod_cast (hp u).ne') h
  have br (u) := congrArg Complex.re (back u)
  have bi (u) := congrArg Complex.im (back u)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at br
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at bi
  let Q := fun (g : Fin (N+1) → ℝ) ↦ ∑ u, p u * g u ^ 2
  have obs := pathGenerator_poincare L p hp hnorm hcol hoff hband hrev
  have r := obs (fun u ↦ (f u).re)
  have i := obs (fun u ↦ (f u).im)
  simp only [hR, sub_zero, br] at r
  simp only [hI, sub_zero, bi] at i
  have energy :
      -(∑ u, p u * (f u).re * (μ.re * (f u).re - μ.im * (f u).im)) +
      -(∑ u, p u * (f u).im * (μ.re * (f u).im + μ.im * (f u).re)) =
      -μ.re * (Q (fun u ↦ (f u).re) + Q (fun u ↦ (f u).im)) := by
    simp only [Q, ← sum_neg_distrib, mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have bound := add_le_add r i
  rw [← mul_add, ← mul_add, energy, ← mul_assoc] at bound
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  have hfu : f u ≠ 0 := div_ne_zero hu (by exact_mod_cast (hp u).ne')
  have hq : 0 < Q (fun v ↦ (f v).re) + Q (fun v ↦ (f v).im) := by
    simp only [Q, ← sum_add_distrib, ← mul_add]
    apply sum_pos' (fun v _ ↦ mul_nonneg (hp v).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine ⟨u, mem_univ _, mul_pos (hp u) ?_⟩
    simpa only [pow_two, Complex.normSq_apply] using Complex.normSq_pos.mpr hfu
  have hB : 0 < pathGeneratorNorm L := by
    by_contra! h
    have hz (a b) : L a b = 0 := by
      apply abs_nonpos_iff.mp
      exact (single_le_sum (fun j _ ↦ abs_nonneg (L a j)) (mem_univ b)).trans
        ((le_sup' (fun z ↦ ∑ j, |L z j|) (mem_univ a)).trans h)
    have hc := he u
    simp only [hz, Complex.ofReal_zero, zero_mul, sum_const_zero] at hc
    exact (mul_ne_zero hμ hu) hc.symm
  exact (div_le_iff₀ (mul_pos two_pos hB)).mpr
    ((le_of_mul_le_mul_right bound hq).trans_eq (mul_comm ..))

end Papers.arxiv_2607_21798

end

section

/-! # Quantitative spectral gap of the complex spin-rate matrix

The row norm is at most four times the system size: there are two incoming
neighbors and the negative diagonal accounts for at most two outgoing jumps.
The prefix conductance estimate then gives the critical and off-critical gaps.
-/

open Finset Papers.arxiv_2607_21798
namespace DaviesPort

private theorem adjacent_sum_le {N : ℕ} (u : Fin (N + 1)) (f : Fin (N + 1) → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ v, f v ≤ B)
    (hzero : ∀ v, v.val ≠ u.val + 1 → u.val ≠ v.val + 1 → f v = 0) : ∑ v, f v ≤ 2 * B := by
  have step (P : Fin (N + 1) → Prop) [DecidablePred P]
      (hq : ∀ j k, P j → P k → j = k) : (∑ v, if P v then f v else 0) ≤ B := by
    by_cases hw : ∃ j, P j
    · obtain ⟨j, hj⟩ := hw
      rw [sum_eq_single j]
      · simpa [hj] using hb j
      · intro b _ hne
        simp [show ¬P b from fun hh ↦ hne (hq b j hh hj)]
      · simp
    · push Not at hw
      simpa [hw] using hB
  have hs (v) : f v = (if v.val = u.val + 1 then f v else 0) +
      (if u.val = v.val + 1 then f v else 0) := by
    split_ifs with h₁ h₂ <;> first | omega | simp_all
  rw [sum_congr rfl (fun v _ ↦ hs v), sum_add_distrib]
  have h₁ := step (fun v ↦ v.val = u.val + 1) (fun j k hj hk ↦ Fin.ext (by omega))
  have h₂ := step (fun v ↦ u.val = v.val + 1) (fun j k hj hk ↦ Fin.ext (by omega))
  linarith

private theorem spinRate_norm_le (n : ℕ+) (β : ℝ) :
    pathGeneratorNorm (Matrix.of (spinRate n β)) ≤ 4 * (n : ℝ) := by
  have hz (u v : SpinLevel n) (h : u.val ≠ v.val + 1) (h' : v.val ≠ u.val + 1) :
      spinJumpRate n β u v = 0 := by simp [spinJumpRate, h, h']
  have hinc (u : SpinLevel n) : (∑ v, spinJumpRate n β u v) ≤ 2 * (n : ℝ) :=
    adjacent_sum_le _ _ _ (by positivity) (fun _ ↦ spinJumpRate_le_size ..) (fun v h h' ↦ hz u v h' h)
  have hdec (u : SpinLevel n) : (∑ v, spinJumpRate n β v u) ≤ 2 * (n : ℝ) :=
    adjacent_sum_le _ _ _ (by positivity) (fun _ ↦ spinJumpRate_le_size ..) (fun v h h' ↦ hz v u h h')
  apply sup'_le
  intro u _
  calc
    ∑ v, |Matrix.of (spinRate n β) u v| ≤ ∑ v, (spinJumpRate n β u v +
        if u = v then ∑ w, spinJumpRate n β w u else 0) := by
      apply sum_le_sum
      intro v _
      by_cases huv : u = v
      · subst v
        have h := abs_sub (spinJumpRate n β u u) (∑ w, spinJumpRate n β w u)
        simpa [spinRate, abs_of_nonneg (spinJumpRate_nonneg ..),
          abs_of_nonneg (sum_nonneg (fun w _ ↦ spinJumpRate_nonneg n β w u))] using h
      · simp [spinRate, huv, abs_of_nonneg (spinJumpRate_nonneg ..)]
    _ ≤ _ := by simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]; linarith [hinc u, hdec u]

/-- Every nonzero complex eigenvalue of the true finite birth-death rate
matrix obeys the paper's D.3 bound, uniformly in the system size. -/
theorem spinRate_complex_eigenvalue_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (μ : ℂ), μ ≠ 0 → ∀ x : SpinLevel n → ℂ, x ≠ 0 →
    (∀ u, ∑ v, (spinRate n β u v : ℂ) * x v = μ * x u) →
      c * (if β = 2 then (Real.sqrt n)⁻¹ else 1) ≤ -μ.re := by
  obtain ⟨a, ha, hcut⟩ := spinEdgeCapacity_lower hβ
  refine ⟨a ^ 2 / 8, by positivity, fun n μ hμ x hx he ↦ ?_⟩
  by_cases hn : (n : ℕ) / 2 = 0
  · have hz (v u : SpinLevel n) : spinJumpRate n β v u = 0 := by
      have huv := u.isLt
      have hvu := v.isLt
      simp [spinJumpRate, show u.val ≠ v.val + 1 by omega, show v.val ≠ u.val + 1 by omega]
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    have h := he u
    simp [spinRate, hz] at h
    exact (h.elim hμ hu).elim
  let : NeZero ((n : ℕ) / 2) := ⟨hn⟩
  let L := Matrix.of (spinRate n β)
  let p := spinProbability n β
  have hp : ∀ u, 0 < p u := fun _ ↦ spinProbability_pos ..
  have hΦ : a * n / spinCDFWidth n β 1 ≤ pathPrefixConductance L p := by
    apply le_inf'
    intro i _
    have ht : 0 < min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := lt_min
      (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
      (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
    exact (le_div_iff₀ ht).mpr (hcut n i)
  have hl := pathGenerator_complex_bound L p hp (spinProbability_sum ..) (spinRate_column_sum n β)
    (fun u v h ↦ by simp [L, spinRate, h.symm, spinJumpRate_nonneg])
    (fun u v h h₁ h₂ ↦ by simp [L, spinRate, spinJumpRate, h.symm, h₁, h₂])
    (spinProbability_detailed_balance n β) μ hμ x hx he
  have hnorm : 0 < pathGeneratorNorm L := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    by_contra! h
    have hz (i j) : L i j = 0 := abs_nonpos_iff.mp <|
      (single_le_sum (fun v _ ↦ abs_nonneg (L i v)) (mem_univ j)).trans
        ((le_sup' (fun z ↦ ∑ v, |L z v|) (mem_univ i)).trans h)
    have he' : ∑ v, (L u v : ℂ) * x v = μ * x u := he u
    simp [hz] at he'
    exact he'.elim hμ hu
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hw : 0 < spinCDFWidth n β 1 := by unfold spinCDFWidth; positivity
  have hsq := pow_le_pow_left₀ (show 0 ≤ a * (n : ℝ) / spinCDFWidth n β 1 by positivity) hΦ 2
  have hbd : (a * n / spinCDFWidth n β 1) ^ 2 / (8 * (n : ℝ)) ≤ -μ.re := by
    apply le_trans _ hl
    exact div_le_div₀ (sq_nonneg _) hsq (mul_pos two_pos hnorm)
      (by linarith [spinRate_norm_le n β] : 2 * pathGeneratorNorm L ≤ 8 * (n : ℝ))
  have hs : (spinCDFWidth n β 1) ^ 2 = (n : ℝ) * (if β = 2 then Real.sqrt n else 1) := by
    unfold spinCDFWidth
    split_ifs <;> simp only [one_mul, mul_one]
    · rw [← Real.rpow_mul_natCast hnpos.le, Real.sqrt_eq_rpow,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hnpos.ne']
      ring
    · rw [← Real.rpow_mul_natCast hnpos.le]
      norm_num
  convert hbd using 1
  rw [div_pow, hs]
  split_ifs <;> field_simp

end DaviesPort

end

section

/-! # Corollary D.3 from the physical transition-rate identification

The input is the entrywise identification of the trace-defined matrix Lcg
with the birth-death coefficients (the content of Proposition 3.10).
-/

namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798

/-- The integer grid and the published finite set of real spins are in bijection. -/
noncomputable def spinLabelEquiv (n : ℕ+) : SpinLevel n ≃ spins n := by
  classical
  let e (u : SpinLevel n) : spins n := ⟨gridSpin n u,
    Finset.mem_image.mpr ⟨u.val, Finset.mem_range.mpr u.isLt, (gridSpin_eq n u).symm⟩⟩
  apply Equiv.ofBijective e
  constructor
  · intro i j h
    have he := congrArg Subtype.val h
    change gridSpin n i = gridSpin n j at he
    simp only [gridSpin_eq, sub_right_inj] at he
    apply Fin.ext
    exact_mod_cast he
  · intro s
    obtain ⟨k, hk, hks⟩ := Finset.mem_image.mp s.property
    refine ⟨⟨k, Finset.mem_range.mp hk⟩, Subtype.ext ?_⟩
    change gridSpin _ _ = _
    exact (gridSpin_eq _ _).trans hks

@[simp] theorem spinLabelEquiv_apply (n : ℕ+) (u : SpinLevel n) :
    (spinLabelEquiv n u : ℝ) = gridSpin n u := rfl

/-- A lower bound on all the nonzero eigenmodes of the complex rate matrix
gives the platform extended-real gap, including the one-spin-label case. -/
theorem physical_matGap_of_rates (β : ℝ) (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+),
      (∀ u v : SpinLevel n, Lcg β n (gridSpin n u) (gridSpin n v) = (spinRate n β u v : ℂ)) →
      ((c * (if β = 2 then (Real.sqrt (n : ℝ))⁻¹ else 1) : ℝ) : EReal) ≤ matGap (LcgMat β n) := by
  obtain ⟨c, hc, h⟩ := spinRate_complex_eigenvalue_lower hβ
  refine ⟨c, hc, fun n hL ↦ ?_⟩
  apply le_sInf
  rintro _ ⟨μ, ⟨⟨x, _, hx, he⟩, hμ⟩, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  let e := spinLabelEquiv n
  apply h n μ hμ (x ∘ e)
  · intro hz
    apply hx
    ext i
    obtain ⟨u, rfl⟩ := e.surjective i
    exact congrFun hz u
  · intro u
    have h' := congrFun he (e u)
    change (∑ v : spins n, Lcg β n (e u) v * x v) = μ * x (e u) at h'
    rw [← Equiv.sum_comp e (fun v ↦ Lcg β n (e u) v * x v)] at h'
    simpa only [e, spinLabelEquiv_apply, hL, Function.comp_apply] using h'

/-- The precise off-critical and critical inequalities in the public target.
The explicit-rate premise is independent of the spectral-gap estimate. -/
theorem corollary_D_3_of_rates
    (hL : ∀ (β : ℝ), 0 ≤ β → ∀ (n : ℕ+) (u v : SpinLevel n),
      Lcg β n (gridSpin n u) (gridSpin n v) = (spinRate n β u v : ℂ)) :
    (∀ β : ℝ, 0 ≤ β → β ≠ 2 → ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (c : EReal) ≤ matGap (LcgMat β n)) ∧
    (∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ((c * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : EReal) ≤ matGap (LcgMat 2 n)) := by
  constructor
  · intro β hβ hne
    obtain ⟨c, hc, h⟩ := physical_matGap_of_rates β hβ
    refine ⟨c, hc, fun n hn ↦ ?_⟩
    have hbound := h ⟨n, hn⟩ (hL β hβ _)
    rw [if_neg hne, mul_one] at hbound
    exact hbound
  · obtain ⟨c, hc, h⟩ := physical_matGap_of_rates 2 (by norm_num)
    refine ⟨c, hc, fun n hn ↦ ?_⟩
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
    have hbound := h ⟨n, hn⟩ (hL 2 (by norm_num) _)
    rw [if_pos (rfl : (2 : ℝ) = 2)] at hbound
    exact hbound

end DaviesPort

end

section

/-! # The corrected rates of Proposition 3.10 in spin-grid coordinates -/

namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798

noncomputable def upRate (β n s : ℝ) : ℝ :=
  metropolis β (-(2 * s + 2) / n) * ((2 * s + 3) / (2 * s + 1)) * ((n - 2 * s) / 4)

noncomputable def downRate (β n s : ℝ) : ℝ :=
  metropolis β (2 * s / n) * ((2 * s - 1) / (2 * s + 1)) * ((n + 2 * s + 2) / 4)

/-- The two formulas for the jump rates in terms of real spins, before adding
the column-sum correction on the diagonal. -/
theorem spinJumpRate_eq (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinJumpRate n β v u =
      (if gridSpin n v = gridSpin n u + 1 then upRate β n (gridSpin n u) else 0) +
      (if gridSpin n v = gridSpin n u - 1 then downRate β n (gridSpin n u) else 0) := by
  have hcast : 2 * (u : ℝ) + twiceSectorSpin n u = (n : ℝ) := by
    exact_mod_cast twiceSectorSpin_add n u
  have hup : gridSpin n v = gridSpin n u + 1 ↔ u.val = v.val + 1 := by
    simp only [gridSpin_eq]
    constructor
    · intro h
      exact_mod_cast (show (u : ℝ) = v + 1 by linarith)
    · intro h
      have h' : (u : ℝ) = v + 1 := by exact_mod_cast h
      linarith
  have hdown : gridSpin n v = gridSpin n u - 1 ↔ v.val = u.val + 1 := by
    simp only [gridSpin_eq]
    constructor
    · intro h
      exact_mod_cast (show (v : ℝ) = u + 1 by linarith)
    · intro h
      have h' : (v : ℝ) = u + 1 := by exact_mod_cast h
      linarith
  have hj : 2 * gridSpin n u = twiceSectorSpin n u := by unfold gridSpin; ring
  have fac : ∀ x, spinAcceptance β x = metropolis β x := by simp [spinAcceptance, metropolis]
  unfold spinJumpRate
  change (if _ then _ else if _ then _ else _) *
    spinAcceptance β (workingEnergy n (gridSpin n v) - workingEnergy n (gridSpin n u)) = _
  by_cases ha : u.val = v.val + 1
  · have hb : v.val ≠ u.val + 1 := by omega
    have hE : workingEnergy n (gridSpin n v) - workingEnergy n (gridSpin n u) =
        -(2 * gridSpin n u + 2) / n := by rw [hup.mpr ha]; unfold workingEnergy; ring
    rw [if_pos ha, if_pos (hup.mpr ha), if_neg (mt hdown.mp hb), add_zero, hE, fac, mul_comm]
    unfold upRate spinUpProposal
    rw [mul_assoc, hj]
    congr 1
    rw [show ((n : ℝ) - twiceSectorSpin n u) / 4 = u / 2 by linarith]
    ring
  · by_cases hb : v.val = u.val + 1
    · have hE : workingEnergy n (gridSpin n v) - workingEnergy n (gridSpin n u) =
          2 * gridSpin n u / n := by rw [hdown.mpr hb]; unfold workingEnergy; ring
      rw [if_neg ha, if_pos hb, if_neg (mt hup.mp ha), if_pos (hdown.mpr hb), zero_add,
        hE, fac, mul_comm]
      unfold downRate spinDownProposal
      rw [mul_assoc, hj]
      congr 1
      rw [show ((n : ℝ) + twiceSectorSpin n u + 2) / 4 =
        ((u : ℝ) + twiceSectorSpin n u + 1) / 2 by linarith]
      ring
    · simp [ha, hb, mt hup.mp ha, mt hdown.mp hb]

/-- Sum of outgoing rates, with explicit boundary tests for both parities. -/
theorem sum_spinJumpRate (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    ∑ v, spinJumpRate n β v u =
      (if gridSpin n u + 1 ∈ spins n then upRate β n (gridSpin n u) else 0) +
      (if gridSpin n u - 1 ∈ spins n then downRate β n (gridSpin n u) else 0) := by
  classical
  simp_rw [spinJumpRate_eq]
  rw [← sum_spins_eq n (fun t ↦ (if t = gridSpin n u + 1 then upRate β n (gridSpin n u) else 0) +
    (if t = gridSpin n u - 1 then downRate β n (gridSpin n u) else 0)), Finset.sum_add_distrib]
  simp

/-- An entrywise version of Proposition 3.10 suffices for the exact hypothesis
of the complex matrix comparison. The diagonal incorporates only valid jumps. -/
theorem physical_rate_of_3_10 (β : ℝ) (n : ℕ+) (v u : SpinLevel n)
    (h : let s := gridSpin n v
         let t := gridSpin n u
         (s = t + 1 → Lcg β n s t = (upRate β n t : ℂ)) ∧
         (s = t - 1 → Lcg β n s t = (downRate β n t : ℂ)) ∧
         (s = t → Lcg β n s t =
           -((if t + 1 ∈ spins n then upRate β n t else 0 : ℝ) : ℂ) -
             ((if t - 1 ∈ spins n then downRate β n t else 0 : ℝ) : ℂ)) ∧
         (s ≠ t + 1 → s ≠ t - 1 → s ≠ t → Lcg β n s t = 0)) :
    Lcg β n (gridSpin n v) (gridSpin n u) = (spinRate n β v u : ℂ) := by
  rcases h with ⟨hup, hdown, hdiag, hoff⟩
  unfold spinRate
  rw [spinJumpRate_eq, sum_spinJumpRate]
  by_cases he : v = u
  · subst v
    have h₁ : gridSpin n u ≠ gridSpin n u + 1 := by linarith
    have h₂ : gridSpin n u ≠ gridSpin n u - 1 := by linarith
    rw [hdiag rfl, if_neg h₁, if_neg h₂, if_pos rfl]
    push_cast
    ring
  · have hne : gridSpin n v ≠ gridSpin n u := fun h ↦ he
      ((spinLabelEquiv n).injective (Subtype.ext h))
    rw [if_neg he, sub_zero]
    by_cases a : gridSpin n v = gridSpin n u + 1
    · have b : gridSpin n v ≠ gridSpin n u - 1 := by linarith
      rw [hup a, if_pos a, if_neg b, add_zero]
    · by_cases b : gridSpin n v = gridSpin n u - 1
      · rw [hdown b, if_neg a, if_pos b, zero_add]
      · rw [hoff a b hne, if_neg a, if_neg b, zero_add, Complex.ofReal_zero]

/-- Corollary D.3 from the *published* corrected Proposition 3.10, including the
boundary convention and both temperature clauses. -/
theorem corollary_D_3_of_3_10
    (h310 : ∀ (β : ℝ), 0 ≤ β → ∀ (n : ℕ), 1 ≤ n → ∀ (s s' : ℝ),
    s ∈ spins n → s' ∈ spins n →
    let up : ℝ → ℝ := fun t =>
      metropolis β (-(2 * t + 2) / n) * ((2 * t + 3) / (2 * t + 1)) * ((n - 2 * t) / 4)
    let down : ℝ → ℝ := fun t =>
      metropolis β (2 * t / n) * ((2 * t - 1) / (2 * t + 1)) * ((n + 2 * t + 2) / 4)
    (s = s' + 1 → Lcg β n s s' = (up s' : ℂ)) ∧
    (s = s' - 1 → Lcg β n s s' = (down s' : ℂ)) ∧
    (s = s' → Lcg β n s s' =
      -(((if s' + 1 ∈ spins n then up s' else 0 : ℝ) : ℂ)) -
        (((if s' - 1 ∈ spins n then down s' else 0 : ℝ) : ℂ))) ∧
    (s ≠ s' + 1 → s ≠ s' - 1 → s ≠ s' → Lcg β n s s' = 0)) :
    (∀ β : ℝ, 0 ≤ β → β ≠ 2 → ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (c : EReal) ≤ matGap (LcgMat β n)) ∧
    (∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ((c * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : EReal) ≤ matGap (LcgMat 2 n)) := by
  apply corollary_D_3_of_rates
  intro β hβ n v u
  apply physical_rate_of_3_10
  exact h310 β hβ n n.property _ _ (spinLabelEquiv n v).property (spinLabelEquiv n u).property

end DaviesPort

end

open DaviesMFHeis

theorem solution :
    (∀ β : ℝ, 0 ≤ β → β ≠ 2 → ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (c : EReal) ≤ matGap (LcgMat β n)) ∧
    (∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ((c * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : EReal) ≤ matGap (LcgMat 2 n)) := DaviesPort.corollary_D_3_of_3_10 DaviesMFHeis.proposition_3_10
