-- Prove2me | solution 1 for DaviesMFHeis.lemma_F_17
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:08:45.636888+00:00
-- url     : https://prove2.me/submissions/1b3b81b5-b5a7-4492-a8cf-399f12feefdc

/- Adapted from the Apache-2.0 Formal Papers proof of the Gibbs spin-tail estimate. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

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

/-!
# Hermitian $\mathfrak{sl}_2$ $*$-Representations, Casimir Sectors, and Ladder Isometries

This module develops the general theory of Hermitian $\mathfrak{sl}_2$ $*$-representations on
complex inner product spaces, their quadratic Casimir operator, simultaneous orthogonal sector
decompositions, normalized ladder isometries, and finite-dimensional spectral branching:

1. **Hermitian $\mathfrak{sl}_2$ $*$-representations (`Sl2StarRep.IsSl2StarRep`)**:
   equivalence with `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm` under Hermiticity of `Sz` and adjointness
   of `Sp` and `Sm`, normal- and anti-normal-ordered identities for `Sl2StarRep.casimirOp`,
   symmetry, commutation with all generators, and positive semidefiniteness.
2. **Joint Casimir and magnetic sectors (`Sl2StarRep.sector`, `Sl2StarRep.casimirSector`)**:
   normalized raising/lowering ladder maps `Sl2StarRep.stepRaiseIsometry`,
   `Sl2StarRep.raiseToTopIsometry`, and `Sl2StarRep.ladderIsometry`, together with $M$-independence
   of matrix elements and restricted traces for operators commuting with `Sz, Sp, Sm`.
3. **Finite-dimensional spectral decomposition and rank-nullity branching**:
   vanishing of invalid `(twoS, twoM)` sectors, pairwise orthogonality of sectors, exhaustion of
   `V` and `casimirSector twoS` by valid sectors, multiplicity formula
   `dim (casimirSector twoS) = (twoS + 1) * dim (sector twoS twoS)`, and the highest-weight
   rank-nullity identity `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`.
4. **Spin-$1/2$ Pauli witness (`Sl2StarRep.isSl2StarRep_spinHalf`)**:
   concrete realization on `EuclideanSpace ℂ (Fin 2)` verifying `finrank (sector ... 1 1) = 1`,
   `finrank (sector ... 1 (-1)) = 1`, and `sector ... 0 0 = ⊥`.

## Main declarations

* `Sl2StarRep.IsSl2StarRep`, `Sl2StarRep.casimirOp`: Hermitian $\mathfrak{sl}_2$ $*$-representation
  predicate and quadratic Casimir operator `Sz² + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`.
* `Sl2StarRep.IsSl2StarRep.toIsSl2Triple`, `Sl2StarRep.IsSl2StarRep.ofIsSl2Triple`:
  bridge to Mathlib's `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`.
* `Sl2StarRep.IsSl2StarRep.casimirOp_isSymmetric`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sz`,
  `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sp`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sm`,
  `Sl2StarRep.IsSl2StarRep.inner_casimirOp_nonneg`: symmetry, centrality, and positivity of
  `casimirOp`.
* `Sl2StarRep.casimirEigenvalue`, `Sl2StarRep.szEigenvalue`, `Sl2StarRep.sector`,
  `Sl2StarRep.casimirSector`, `Sl2StarRep.raiseCoeff`: eigenvalues, joint sectors, and ladder
  normalization constants.
* `Sl2StarRep.IsSl2StarRep.stepRaiseIsometry`, `Sl2StarRep.IsSl2StarRep.raiseToTopIsometry`,
  `Sl2StarRep.IsSl2StarRep.ladderIsometry`: unitary ladder equivalences between `(twoS, twoM)`
  sectors.
* `Sl2StarRep.IsSl2StarRep.ladderIsometry_comm_of_comm`,
  `Sl2StarRep.IsSl2StarRep.inner_ladderIsometry_of_comm`,
  `Sl2StarRep.IsSl2StarRep.trace_restrict_sector_eq_of_comm`:
  spin-$0$ Wigner–Eckart commutation and $M$-independence of inner products and sector traces.
* `Sl2StarRep.IsSl2StarRep.orthogonalFamily_sector`,
  `Sl2StarRep.IsSl2StarRep.sector_eq_bot_of_not_valid`,
  `Sl2StarRep.IsSl2StarRep.iSup_sector_eq_top`,
  `Sl2StarRep.IsSl2StarRep.casimirSector_eq_iSup_sector`,
  `Sl2StarRep.IsSl2StarRep.finrank_casimirSector_eq`,
  `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`:
  finite-dimensional spectral decomposition and rank-nullity branching.
* `Sl2StarRep.spinHalfSz`, `Sl2StarRep.spinHalfSp`, `Sl2StarRep.spinHalfSm`,
  `Sl2StarRep.isSl2StarRep_spinHalf`: explicit spin-$1/2$ Pauli realization on
  `EuclideanSpace ℂ (Fin 2)`.
-/

section

open scoped ComplexConjugate InnerProductSpace

namespace Sl2StarRep

section StarRepAndCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A Hermitian $\mathfrak{sl}_2$ $*$-representation on a complex inner product space `V`. -/
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm

/-- The quadratic Casimir operator `Sz ^ 2 + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`. -/
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)

/-- Definitional unfolding of `Sl2StarRep.casimirOp`. -/
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl

/-- Pointwise evaluation of `Sl2StarRep.casimirOp`. -/
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]

namespace IsSl2StarRep

variable {Sz Sp Sm : V →ₗ[ℂ] V}

/-- The lowering operator is adjoint to the raising operator: `⟪Sm x, y⟫ = ⟪x, Sp y⟫`. -/
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _

/-- Any `IsSl2StarRep` with `Sz ≠ 0` induces `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`. -/
theorem toIsSl2Triple (h : IsSl2StarRep Sz Sp Sm) (hsz : Sz ≠ 0) :
    IsSl2Triple ((2 : ℂ) • Sz) Sp Sm where
  h_ne_zero h0 := hsz <| LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h0 v
    simp only [LinearMap.smul_apply, LinearMap.zero_apply] at hv
    exact (smul_eq_zero.mp hv).resolve_left (two_ne_zero' ℂ)
  lie_e_f := by
    rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    exact h.comm_sp_sm
  lie_h_e_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul]
    calc (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v)
        = (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • Sp v := by rw [hv]
      _ = (2 • Sp) v := by rw [two_smul, two_smul, LinearMap.add_apply]
  lie_h_f_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sm v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply]
    calc (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v)
        = (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • (-Sm v) := by rw [hv]
      _ = (-(2 • Sm)) v := by
          rw [LinearMap.neg_apply, two_smul, two_smul, LinearMap.add_apply]
          abel

/-- Conversely, an `IsSl2Triple` for `((2 : ℂ) • Sz, Sp, Sm)` with Hermitian generators
yields an `IsSl2StarRep`. -/
theorem ofIsSl2Triple (ht : IsSl2Triple ((2 : ℂ) • Sz) Sp Sm)
    (hsz : Sz.IsSymmetric) (hadj : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ) :
    IsSl2StarRep Sz Sp Sm where
  sz_isSymmetric := hsz
  sp_adjoint_sm := hadj
  comm_sp_sm := by
    have he := ht.lie_e_f
    rwa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp] at he
  comm_sz_sp := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_e_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul] at hv
    have h2 : (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) = (2 : ℂ) • Sp v := by
      calc (2 : ℂ) • (Sz (Sp v) - Sp (Sz v))
          = (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v) := smul_sub _ _ _
        _ = (2 • Sp) v := hv
        _ = (2 : ℂ) • Sp v := by rw [two_smul, two_smul, LinearMap.add_apply]
    calc (Sz ∘ₗ Sp - Sp ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sp v) - Sp (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sp v) - Sp (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sp v) := by rw [h2]
      _ = Sp v := by rw [smul_smul]; norm_num
  comm_sz_sm := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_f_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply] at hv
    have h2 : (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) = (2 : ℂ) • (-Sm v) := by
      calc (2 : ℂ) • (Sz (Sm v) - Sm (Sz v))
          = (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v) := smul_sub _ _ _
        _ = -(2 • Sm) v := hv
        _ = (2 : ℂ) • (-Sm v) := by
            rw [two_smul, two_smul, LinearMap.add_apply]
            abel
    calc (Sz ∘ₗ Sm - Sm ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sm v) - Sm (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sm v) - Sm (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (-Sm v)) := by rw [h2]
      _ = (-Sm) v := by rw [smul_smul]; norm_num

/-- Normal-ordered Casimir identity: `S² = Sz² + Sz + Sm ∘ₗ Sp`. -/
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module

/-- Anti-normal-ordered Casimir identity: `S² = Sz² - Sz + Sp ∘ₗ Sm`. -/
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module

/-- The Casimir operator of an `IsSl2StarRep` is symmetric (Hermitian). -/
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]

/-- `casimirOp` commutes with `Sz`. -/
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]

/-- `casimirOp` commutes with `Sp`. -/
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module

/-- `casimirOp` commutes with `Sm`. -/
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module

/-- The Casimir operator is positive semidefinite: `0 ≤ Re ⟪x, casimirOp x⟫`. -/
theorem inner_casimirOp_nonneg (h : IsSl2StarRep Sz Sp Sm) (x : V) :
    0 ≤ (⟪x, casimirOp Sz Sp Sm x⟫_ℂ).re := by
  have h1 : ⟪x, Sz (Sz x)⟫_ℂ = ((‖Sz x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sz_isSymmetric x (Sz x), inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪x, Sp (Sm x)⟫_ℂ = ((‖Sm x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sm_adjoint_sp x (Sm x), inner_self_eq_norm_sq_to_K]; simp
  have h3 : ⟪x, Sm (Sp x)⟫_ℂ = ((‖Sp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sp_adjoint_sm x (Sp x), inner_self_eq_norm_sq_to_K]; simp
  rw [casimirOp_apply, inner_add_right, inner_smul_right, inner_add_right, h1, h2, h3]
  have hcast : (((‖Sz x‖ ^ 2 : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (((‖Sm x‖ ^ 2 : ℝ) : ℂ) + ((‖Sp x‖ ^ 2 : ℝ) : ℂ))) =
      ((‖Sz x‖ ^ 2 + (1 / 2 : ℝ) * (‖Sm x‖ ^ 2 + ‖Sp x‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  positivity

end IsSl2StarRep

end StarRepAndCasimir

section SectorAndLadder

/-- The quadratic Casimir eigenvalue `(twoS / 2) * (twoS / 2 + 1)` for `twoS = 2s`. -/
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)

/-- Definitional unfolding of `Sl2StarRep.casimirEigenvalue`. -/
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl

/-- `casimirEigenvalue` is injective on `ℕ`. -/
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))

/-- The spin-projection eigenvalue `m = twoM / 2` for `twoM = 2m`. -/
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2

/-- Definitional unfolding of `Sl2StarRep.szEigenvalue`. -/
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl

/-- `szEigenvalue` is injective on `ℤ`. -/
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast

/-- The joint `(twoS, twoM)` eigenspace of `casimirOp Sz Sp Sm` and `Sz`. -/
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)

/-- Definitional unfolding of `Sl2StarRep.sector`. -/
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl

/-- Membership characterization for `Sl2StarRep.sector`. -/
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]

/-- The total-spin Casimir eigenspace for `twoS = 2s`. -/
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)

/-- Definitional unfolding of `Sl2StarRep.casimirSector`. -/
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl

/-- Membership characterization for `Sl2StarRep.casimirSector`. -/
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]

/-- Squared ladder normalization `(s - m)(s + m + 1) = (2s - 2m)(2s + 2m + 2) / 4`. -/
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4

/-- Definitional unfolding of `Sl2StarRep.raiseCoeff`. -/
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl

/-- Positivity of `raiseCoeff` for `-(twoS : ℤ) ≤ twoM < twoS`. -/
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity

namespace IsSl2StarRep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}

private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

/-- `Sp` maps `sector twoS twoM` into `sector twoS (twoM + 2)`. -/
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- `Sm` maps `sector twoS twoM` into `sector twoS (twoM - 2)`. -/
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- Action of `Sm ∘ Sp` on `sector twoS twoM`. -/
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module

/-- Action of `Sp ∘ Sm` on `sector twoS twoM`. -/
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module

/-- Squared norm identity `‖Sp v‖² = raiseCoeff twoS twoM * ‖v‖²` on `sector twoS twoM`. -/
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp

/-- Highest-weight characterization: `v ∈ sector twoS twoS ↔ Sp v = 0 ∧ (2 • Sz) v = twoS • v`. -/
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module

/-- Single-step normalized raising isometry `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS (twoM + 2)`. -/
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }

/-- Evaluation of `stepRaiseIsometry` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl

/-- Evaluation of `stepRaiseIsometry.symm` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl

private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _

private theorem coe_sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) (v : sector Sz Sp Sm twoS m₁) :
    (sectorCast (Sz := Sz) (Sp := Sp) (Sm := Sm) hm v : V) = (v : V) := by
  subst hm
  rfl

private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))

/-- Canonical normalized iterated raising isometry from `sector twoS twoM` to `sector twoS twoS`. -/
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)

/-- Canonical ladder linear isometry equivalence `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS twoM'`. -/
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm

/-- `ladderIsometry` from `twoM` to itself is the identity map. -/
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]

private theorem raiseToTopIsometry_step (h : IsSl2StarRep Sz Sp Sm) (d : ℕ) (p : ℤ)
    (hlo : -(d : ℤ) ≤ p) (hhi : p + 2 ≤ d) (hp : Even ((d : ℤ) - p))
    (hp' : Even ((d : ℤ) - (p + 2))) (w : sector Sz Sp Sm d p) :
    h.raiseToTopIsometry d p hlo (by omega) hp w =
      h.raiseToTopIsometry d (p + 2) (by omega) hhi hp'
        (h.stepRaiseIsometry d p hlo (by omega) w) := by
  let k := ((d : ℤ) - (p + 2)).toNat / 2
  have hk : ((d : ℤ) - p).toNat / 2 = k + 1 := by dsimp [k]; omega
  apply Subtype.ext
  simp only [raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
  change (iterateRaiseIsometry h d p (((d : ℤ) - p).toNat / 2) _ _ w : V) =
    (iterateRaiseIsometry h d (p + 2) k _ _ (h.stepRaiseIsometry d p _ _ w) : V)
  have htransport {k₁ k₂ : ℕ} (hk' : k₁ = k₂)
      (hb : p + 2 * (k₁ : ℤ) ≤ d) :
      (iterateRaiseIsometry h d p k₁ hlo hb w : V) =
        (iterateRaiseIsometry h d p k₂ hlo (by omega) w : V) := by
    subst k₂
    rfl
  rw [htransport hk]
  simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]

/-- Lowering a normalized ladder vector one weight step from the top-sector identification.
The input can have the top weight, and the output can have the bottom weight. -/
theorem coe_ladderIsometry_top_sub_two_apply (h : IsSl2StarRep Sz Sp Sm) (d : ℕ) (m : ℤ)
    (hlo : -(d : ℤ) < m) (hhi : m ≤ d) (hpar : Even ((d : ℤ) - m))
    (v : sector Sz Sp Sm d d) :
    (h.ladderIsometry d d (m - 2) (by omega) le_rfl (by simp)
      (by obtain ⟨r, hr⟩ := hpar; omega) (by omega)
      (by obtain ⟨r, hr⟩ := hpar; exact ⟨r + 1, by omega⟩) v : V) =
      (((Real.sqrt (raiseCoeff d (m - 2)))⁻¹ : ℝ) : ℂ) •
        Sm (h.ladderIsometry d d m (by omega) le_rfl (by simp) hlo.le hhi hpar v : V) := by
  obtain ⟨p, rfl⟩ : ∃ p : ℤ, m = p + 2 := ⟨m - 2, by omega⟩
  have hl : -(d : ℤ) ≤ p := by obtain ⟨r, hr⟩ := hpar; omega
  have hp : Even ((d : ℤ) - p) := by obtain ⟨r, hr⟩ := hpar; exact ⟨r + 1, by omega⟩
  let x := h.ladderIsometry d d p (by omega) le_rfl (by simp) hl (by omega) hp v
  let y := h.ladderIsometry d d (p + 2) (by omega) le_rfl (by simp) hlo.le hhi hpar v
  have hstep : h.stepRaiseIsometry d p hl (by omega) x = y := by
    apply (h.raiseToTopIsometry d (p + 2) hlo.le hhi hpar).injective
    rw [← h.raiseToTopIsometry_step d p hl hhi hp hpar x]
    simp [x, y, ladderIsometry]
  have hx : x = (h.stepRaiseIsometry d p hl (by omega)).symm y := by
    rw [← hstep, LinearIsometryEquiv.symm_apply_apply]
  have hcast (q : ℤ) (hq : q = p) (hlq : -(d : ℤ) ≤ q) (hhq : q ≤ d)
      (hpq : Even ((d : ℤ) - q)) :
      (h.ladderIsometry d d q (by omega) le_rfl (by simp) hlq hhq hpq v : V) = (x : V) := by
    subst q
    rfl
  rw [hcast (p + 2 - 2) (by omega), hx, coe_stepRaiseIsometry_symm_apply, add_sub_cancel_right]

section InvariantOperator

variable {E : V →ₗ[ℂ] V}

/-- An operator commuting with `Sz, Sp, Sm` commutes with `casimirOp Sz Sp Sm`. -/
theorem comm_casimirOp_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) :
    E ∘ₗ casimirOp Sz Sp Sm = casimirOp Sz Sp Sm ∘ₗ E := by
  ext v
  have hz := LinearMap.congr_fun hEz v
  have hzz := LinearMap.congr_fun hEz (Sz v)
  have hp := LinearMap.congr_fun hEp (Sm v)
  have hm := LinearMap.congr_fun hEm (Sp v)
  have hp' := LinearMap.congr_fun hEp v
  have hm' := LinearMap.congr_fun hEm v
  simp only [LinearMap.comp_apply] at hz hzz hp hm hp' hm' ⊢
  simp only [casimirOp_apply, map_add, map_smul, hzz, hz, hp, hm, hp', hm']

/-- An operator commuting with `Sz, Sp, Sm` preserves every `(twoS, twoM)` sector. -/
theorem mem_sector_map_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : E v ∈ sector Sz Sp Sm twoS twoM := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun (comm_casimirOp_of_comm hEz hEp hEm) v
  have hz := LinearMap.congr_fun hEz v
  simp only [LinearMap.comp_apply] at hc hz
  exact mem_sector_iff.mpr ⟨by rw [← hc, hcas, map_smul], by rw [← hz, hsz, map_smul]⟩

private theorem iterateRaiseIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    (twoS : ℕ) (twoM : ℤ) (k : ℕ) (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM + 2 * (k : ℤ) ≤ (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    E (iterateRaiseIsometry h twoS twoM k hlo hhi v : V) =
      (iterateRaiseIsometry h twoS twoM k hlo hhi
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  induction k generalizing twoM with
  | zero => simp only [iterateRaiseIsometry, coe_sectorCast]
  | succ k ih =>
      simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
      have hstep : E (h.stepRaiseIsometry twoS twoM hlo (by omega) v : V) =
          (h.stepRaiseIsometry twoS twoM hlo (by omega)
            ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
        have hp := LinearMap.congr_fun hEp v.1
        simp only [LinearMap.comp_apply] at hp
        simp only [coe_stepRaiseIsometry_apply, map_smul, hp]
      rw [ih (twoM + 2) (by omega) (by omega) _]
      congr 1
      congr 1
      exact Subtype.ext hstep

/-- **Spin-$0$ Wigner–Eckart commutation**: `ladderIsometry` commutes with any invariant `E`. -/
theorem ladderIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (v : sector Sz Sp Sm twoS twoM) :
    E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' v : V) =
      (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  let Φ := h.raiseToTopIsometry twoS twoM hlo hhi hpar
  let Ψ := h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar'
  have hΦ : E (Φ v : V) = (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
    simp only [Φ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM _ hlo _ v
  let w : sector Sz Sp Sm twoS twoM' := Ψ.symm (Φ v)
  have hΨ : E (Ψ w : V) = (Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ : V) := by
    simp only [Ψ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM' _ hlo' _ w
  have h_eq : Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ =
      Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ :=
    Subtype.ext (by rw [← hΨ, show Ψ w = Φ v from Ψ.apply_symm_apply (Φ v), hΦ])
  have h_symm := congrArg Ψ.symm h_eq
  rw [Ψ.symm_apply_apply] at h_symm
  change E (w : V) = (Ψ.symm (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩) : V)
  exact congrArg Subtype.val h_symm

/-- **$M$-independence of matrix elements** for spin-$0$ invariant operators. -/
theorem inner_ladderIsometry_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (x y : sector Sz Sp Sm twoS twoM) :
    ⟪(h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' x : V),
        E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' y : V)⟫_ℂ =
      ⟪(x : V), E (y : V)⟫_ℂ := by
  let Φ := h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
  rw [h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' y]
  exact Φ.inner_map_map x ⟨E y.1, mem_sector_map_of_comm hEz hEp hEm y.2⟩

/-- **$M$-independence of sector traces** for spin-$0$ invariant operators. -/
theorem trace_restrict_sector_eq_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM)
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) =
      LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM')
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
  let Φ := (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar').toLinearEquiv
  have hconj : E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv) =
      Φ.conj (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have hc := h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' (Φ.symm x)
    have hΦ : (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar') (Φ.symm x) = x :=
      Φ.apply_symm_apply x
    rw [hΦ] at hc
    simpa [Φ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply] using hc
  rw [hconj, LinearMap.trace_conj']

end InvariantOperator

section FiniteDimensionalSpectrum

private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl

/-- Distinct `(twoS, twoM)` sectors are pairwise orthogonal. -/
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩

variable [FiniteDimensional ℂ V]

/-- Invalid `(twoS, twoM)` pairs give `sector = ⊥`. -/
theorem sector_eq_bot_of_not_valid (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ}
    (hbad : ¬ (-(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM))) :
    sector Sz Sp Sm twoS twoM = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  obtain ⟨twoS', twoM', hlo', hhi', hpar', hc', hμ'⟩ :=
    exists_twoS_twoM_of_hasJointEigenvector h hv0 hcas hsz
  obtain rfl := casimirEigenvalue_inj hc'
  obtain rfl := szEigenvalue_inj hμ'
  exact hbad ⟨hlo', hhi', hpar'⟩

/-- Simultaneous spectral decomposition: the `(twoS, twoM)` sectors span all of `V`. -/
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)

/-- Every `casimirSector twoS` decomposes orthogonally over its `twoS + 1` magnetic sectors. -/
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1

/-- Dimension of `casimirSector twoS`: `(twoS + 1)` times the highest-weight multiplicity. -/
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]

/-- Rank-nullity branching identity for any finite-dimensional `IsSl2StarRep`. -/
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.1 v.2)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.2),
            Module.End.mem_eigenspace_iff.mp x.1.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.2
         exact ⟨⟨⟨y.1, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.1,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.2).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega

end FiniteDimensionalSpectrum

end IsSl2StarRep

end SectorAndLadder

section SpinHalfWitness

/-- Spin-`z` Pauli generator `(1 / 2) σ_z` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `Sl2StarRep.spinHalfSz`. -/
theorem spinHalfSz_def :
    (spinHalfSz : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSz`. -/
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Raising Pauli generator `σ_+` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSp`. -/
theorem spinHalfSp_def :
    (spinHalfSp : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSp`. -/
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl

/-- Lowering Pauli generator `σ_-` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSm`. -/
theorem spinHalfSm_def :
    (spinHalfSm : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSm`. -/
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl

/-- Non-vacuity witness: the spin-`1/2` Pauli operators on `EuclideanSpace ℂ (Fin 2)` satisfy
`Sl2StarRep.IsSl2StarRep`. -/
theorem isSl2StarRep_spinHalf : IsSl2StarRep spinHalfSz spinHalfSp spinHalfSm where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, spinHalfSz_apply, Fin.isValue, one_div, neg_mul,
      RCLike.inner_apply, Fin.sum_univ_two, ↓reduceIte, map_mul, map_inv₀, one_ne_zero, map_neg,
      mul_neg, ite_mul, map_ofNat]
    ring
  sp_adjoint_sm x y := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  comm_sp_sm := by
    ext v i
    fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  comm_sz_sp := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring
  comm_sz_sm := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring

/-- The spin-`1/2` generator `spinHalfSz` is nonzero. -/
theorem spinHalfSz_ne_zero : spinHalfSz ≠ 0 := by
  intro h0
  have h := LinearMap.congr_fun h0 (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  simp [EuclideanSpace.basisFun_apply] at h00

/-- The Casimir operator of the spin-`1/2` Pauli representation equals `(3 / 4) • id`. -/
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 1` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 1) = 1 := by
  have hmem : ∀ v : EuclideanSpace ℂ (Fin 2),
      v ∈ sector spinHalfSz spinHalfSp spinHalfSm 1 1 ↔ v 1 = 0 := fun v ↦ by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      isSl2StarRep_spinHalf.mem_sector_top_iff_sp_eq_zero, PiLp.ext_iff, PiLp.ext_iff]
    simp only [Fin.forall_fin_two, spinHalfSp_apply, PiLp.smul_apply,
      spinHalfSz_apply, smul_eq_mul, Fin.isValue]
    constructor
    · rintro ⟨⟨h0, _⟩, _⟩; simpa using h0
    · intro h1; simp [h1]
  let e : sector spinHalfSz spinHalfSp spinHalfSm 1 1 ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨WithLp.toLp 2 ![c, 0], (hmem _).mpr rfl⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun i ↦ by
        fin_cases i <;> simp [(hmem v.1).mp v.2]
      right_inv := fun c ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 (-1)` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_neg_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 (-1)) = 1 := by
  have heq := (isSl2StarRep_spinHalf.stepRaiseIsometry 1 (-1) (by omega) (by omega)).toLinearEquiv
  rw [heq.finrank_eq]
  exact finrank_sector_spinHalf_one_one

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 0 0` is trivial (`⊥`). -/
theorem sector_spinHalf_zero_zero :
    sector spinHalfSz spinHalfSp spinHalfSm 0 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hcas := (mem_sector_iff.mp hv).1
  rw [casimirOp_spinHalf, LinearMap.smul_apply, LinearMap.id_apply, casimirEigenvalue_def] at hcas
  norm_num at hcas
  exact hcas

end SpinHalfWitness

end Sl2StarRep

end

section

/- Numerical spin multiplicities from the Apache-2.0 PaperLib SatoTate module. -/
section
namespace TauCeti.SU2
/-- **Ballot multiplicity** `b(n, k)`, equal to `1` for `k = 0` and `C(n, k) - C(n, k - 1)` for
`k ≥ 1`. For `2k ≤ n`, `b(n, k)` is the multiplicity of the irreducible representation
`Sym^{n - 2k}(ℂ²)` in `(ℂ²)^{⊗ n}` and counts lattice paths of length `n` with `k` down-steps
satisfying the ballot condition. -/
def ballotMultiplicity (n k : ℕ) : ℕ :=
  if k = 0 then 1 else n.choose k - n.choose (k - 1)

/-- Definitional unfolding of `TauCeti.SU2.ballotMultiplicity`. -/
theorem ballotMultiplicity_def (n k : ℕ) :
    ballotMultiplicity n k = if k = 0 then 1 else n.choose k - n.choose (k - 1) :=
  (rfl)

/-- At `k = 0`, the ballot multiplicity `b(n, 0)` equals `1`. -/
@[simp, grind =]
theorem ballotMultiplicity_zero (n : ℕ) : ballotMultiplicity n 0 = 1 :=
  (rfl)

/-- At positive index `k + 1`, the ballot multiplicity is `C(n, k + 1) - C(n, k)`. -/
theorem ballotMultiplicity_succ (n k : ℕ) :
    ballotMultiplicity n (k + 1) = n.choose (k + 1) - n.choose k := by
  simp [ballotMultiplicity]

/-- For `n ≥ 1`, `b(n, n) = 0` (unless `n = 1` where `C(1, 1) - C(1, 0) = 0` as well). -/
@[simp, grind =]
theorem ballotMultiplicity_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ballotMultiplicity n n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ballotMultiplicity_succ, Nat.choose_self]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hge : 1 ≤ (r + 1).choose r := Nat.choose_pos (by omega)
    omega

/-- Above `n`, the ballot multiplicity vanishes (`b(n, k) = 0` for `n < k`). -/
@[simp, grind =]
theorem ballotMultiplicity_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    ballotMultiplicity n k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [ballotMultiplicity_succ, Nat.choose_eq_zero_of_lt h, Nat.zero_sub]

/-- **Strict unimodality of binomial coefficients below the median:** for `1 ≤ k` and `2k ≤ n`,
`C(n, k - 1) < C(n, k)`. -/
theorem choose_pred_lt_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n.choose (k - 1) < n.choose k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have habs := (Nat.choose_succ_right_eq n r).symm
  have hlt : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [habs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Positivity of ballot multiplicities in the Schur–Weyl range `2k ≤ n`:** `0 < b(n, k)`. -/
theorem ballotMultiplicity_pos {n k : ℕ} (hkn : 2 * k ≤ n) :
    0 < ballotMultiplicity n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ballotMultiplicity, if_neg hk]
    exact Nat.sub_pos_of_lt (choose_pred_lt_choose (Nat.pos_of_ne_zero hk) hkn)


end TauCeti.SU2

end

section

/- Spin staircase and multiplicities from the Apache-2.0 PaperLib TensorBranching module. -/
section
open scoped ComplexConjugate InnerProductSpace

namespace Sl2StarRep

section SpinHalfTensor

/-- Collective spin-projection weight `∑ i, (± 1/2)` of a spin-`1/2` configuration `σ`. -/
noncomputable def spinHalfSzWeight (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Definitional unfolding of `Sl2StarRep.spinHalfSzWeight`. -/
theorem spinHalfSzWeight_def (n : ℕ) :
    spinHalfSzWeight n = fun σ ↦ ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl

/-- Pointwise evaluation of `Sl2StarRep.spinHalfSzWeight`. -/
@[simp, grind =]
theorem spinHalfSzWeight_apply (n : ℕ) (σ : Fin n → Fin 2) :
    spinHalfSzWeight n σ = ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl

private def countDown {n : ℕ} (σ : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card

private theorem two_mul_spinHalfSzWeight {n : ℕ} (σ : Fin n → Fin 2) :
    2 * spinHalfSzWeight n σ = ((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) := by
  have hterm : ∀ i : Fin n,
      (if σ i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if σ i = 1 then (1 : ℝ) else 0) :=
    fun i ↦ by
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]; norm_num
  have hsum :
      2 * spinHalfSzWeight n σ = ∑ i : Fin n, (if σ i = 0 then (1 : ℝ) else -1) := by
    rw [spinHalfSzWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, countDown]
  push_cast
  ring

/-- Collective spin-`z` operator on the `n`-site spin-`1/2` Hilbert space. -/
noncomputable def spinHalfTensorSz (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ
  map_add' u v := by ext σ; simp [mul_add]
  map_smul' c v := by ext σ; simp; ring

/-- Definitional unfolding of `Sl2StarRep.spinHalfTensorSz`. -/
theorem spinHalfTensorSz_def (n : ℕ) :
    (spinHalfTensorSz n :
        EuclideanSpace ℂ (Fin n → Fin 2) → EuclideanSpace ℂ (Fin n → Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfTensorSz`. -/
@[simp, grind =]
theorem spinHalfTensorSz_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSz n v σ = ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl

/-- Collective raising operator on the `n`-site spin-`1/2` Hilbert space. -/
noncomputable def spinHalfTensorSp (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfTensorSp`. -/
theorem spinHalfTensorSp_def (n : ℕ) :
    (spinHalfTensorSp n :
        EuclideanSpace ℂ (Fin n → Fin 2) → EuclideanSpace ℂ (Fin n → Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun σ ↦
        ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfTensorSp`. -/
@[simp, grind =]
theorem spinHalfTensorSp_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSp n v σ =
      ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl

/-- Collective lowering operator on the `n`-site spin-`1/2` Hilbert space. -/
noncomputable def spinHalfTensorSm (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfTensorSm`. -/
theorem spinHalfTensorSm_def (n : ℕ) :
    (spinHalfTensorSm n :
        EuclideanSpace ℂ (Fin n → Fin 2) → EuclideanSpace ℂ (Fin n → Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun σ ↦
        ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfTensorSm`. -/
@[simp, grind =]
theorem spinHalfTensorSm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSm n v σ =
      ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl

private def flipAt {n : ℕ} (i : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  invFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  left_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
  right_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]

private theorem spinHalfSzWeight_update {n : ℕ} (σ : Fin n → Fin 2) {i : Fin n} (b c : Fin 2)
    (hb : σ i = b) :
    spinHalfSzWeight n (Function.update σ i c) =
      spinHalfSzWeight n σ - (if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if c = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rw [spinHalfSzWeight_apply, spinHalfSzWeight_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i,
      (if Function.update σ i c j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, (if σ j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, Function.update_self, hb]
  ring

/-- The $n$-site spin-$1/2$ operators form a Hermitian $\mathfrak{sl}_2$ $*$-representation. -/
theorem spinHalfTensorStarRep (n : ℕ) :
    IsSl2StarRep (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSz_apply,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  sp_adjoint_sm x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSp_apply,
      spinHalfTensorSm_apply]
    simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (flipAt i) _ _ fun σ ↦ ?_
    rcases (by omega : σ i = 0 ∨ σ i = 1) with hσ | hσ
    · have hfl1 : flipAt i σ i = 1 := by simp [flipAt, hσ]
      have hfl2 : Function.update σ i 1 = flipAt i σ := by ext j; simp [flipAt, hσ]
      have hfl3 : Function.update (flipAt i σ) i 0 = σ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hσ]
        · simp [flipAt, Function.update_of_ne hj]
      simp [hσ, hfl1, hfl2, hfl3]
    · simp [hσ, show flipAt i σ i = 0 by simp [flipAt, hσ]]
  comm_sp_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      PiLp.smul_apply, smul_eq_mul, spinHalfTensorSp_apply, spinHalfTensorSm_apply,
      spinHalfTensorSz_apply, spinHalfSzWeight_apply, Complex.ofReal_sum, Finset.sum_mul]
    let off : Fin n → Fin n → ℂ := fun i j ↦
      if i = j then 0 else if σ i = 0 ∧ σ j = 1 then
        v (Function.update (Function.update σ i 1) j 0) else 0
    have hsp : (∑ i : Fin n, if σ i = 0 then ∑ j : Fin n,
        if Function.update σ i 1 j = 1 then
          v (Function.update (Function.update σ i 1) j 0) else 0 else 0) =
        (∑ i : Fin n, if σ i = 0 then v σ else 0) +
          ∑ i : Fin n, ∑ j : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : σ i = 0
      · have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j =
            f i + ∑ j : Fin n, if i = j then 0 else f j := fun f ↦ by
          rw [show f i = ∑ j : Fin n, if i = j then f i else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h0, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ i 1) i 0 = σ by
            ext k; by_cases hk : k = i <;> simp [hk, h0]]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h0, Function.update_of_ne (Ne.symm hij)]
      · simp [h0, off]
    have hsm : (∑ j : Fin n, if σ j = 1 then ∑ i : Fin n,
        if Function.update σ j 0 i = 0 then
          v (Function.update (Function.update σ j 0) i 1) else 0 else 0) =
        (∑ j : Fin n, if σ j = 1 then v σ else 0) +
          ∑ j : Fin n, ∑ i : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : σ j = 1
      · have hsplit : ∀ f : Fin n → ℂ, ∑ i : Fin n, f i =
            f j + ∑ i : Fin n, if i = j then 0 else f i := fun f ↦ by
          rw [show f j = ∑ i : Fin n, if i = j then f j else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h1, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ j 0) j 1 = σ by
            ext k; by_cases hk : k = j <;> simp [hk, h1]]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h1, Function.update_comm hij]
      · simp [h1, off]
    rw [hsp, hsm, Finset.sum_comm (f := off)]
    have hsub : (∑ i : Fin n, if σ i = 0 then v σ else 0) -
        (∑ i : Fin n, if σ i = 1 then v σ else 0) =
        (2 : ℂ) * ∑ i : Fin n,
          ((if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) * v σ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]
    rw [add_sub_add_comm, sub_self, add_zero, hsub]
  comm_sz_sp := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, spinHalfTensorSz_apply,
      spinHalfTensorSp_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : σ i = 0
    · simp only [h0, ↓reduceIte, spinHalfSzWeight_update σ 0 1 h0]
      push_cast
      ring
    · simp only [h0, ↓reduceIte, mul_zero, sub_self]
  comm_sz_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      PiLp.neg_apply, spinHalfTensorSz_apply, spinHalfTensorSm_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : σ i = 1
    · simp only [h1, ↓reduceIte, spinHalfSzWeight_update σ 1 0 h1]
      push_cast
      ring
    · simp only [h1, ↓reduceIte, mul_zero, sub_self, neg_zero]

/-- Weight-space dimension of `(2 • spinHalfTensorSz n)` at `twoM : ℤ`. -/
theorem finrank_eigenspace_spinHalfTensorSz (n : ℕ) (twoM : ℤ) :
    Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ)) =
      if 0 ≤ (n : ℤ) - twoM ∧ Even ((n : ℤ) - twoM) then
        n.choose (((n : ℤ) - twoM).toNat / 2)
      else 0 := by
  let S := { σ : Fin n → Fin 2 // ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM }
  have hmem : ∀ v : EuclideanSpace ℂ (Fin n → Fin 2),
      v ∈ Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ↔
        ∀ σ : Fin n → Fin 2, ((n : ℤ) - 2 * (countDown σ : ℤ)) ≠ twoM → v σ = 0 := by
    intro v
    rw [Module.End.mem_eigenspace_iff, PiLp.ext_iff]
    refine forall_congr' fun σ ↦ ?_
    have hdiag : ((2 : ℂ) • spinHalfTensorSz n) v σ =
        (((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) : ℂ) * v σ := by
      simp only [LinearMap.smul_apply, PiLp.smul_apply, spinHalfTensorSz_apply, smul_eq_mul]
      rw [show (2 : ℂ) * (((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ) =
        (((2 * spinHalfSzWeight n σ : ℝ) : ℂ)) * v σ by push_cast; ring,
        two_mul_spinHalfSzWeight]
      push_cast
      rfl
    rw [hdiag, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun h heq ↦ ?_, fun h ↦ by
      by_cases heq : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
      · rw [heq]
      · simp [h heq]⟩
    have hdiff : ((((n : ℤ) - 2 * (countDown σ : ℤ) - twoM : ℤ) : ℂ)) * v σ = 0 := by
      rw [Int.cast_sub, sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr heq))
  let e : Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v σ ↦ v.1 σ.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun σ ↦ if hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM then
          f ⟨σ, hs⟩ else 0, (hmem _).mpr fun σ hne ↦ by simp [hne]⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun σ ↦ by
        by_cases hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
        · simp [hs]
        · simp [hs, (hmem v.1).mp v.2 σ hs]
      right_inv := fun f ↦ funext fun ⟨σ, hs⟩ ↦ by simp [hs] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  split_ifs with hpar
  · let k := ((n : ℤ) - twoM).toNat / 2
    have hk : twoM = (n : ℤ) - 2 * (k : ℤ) := by rcases hpar.2 with ⟨r, hr⟩; omega
    let equiv : S ≃ (Finset.univ.powersetCard k : Finset (Finset (Fin n))) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨Finset.univ.filter fun i ↦ σ i = 1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by change countDown σ = k; omega⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
          have hcd : countDown (fun i ↦ if i ∈ s then 1 else 0) = s.card := by
            simp only [countDown]
            congr 1
            ext i
            simp
          rw [hcd, (Finset.mem_powersetCard.mp hs).2, ← hk]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1
          · exact h1.symm
          · exact Fin.ext (by omega)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by ext i; simp }
    rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨σ, hσ⟩ ↦ hpar
      ⟨by have hcd_le : countDown σ ≤ n := by
            simpa [countDown] using
              Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ σ i = 1)
          omega, ⟨(countDown σ : ℤ), by omega⟩⟩⟩

/-- Highest-weight dimension in the `n`-site spin-`1/2` system equals the ballot multiplicity. -/
theorem finrank_sector_top_spinHalfTensor (n twoS : ℕ) :
    Module.finrank ℂ
        (sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n)
          twoS (twoS : ℤ)) =
      if twoS ≤ n ∧ Even (n - twoS) then
        TauCeti.SU2.ballotMultiplicity n ((n - twoS) / 2)
      else 0 := by
  have hrn := (spinHalfTensorStarRep n).finrank_sector_top_add_finrank_eigenspace twoS
  have hw0 := finrank_eigenspace_spinHalfTensorSz n (twoS : ℤ)
  have hw2 := finrank_eigenspace_spinHalfTensorSz n ((twoS : ℤ) + 2)
  rw [show (twoS : ℂ) + 2 = (((twoS : ℤ) + 2 : ℤ) : ℂ) by push_cast; rfl,
    show (twoS : ℂ) = ((twoS : ℤ) : ℂ) by norm_cast] at hrn
  rw [hw0, hw2] at hrn
  split_ifs with hpar
  · have hcond0 : 0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS) := by
      rcases hpar.2 with ⟨r, hr⟩
      exact ⟨by omega, ⟨r, by omega⟩⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond0 h),
      show ((n : ℤ) - twoS).toNat / 2 = (n - twoS) / 2 by omega] at hrn
    rcases eq_or_ne twoS n with hEq | hne
    · subst twoS
      have hcond2 : ¬ (0 ≤ (n : ℤ) - ((n : ℤ) + 2) ∧ Even ((n : ℤ) - ((n : ℤ) + 2))) := by
        intro h
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond2)] at hrn
      simp only [Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, add_zero] at hrn
      rw [Nat.sub_self, Nat.zero_div, TauCeti.SU2.ballotMultiplicity_zero]
      omega
    · have hlt : twoS < n := lt_of_le_of_ne hpar.1 hne
      have hcond2 :
          0 ≤ (n : ℤ) - ((twoS : ℤ) + 2) ∧ Even ((n : ℤ) - ((twoS : ℤ) + 2)) := by
        rcases hpar.2 with ⟨r, hr⟩
        exact ⟨by omega, ⟨r - 1, by omega⟩⟩
      have hkpos : 1 ≤ (n - twoS) / 2 := by rcases hpar.2 with ⟨r, hr⟩; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hkpos
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h),
        show ((n : ℤ) - ((twoS : ℤ) + 2)).toNat / 2 = (n - twoS) / 2 - 1 by omega,
        hk, Nat.add_sub_cancel, ← hk] at hrn
      rw [hk, TauCeti.SU2.ballotMultiplicity_succ, ← hk]
      omega
  · have hcond0 : ¬ (0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS)) := by
      rintro ⟨h0, ⟨r, hr⟩⟩
      exact hpar ⟨by omega, ⟨r.toNat, by omega⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond0)] at hrn
    omega


end SpinHalfTensor
open TauCeti.SU2
/-- Positivity and binomial-difference formula for `ballotMultiplicity n ((n - twoS) / 2)`. -/
theorem ballotMultiplicity_tensor_spin (n twoS : ℕ) (hle : twoS ≤ n) (heven : Even (n - twoS)) :
    0 < ballotMultiplicity n ((n - twoS) / 2) ∧
      ballotMultiplicity n ((n - twoS) / 2) =
        if twoS = n then 1
        else n.choose ((n - twoS) / 2) - n.choose ((n - twoS) / 2 - 1) := by
  refine ⟨ballotMultiplicity_pos (by omega), ?_⟩
  rw [ballotMultiplicity_def]
  rcases heven with ⟨r, hr⟩
  split_ifs <;> first | rfl | omega


end Sl2StarRep

end

section

/- Released under Apache 2.0 license. -/

/-! Computational-basis entries of the mission's three collective spin operators. -/

namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
abbrev BitSpace (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

private theorem update_eq_iff {n : ℕ} (i : Fin n) (x y : Fin n → Bool) (b : Bool) :
    Function.update x i b = y ↔ (∀ j ≠ i, x j = y j) ∧ b = y i := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => by simp [hj], by simp⟩
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hj : j = i <;> simp_all

private theorem siteOp_entry {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    siteOp i A x y = ∑ b : Bool, if Function.update x i b = y then A (x i) b else 0 := by
  classical
  simp only [siteOp, Matrix.of_apply, update_eq_iff]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.sum_eq_single (y i)]
    · rw [if_pos ⟨h, rfl⟩]
    · intro b _ hb
      exact if_neg fun hc => hb hc.2
    · simp
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun b _ => if_neg fun hc => h hc.1

theorem pauliAt_apply {n : ℕ} (a : Fin 3) (i : Fin n) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (pauliAt i a) v).ofLp x =
      ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  classical
  change (∑ y : Fin n → Bool, siteOp i (pauli a) x y * v.ofLp y) = _
  simp_rw [siteOp_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [ite_mul]

theorem Stot_apply {n : ℕ} (a : Fin 3) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (Stot n a) v).ofLp x =
      ∑ i : Fin n, (1 / 2 : ℂ) * ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  calc
    _ = (1 / 2 : ℂ) * ∑ i : Fin n, (toEuclideanLin (pauliAt i a) v).ofLp x := by
      simp [Stot, map_smul, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    _ = _ := by simp only [Finset.mul_sum, pauliAt_apply]

end DaviesPort.Spin

end

section

/- Released under Apache 2.0 license. The sector transport and dimension proofs
are adapted from the Formal Papers TensorSpectrum module. -/

namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798

/-- Read each coordinate of a spin string as its computational basis bit. -/
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)

/-- The bit at a single coordinate uses the standard two-state equivalence. -/
theorem spinBits_apply {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    spinBits σ i = finTwoEquiv (σ i) := by rfl

/-- Isometric identification of the bitstring and spin-string computational bases. -/
noncomputable def spinBasis (n : ℕ) :
    BitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)

/-- The change of coordinates only relabels amplitudes. -/
theorem spinBasis_apply {n : ℕ} (v : BitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl

private theorem update_bit {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2) :
    spinBits (Function.update σ i c) = Function.update (spinBits σ) i (finTwoEquiv c) := by
  funext j
  by_cases h : j = i <;> simp [spinBits, h]

private theorem cartesian_z {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, Stot_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hu : Function.update (spinBits σ) i false = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]
  · have hu : Function.update (spinBits σ) i true = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]

private theorem cartesian_raise {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v +
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

private theorem cartesian_lower {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v -
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

/-- Conjugate a computational-basis matrix into the standard collective-spin realization. -/
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)

/-- Conjugation acts on the relabeled wavefunction by the original matrix. -/
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : BitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)

private theorem cartesian_casimir (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    S2tot n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  simp only [S2tot, ← pow_two]
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]

/-- The physical complex raising combination becomes the canonical tensor ladder operator. -/
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (Stot n 0 + Complex.I • Stot n 1) = spinHalfTensorSp n := by
  apply inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (cartesian_raise (n := n))

/-- The squared total-spin matrix is the canonical SU(2) Casimir on the tensor product. -/
theorem inSpinBasis_S2tot (n : ℕ) :
    inSpinBasis n (S2tot n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (Stot n 2) = spinHalfTensorSz n := inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (Stot n 0 - Complex.I • Stot n 1) =
      spinHalfTensorSm n := by
    apply inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (cartesian_lower (n := n))
  rw [cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm

/-- The spin-`j/2` sector of the physical matrices, with energy before normalizing by `n`. -/
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (BitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (S2tot n)) (casimirEigenvalue j)

/-- Relabeling the computational basis identifies the actual Pauli eigenspace with the
standard highest-weight construction. -/
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_S2tot, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_S2tot]
    exact mem_casimirSector_iff.mp hw

/-- The physical spin multiplicity includes all valid and invalid doubled-spin labels. -/
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]

/-- In the integer coordinates `n = 2k + j`, the actual eigenspace has the dimension used
in the Gibbs distribution of Appendix D. -/
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp

/-- The spin sectors exhaust the Hilbert space of the physical system. -/
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1

end DaviesPort.Spin

end

section

/- Released under Apache 2.0 license. -/

namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis

/-- Counting diagonal entries in the mission spectral projection gives the
dimension of the eigenspace, including the case of an absent eigenvalue. -/
theorem trace_specProj {d : Type} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (h : H.IsHermitian) (r : ℝ) :
    (specProj h r).trace = (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) : ℂ) := by
  classical
  have hcard : (Finset.univ.filter (fun i : d => h.eigenvalues i = r)).card =
      Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) := by
    rw [← (isSymmetric_toEuclideanLin_iff.mpr h).card_filter_eigenvalues_eq finrank_euclideanSpace]
    apply Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (h.eigenvalues i = r) ↔ ((h.eigenvalues i : ℂ) = (r : ℂ))
    exact Complex.ofReal_inj.symm
  rw [← hcard, specProj, Matrix.trace_mul_cycle]
  change ((star h.eigenvectorUnitary : Matrix d d ℂ) * (h.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal _).trace = _
  rw [Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Finset.sum_boole]

end DaviesPort.Spin

end

section

/- Released under Apache 2.0 license. -/

namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798

private noncomputable def grid (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2

private theorem grid_cast (n : ℕ+) (u : SpinLevel n) :
    ((grid n u * (grid n u + 1) : ℝ) : ℂ) = casimirEigenvalue (twiceSectorSpin n u) := by
  simp [grid, casimirEigenvalue_def]

theorem trace_Pi_grid (n : ℕ+) (u : SpinLevel n) :
    (Pi n ((twiceSectorSpin n u : ℝ) / 2)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [Pi, trace_specProj]
  change (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (S2tot n))
    ((grid n u * (grid n u + 1) : ℝ) : ℂ)) : ℂ) = _
  rw [grid_cast]
  change (Module.finrank ℂ (physicalSpinSector n (twiceSectorSpin n u)) : ℂ) = _
  exact_mod_cast ((congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _))

private theorem grid_inj (n : ℕ+) :
    Function.Injective (fun u : SpinLevel n => grid n u * (grid n u + 1)) := by
  intro u v h
  have he := congrArg Complex.ofReal h
  rw [grid_cast, grid_cast] at he
  have hj := casimirEigenvalue_inj he
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  exact Fin.ext (by omega)

private theorem eigenvalues_in_grid (n : ℕ+) (i : Fin (n : ℕ) → Bool) :
    ∃ u : SpinLevel n, (S2tot_isHermitian n).eigenvalues i = grid n u * (grid n u + 1) := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let r := h.eigenvalues i
  let T := toEuclideanLin (S2tot n)
  let v := h.eigenvectorBasis i
  have heig : v ∈ Module.End.eigenspace T (r : ℂ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext x
    simpa [T, v, r, Matrix.toLpLin_apply, Complex.coe_smul] using congrFun (h.mulVec_eigenvectorBasis i) x
  by_contra hno
  have hperp : v ∈ (⨆ j, physicalSpinSector n j)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    apply (Submodule.mem_iInf _).mpr
    intro j w hw
    by_cases hvalid : j ≤ (n : ℕ) ∧ Even ((n : ℕ) - j)
    · have hdiff : casimirEigenvalue j ≠ (r : ℂ) := by
        intro hsame
        obtain ⟨hle, k, hk⟩ := hvalid
        let u : SpinLevel n := ⟨k, by omega⟩
        have hj : twiceSectorSpin n u = j := by
          have hu := twiceSectorSpin_add n u
          change 2 * k + _ = _ at hu
          omega
        apply hno
        refine ⟨u, Complex.ofReal_injective ?_⟩
        rw [grid_cast, hj]
        exact hsame.symm
      exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).orthogonalFamily_eigenspaces hdiff ⟨w, hw⟩ ⟨v, heig⟩
    · have hz : Module.finrank ℂ (physicalSpinSector n j) = 0 := by
        rw [finrank_physicalSpinSector, if_neg hvalid, mul_zero]
      have : w = 0 := by simpa [Submodule.finrank_eq_zero.mp hz] using hw
      simp [this]
  rw [iSup_physicalSpinSector, Submodule.top_orthogonal_eq_bot] at hperp
  exact (h.eigenvectorBasis.toBasis.ne_zero i) (by simpa [v] using hperp)

theorem sum_Pi_grid (n : ℕ+) :
    (∑ u : SpinLevel n, Pi n ((twiceSectorSpin n u : ℝ) / 2)) = 1 := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let U : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ := h.eigenvectorUnitary
  change ∑ u : SpinLevel n, (U * Matrix.diagonal (fun i =>
    if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0) * Uᴴ) = 1
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdiag (i : Fin (n : ℕ) → Bool) :
      (∑ u : SpinLevel n, (if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0)) = 1 := by
    obtain ⟨v,hv⟩ := eigenvalues_in_grid n i
    change h.eigenvalues i = _ at hv
    simp [hv, (grid_inj n).eq_iff]
  have hfun : (∑ u : SpinLevel n, (fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
      then (1 : ℂ) else 0)) = (fun _ => (1 : ℂ)) := by funext i; simpa using hdiag i
  have hsum := map_sum (Matrix.diagonalAddMonoidHom (Fin (n : ℕ) → Bool) ℂ)
    (fun u : SpinLevel n => fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
        then (1 : ℂ) else 0) Finset.univ
  change Matrix.diagonal _ = ∑ u : SpinLevel n, Matrix.diagonal _ at hsum
  rw [← hsum, hfun, Matrix.diagonal_one, mul_one]
  exact h.eigenvectorUnitary.property.2

end DaviesPort.Spin

end

section

/-! # Faithfulness of the mission's KMS inner product

At every finite inverse temperature the weight in the KMS inner product is
strictly positive. Its square root embeds the inner product into the
Hilbert–Schmidt inner product by sandwiching observables on both sides. -/

namespace DaviesMissionPort

open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

/-- Positive partition function of the mission's concrete Hamiltonian. -/
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1


end DaviesMissionPort

end

section

/-! # Gibbs centering in the mission's Rayleigh bound -/

namespace DaviesMissionPort

open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder

/-- Normalization of the actual physical Gibbs state. -/
theorem trace_gibbs (β : ℝ) (n : ℕ) : (rhoPow β 1 n).trace = 1 := by
  let W := NormedSpace.exp ((-(β : ℂ)) • Hn n)
  have hW : W.IsHermitian := (Hn_isHermitian n).smul
    (show IsSelfAdjoint (-(β : ℂ)) by simp [IsSelfAdjoint]) |>.exp
  have hstar : star W.trace = W.trace := by rw [← Matrix.trace_conjTranspose, hW.eq]
  have ht : ((partition β n : ℝ) : ℂ) = W.trace :=
    Complex.conj_eq_iff_re.mp hstar
  simp only [rhoPow, one_mul, Real.rpow_neg_one, Matrix.trace_smul, smul_eq_mul,
    Complex.ofReal_inv]
  change (partition β n : ℂ)⁻¹ * W.trace = 1
  rw [← ht, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (partition_pos n β).ne')]


end DaviesMissionPort

end

section

/-! # Gibbs weights on the mission's spin projectors

The exponential of the physical Hamiltonian acts by a scalar on the spin
projector. Taking its trace gives the sector's Gibbs mass, with its actual
matrix multiplicity, for all real temperatures and all spin labels.
-/

namespace DaviesPort

open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix.Norms.L2Operator

theorem spinProj_eq_cfc (n : ℕ) (s : ℝ) :
    Pi n s = cfc (Set.indicator {s * (s + 1)} (1 : ℝ → ℝ)) (S2tot n) := by
  classical
  let h := S2tot_isHermitian n
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Pi, specProj]
  congr 2
  apply congrArg diagonal
  funext i
  by_cases he : h.eigenvalues i = s * (s + 1) <;> simp [he, Function.comp_def] at *

/-- Distinct Casimir values give orthogonal physical spin projections. -/
theorem Pi_mul_Pi_of_ne {n : ℕ} {s t : ℝ}
    (hst : s * (s + 1) ≠ t * (t + 1)) : Pi n s * Pi n t = 0 := by
  rw [spinProj_eq_cfc, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _), ← cfc_zero ℝ (S2tot n)]
  apply cfc_congr
  intro x hx
  by_cases he : x = s * (s + 1) <;> simp [he, hst]

/-- Absorption of a physical spin projection by the Casimir. -/
theorem casimir_mul_Pi (n : ℕ) (s : ℝ) :
    S2tot n * Pi n s = (s * (s + 1)) • Pi n s := by
  rw [spinProj_eq_cfc]
  conv_lhs => lhs; rw [← cfc_id' ℝ (S2tot n) (S2tot_isHermitian n).isSelfAdjoint]
  rw [← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _),
    ← cfc_smul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases h : x = s * (s + 1) <;> simp [h]

private theorem gibbs_exp_casimir (n : ℕ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • Hn n) = cfc (fun x : ℝ ↦ Real.exp ((t / n) * x)) (S2tot n) := by
  rw [cfc_comp_const_mul (t / n) Real.exp (S2tot n) Real.continuous_exp.continuousOn
    (S2tot_isHermitian n).isSelfAdjoint]
  rw [CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (t / n))).smul
    (S2tot_isHermitian n).isSelfAdjoint)]
  congr 1
  change -(t : ℂ) • ((-(n : ℂ)⁻¹) • S2tot n) = (t / n) • S2tot n
  rw [smul_smul, neg_mul_neg, ← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_natCast,
    div_eq_mul_inv]

/-- The physical density matrix acts on a spin sector by its Boltzmann
weight divided by the partition function. This statement also applies to
spectral powers of the density matrix. -/
theorem rhoPow_mul_Pi (β a : ℝ) (n : ℕ) (s : ℝ) :
    rhoPow β a n * Pi n s =
      (partition β n ^ (-a) * Real.exp ((a * β / n) * (s * (s + 1))) : ℝ) • Pi n s := by
  rw [rhoPow, Matrix.smul_mul, gibbs_exp_casimir, spinProj_eq_cfc, Complex.coe_smul]
  rw [mul_smul]
  congr 1
  rw [← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _),
    ← cfc_smul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases he : x = s * (s + 1) <;> simp [he, Set.indicator]

/-- The exact Gibbs probability of the spin label, expressed using the
trace of the mission's spectral projector for its degeneracy. -/
theorem gibbsMass_Pi (β : ℝ) (n : ℕ) (s : ℝ) :
    (rhoPow β 1 n * Pi n s).trace =
      ((Real.exp (-β * energy n s) / partition β n : ℝ) : ℂ) * (Pi n s).trace := by
  rw [rhoPow_mul_Pi, Matrix.trace_smul, Complex.real_smul]
  congr 2
  rw [one_mul, Real.rpow_neg_one]
  unfold energy
  rw [div_eq_mul_inv (Real.exp _), mul_comm ((partition β n)⁻¹)]
  congr 2
  ring

private theorem trace_spin_cfc (n : ℕ) (f : ℝ → ℝ) :
    (cfc f (S2tot n)).trace = ((∑ i, f ((S2tot_isHermitian n).eigenvalues i) : ℝ) : ℂ) := by
  rw [(S2tot_isHermitian n).cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Function.comp_def]

/-- The finite partition function in terms of all Casimir eigenvalues, counted
with their actual multiplicities. -/
theorem partition_eq_casimir_sum (β : ℝ) (n : ℕ) :
    partition β n = ∑ i, Real.exp ((β / n) * (S2tot_isHermitian n).eigenvalues i) := by
  rw [partition, gibbs_exp_casimir, trace_spin_cfc, Complex.ofReal_re]

/-- Exact eigenvalue expression for the physical Casimir expectation, prior to
grouping repeated eigenvalues by spin. -/
theorem gibbs_casimir_eq_eigenvalue_sum (β : ℝ) (n : ℕ) :
    (rhoPow β 1 n * S2tot n).trace.re =
      (∑ i, Real.exp ((β / n) * (S2tot_isHermitian n).eigenvalues i) *
        (S2tot_isHermitian n).eigenvalues i) / partition β n := by
  have h (f : ℝ → ℝ) : cfc f (S2tot n) * S2tot n = cfc (fun x ↦ f x * x) (S2tot n) := by
    rw [cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
      ((S2tot n).finite_real_spectrum.continuousOn _), cfc_id' ℝ _ (S2tot_isHermitian n).isSelfAdjoint]
  rw [rhoPow, Matrix.smul_mul, one_mul, gibbs_exp_casimir, h, Matrix.trace_smul, smul_eq_mul,
    trace_spin_cfc, ← Complex.ofReal_mul, Complex.ofReal_re, Real.rpow_neg_one, mul_comm ((partition β n)⁻¹), div_eq_mul_inv _ (partition β n)]

end DaviesPort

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

theorem gibbsMass_of_spin_multiplicities (n : ℕ+)
    (hcomplete : ∑ u : SpinLevel n, Pi n (gridSpin n u) = 1)
    (hrank : ∀ u : SpinLevel n, (Pi n (gridSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ)) (β : ℝ) :
    ∀ u, (rhoPow β 1 n * Pi n (gridSpin n u)).trace.re = spinProbability n β u := by
  let P := fun u : SpinLevel n ↦ Pi n (gridSpin n u)
  let W := rhoPow β 1 n
  have hsector (u : SpinLevel n) :
      (W * P u).trace.re = spinGibbsWeight n β u / partition β n := by
    change (rhoPow β 1 n * Pi n _).trace.re = _
    rw [gibbsMass_Pi, hrank]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.natCast_re]
    unfold spinGibbsWeight workingEnergy energy gridSpin
    ring
  have hsum : ∑ u : SpinLevel n, (W * P u).trace.re = 1 := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum]
    change (W * (∑ u : SpinLevel n, Pi n (gridSpin n u))).trace.re = 1
    rw [hcomplete, mul_one, DaviesMissionPort.trace_gibbs]
    rfl
  simp_rw [hsector] at hsum
  rw [← Finset.sum_div] at hsum
  have hden : (∑ u, spinGibbsWeight n β u) = partition β n :=
    (div_eq_one_iff_eq (DaviesMissionPort.partition_pos n β).ne').mp hsum
  intro u
  rw [spinProbability, hden]
  exact hsector u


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


/-! # High-temperature spin-moment tails, Lemma F.17 -/

namespace Papers.arxiv_2607_21798

section

open Finset

/-- The physical spin at ordinal `i` on the ascending lattice, including the odd-size offset. -/
noncomputable def spinOrdinalValue (n : ℕ+) (i : ℕ) : ℝ :=
  i + ((n : ℕ) % 2 : ℕ) / (2 : ℝ)

/-- The actual Gibbs probability in ascending spin order. -/
noncomputable def spinOrdinalMass (n : ℕ+) (β : ℝ) (i : ℕ) : ℝ :=
  spinProbability n β (spinLevelFromBottom n i)

/-- The second moment summand `A_s = s² π_s` in ascending spin order. -/
noncomputable def spinOrdinalMoment (n : ℕ+) (β : ℝ) (i : ℕ) : ℝ :=
  spinOrdinalValue n i ^ 2 * spinOrdinalMass n β i

theorem spinOrdinalValue_eq (n : ℕ+) {i : ℕ} (hi : i ≤ (n : ℕ) / 2) :
    spinOrdinalValue n i = (twiceSectorSpin n (spinLevelFromBottom n i) : ℝ) / 2 := by
  have h : twiceSectorSpin n (spinLevelFromBottom n i) = 2 * i + (n : ℕ) % 2 := by
    have h := twiceSectorSpin_add n (spinLevelFromBottom n i)
    change 2 * ((n : ℕ) / 2 - i) + _ = _ at h
    omega
  rw [h, spinOrdinalValue]
  push_cast
  ring

theorem spinOrdinalValue_succ (n : ℕ+) (i : ℕ) :
    spinOrdinalValue n (i + 1) = spinOrdinalValue n i + 1 := by
  unfold spinOrdinalValue
  push_cast
  ring

theorem spinOrdinalValue_nonneg (n : ℕ+) (i : ℕ) : 0 ≤ spinOrdinalValue n i := by
  unfold spinOrdinalValue
  positivity

theorem spinOrdinalMass_pos (n : ℕ+) (β : ℝ) (i : ℕ) : 0 < spinOrdinalMass n β i :=
  spinProbability_pos ..

theorem spinOrdinalMoment_nonneg (n : ℕ+) (β : ℝ) (i : ℕ) : 0 ≤ spinOrdinalMoment n β i :=
  mul_nonneg (sq_nonneg _) (spinOrdinalMass_pos ..).le

private theorem log_linear_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ (a - b) / b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  rwa [sub_div, div_self hb.ne']

private theorem spinOrdinal_log_decay {N β s : ℝ} (hN : 0 < N)
    (hβ : β < 2) (hs : 0 < s) (hmax : 2 * s < N)
    (hcut : 8 * Real.sqrt (N / (2 - β)) ≤ s) :
    2 * (Real.log (s + 1) - Real.log s) + spinLogRatio N β (2 * s + 2) ≤
      -(2 - β) * s / N := by
  have hδ := sub_pos.mpr hβ
  have hNle : 64 * N ≤ (2 - β) * s ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * Real.sqrt (N / (2 - β))) hcut 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hN.le hδ.le)] at hsq
    field_simp at hsq
    linarith
  let x := 2 * s / N
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x < 1 := (div_lt_one hN).mpr hmax
  have hp : 0 < N + 2 * s := by linarith
  have hm : 0 < N - 2 * s := by linarith
  have he : (1 + x) / (1 - x) = (N + 2 * s) / (N - 2 * s) := by
    dsimp only [x]
    field_simp
  have hl := Real.sum_range_le_log_div hx hx' 1
  rw [he, Real.log_div hp.ne' hm.ne'] at hl
  norm_num at hl
  have hm' : Real.log (N + 2 * s) ≤ Real.log (N + 2 * s + 4) :=
    Real.log_le_log hp (by linarith)
  have h₁ := log_linear_factor (a := s + 1) (by linarith) hs
  have h₂ := log_linear_factor (a := 2 * s + 3) (b := 2 * s + 1) (by linarith) (by linarith)
  rw [show s + 1 - s = 1 by ring] at h₁
  rw [show 2 * s + 3 - (2 * s + 1) = 2 by ring] at h₂
  have h₃ : 2 / (2 * s + 1) ≤ 1 / s := by
    rw [div_le_div_iff₀ (by linarith) hs]
    linarith
  have hrest : 2 * β / N + 4 / s ≤ (2 - β) * s / N := by
    field_simp
    nlinarith only [hNle, mul_le_mul_of_nonneg_right hβ.le hs.le, hmax, hN]
  unfold spinLogRatio
  rw [show N + 2 - (2 * s + 2) = N - 2 * s by ring,
    show N + 2 + (2 * s + 2) = N + 2 * s + 4 by ring,
    show 2 * s + 2 + 1 = 2 * s + 3 by ring, show 2 * s + 2 - 1 = 2 * s + 1 by ring]
  dsimp only [x] at hl
  linear_combination 2 * h₁ + 2 * h₂ + 2 * h₃ + 2 * hl + hm' + hrest

/-- The actual consecutive moment summands contract above the threshold in Lemma F.17. -/
theorem spinOrdinalMoment_step {n : ℕ+} {β : ℝ} (hβ : β < 2) {i : ℕ}
    (hi : i < (n : ℕ) / 2) (hm : 8 * Real.sqrt (n / (2 - β)) ≤ spinOrdinalValue n i) :
    spinOrdinalMoment n β (i + 1) ≤
      (1 + (2 - β) * spinOrdinalValue n i / n)⁻¹ * spinOrdinalMoment n β i := by
  let s := spinOrdinalValue n i
  let x := (2 - β) * s / n
  have hN : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hδ := sub_pos.mpr hβ
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hm
  have hmax : 2 * s < (n : ℝ) := by
    have hj := twiceSectorSpin_add n (spinLevelFromBottom n i)
    change 2 * ((n : ℕ) / 2 - i) + _ = _ at hj
    have hh : twiceSectorSpin n (spinLevelFromBottom n i) < (n : ℕ) := by omega
    dsimp [s]
    rw [spinOrdinalValue_eq n hi.le]
    linarith [(show (twiceSectorSpin n (spinLevelFromBottom n i) : ℝ) < n by exact_mod_cast hh)]
  have hs' : 0 < s + 1 := by linarith
  have hlog := spinOrdinal_log_decay hN hβ hs hmax hm
  have hp := log_spinProbability_sub_log n β (spinLevelFromBottom n (i + 1))
    (spinLevelFromBottom n i) (by dsimp [spinLevelFromBottom]; omega)
  change Real.log (spinOrdinalMass n β (i + 1)) - Real.log (spinOrdinalMass n β i) = _ at hp
  have hlabel : (twiceSectorSpin n (spinLevelFromBottom n i) : ℝ) = 2 * s := by
    dsimp only [s]
    rw [spinOrdinalValue_eq n hi.le]
    ring
  rw [hlabel] at hp
  have hmass : Real.log (spinOrdinalMoment n β (i + 1)) - Real.log (spinOrdinalMoment n β i)
      ≤ -x := by
    rw [spinOrdinalMoment, spinOrdinalMoment, spinOrdinalValue_succ]
    change Real.log ((s + 1) ^ 2 * _) - Real.log (s ^ 2 * _) ≤ _
    rw [Real.log_mul (by positivity) (spinOrdinalMass_pos ..).ne',
      Real.log_mul (by positivity) (spinOrdinalMass_pos ..).ne', Real.log_pow, Real.log_pow]
    dsimp only [x]
    push_cast
    rw [neg_mul, neg_div] at hlog
    linarith only [hp, hlog]
  have hM : 0 < spinOrdinalMoment n β i := mul_pos (pow_pos hs 2) (spinOrdinalMass_pos ..)
  have hM' : 0 < spinOrdinalMoment n β (i + 1) := by
    rw [spinOrdinalMoment, spinOrdinalValue_succ]
    exact mul_pos (pow_pos hs' 2) (spinOrdinalMass_pos ..)
  have hx : 0 < x := div_pos (mul_pos hδ hs) hN
  have hE := Real.exp_le_exp.mpr hmass
  rw [Real.exp_sub, Real.exp_log hM', Real.exp_log hM, Real.exp_neg] at hE
  apply (div_le_iff₀ hM).mp
  refine hE.trans (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < 1 + x) |>.mpr ?_)
  linarith only [Real.add_one_le_exp x]

/-- Lemma F.17. Each sum ends at maximal physical spin, as its Gibbs weight vanishes
beyond that endpoint. The two bounds have the constants in the paper. -/
theorem spinOrdinalMoment_tail {n : ℕ+} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β < 2)
    {i : ℕ} (hi : i ≤ (n : ℕ) / 2)
    (hm : 8 * Real.sqrt (n / (2 - β)) ≤ spinOrdinalValue n i) :
    let s := spinOrdinalValue n i
    let A := spinOrdinalMoment n β
    let T := range ((n : ℕ) / 2 + 1 - i)
    (∑ d ∈ T, A (i + d)) ≤ 4 * n / (s * (2 - β)) * A i ∧
      (∑ d ∈ T, (d : ℝ) * A (i + d)) ≤ 16 * (n : ℝ) ^ 2 / (s ^ 2 * (2 - β) ^ 2) * A i := by
  let s := spinOrdinalValue n i
  let A := spinOrdinalMoment n β
  let T := range ((n : ℕ) / 2 + 1 - i)
  let x := (2 - β) * s / n
  let q := (1 + x)⁻¹
  have hN : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hδ := sub_pos.mpr hβ
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hm
  have hx : 0 < x := div_pos (mul_pos hδ hs) hN
  have hsmax : s * 2 ≤ (n : ℝ) := by
    dsimp only [s]
    rw [spinOrdinalValue_eq n hi, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact_mod_cast (show twiceSectorSpin n (spinLevelFromBottom n i) ≤ (n : ℕ) by
      have := twiceSectorSpin_add n (spinLevelFromBottom n i)
      omega)
  have hx' : x ≤ 1 := (div_le_one hN).mpr (by nlinarith [mul_nonneg hβ₀ hs.le])
  have hq : 0 < q := inv_pos.mpr (by linarith)
  have hq' : q < 1 := (inv_lt_one₀ (by linarith : 0 < 1 + x)).mpr (by linarith)
  have hpow (d : ℕ) (hd : i + d ≤ (n : ℕ) / 2) : A (i + d) ≤ q ^ d * A i := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hmono : s ≤ spinOrdinalValue n (i + d) := by
        dsimp [s, spinOrdinalValue]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) d]
      have he := spinOrdinalMoment_step hβ (show i + d < (n : ℕ) / 2 by omega) (hm.trans hmono)
      have hqstep : (1 + (2 - β) * spinOrdinalValue n (i + d) / n)⁻¹ ≤ q := by
        apply inv_anti₀ (by linarith : 0 < 1 + x)
        dsimp only [x]
        gcongr
      calc
        A (i + (d + 1)) ≤ _ := he
        _ ≤ q * A (i + d) := mul_le_mul_of_nonneg_right hqstep (spinOrdinalMoment_nonneg ..)
        _ ≤ q * (q ^ d * A i) := mul_le_mul_of_nonneg_left (ih (by omega)) hq.le
        _ = _ := by rw [pow_succ']; ring
  have hT (d : ℕ) (hd : d ∈ T) : i + d ≤ (n : ℕ) / 2 := by
    have := mem_range.mp hd
    omega
  have hform : 1 - q = x / (1 + x) := by
    dsimp [q]
    field_simp
    ring
  have hfirst : (1 - q)⁻¹ ≤ 4 * n / (s * (2 - β)) := by
    rw [hform, inv_div]
    have he : 4 * (n : ℝ) / (s * (2 - β)) = 4 / x := by dsimp [x]; field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hx.le
  have hsecond : q / (1 - q) ^ 2 ≤ 16 * (n : ℝ) ^ 2 / (s ^ 2 * (2 - β) ^ 2) := by
    rw [hform]
    have he : 16 * (n : ℝ) ^ 2 / (s ^ 2 * (2 - β) ^ 2) = 16 / x ^ 2 := by
      dsimp [x]
      field_simp
    rw [he]
    change (1 + x)⁻¹ / (x / (1 + x)) ^ 2 ≤ _
    field_simp
    nlinarith only [hx', hx, mul_nonneg hx.le (sub_nonneg.mpr hx')]
  constructor
  · calc
      _ ≤ ∑ d ∈ T, q ^ d * A i := sum_le_sum fun d hd ↦ hpow d (hT d hd)
      _ = (∑ d ∈ T, q ^ d) * A i := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((sum_le_hasSum T (fun d _ ↦ pow_nonneg hq.le d)
        (hasSum_geometric_of_lt_one hq.le hq')).trans hfirst) (spinOrdinalMoment_nonneg ..)
  · have hg := hasSum_coe_mul_geometric_of_norm_lt_one (r := q) (by
        rwa [Real.norm_eq_abs, abs_of_pos hq])
    calc
      _ ≤ ∑ d ∈ T, (d : ℝ) * (q ^ d * A i) := sum_le_sum fun d hd ↦
        mul_le_mul_of_nonneg_left (hpow d (hT d hd)) (Nat.cast_nonneg _)
      _ = (∑ d ∈ T, (d : ℝ) * q ^ d) * A i := by rw [sum_mul]; simp only [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((sum_le_hasSum T (fun d _ ↦
        mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hq.le _)) hg).trans hsecond)
        (spinOrdinalMoment_nonneg ..)

end

end Papers.arxiv_2607_21798

end

section

/- Released under the Apache 2.0 license. -/

namespace DaviesPort
open MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798

/-- The normalized projector trace realizes the paper's finite probability law. -/
theorem grid_spin_mass (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    piS β n (gridSpin n u) = spinProbability n β u := by
  rw [piS, Matrix.trace_mul_comm]
  exact gibbsMass_of_spin_multiplicities n (Spin.sum_Pi_grid n) (Spin.trace_Pi_grid n) β u

end DaviesPort

end

section

/- Released under the Apache 2.0 license. -/

/-! # The two weighted Gibbs tails on the ascending physical spin grid -/
namespace DaviesPort.WeightedTails
open MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798

private theorem ordinal_mem (n : ℕ+) (i : ℕ) (hi : i ≤ (n : ℕ) / 2) :
    spinOrdinalValue n i ∈ spins n := by
  rw [spinOrdinalValue_eq n hi]
  change gridSpin n (spinLevelFromBottom n i) ∈ spins n
  rw [gridSpin_eq]
  exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (spinLevelFromBottom n i).isLt, rfl⟩

private theorem mem_ordinal (n : ℕ+) (s : ℝ) (hs : s ∈ spins n) :
    ∃ i ≤ (n : ℕ) / 2, s = spinOrdinalValue n i := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
  have hlt := Finset.mem_range.mp hk
  let i := (n : ℕ) / 2 - k
  have hi : i ≤ (n : ℕ) / 2 := Nat.sub_le _ _
  refine ⟨i, hi, ?_⟩
  rw [spinOrdinalValue_eq n hi]
  change (n : ℝ) / 2 - k = gridSpin n (spinLevelFromBottom n i)
  rw [gridSpin_eq]
  have huv : (spinLevelFromBottom n i).val = k := by change (n : ℕ) / 2 - ((n : ℕ) / 2 - k) = k; omega
  rw [huv]

private theorem ordinal_le_iff (n : ℕ+) (i j : ℕ) :
    spinOrdinalValue n i ≤ spinOrdinalValue n j ↔ i ≤ j := by
  simp only [spinOrdinalValue, add_le_add_iff_right, Nat.cast_le]

private theorem tail_sum (n : ℕ+) (i : ℕ) (hi : i ≤ (n : ℕ) / 2) (f : ℝ → ℝ) :
    (∑ d ∈ Finset.range ((n : ℕ) / 2 + 1 - i), f (spinOrdinalValue n (i + d))) =
      ∑ l ∈ (spins n).filter (fun l ↦ spinOrdinalValue n i ≤ l), f l := by
  apply Finset.sum_bij (fun d _ ↦ spinOrdinalValue n (i + d))
  · intro d hd
    have := Finset.mem_range.mp hd
    exact Finset.mem_filter.mpr ⟨ordinal_mem n _ (by omega), (ordinal_le_iff ..).mpr (by omega)⟩
  · intro d _ e _ h
    have := (ordinal_le_iff ..).mp h.le
    have := (ordinal_le_iff ..).mp h.ge
    omega
  · intro s hs
    obtain ⟨hsm, hle⟩ := Finset.mem_filter.mp hs
    obtain ⟨j, hj, rfl⟩ := mem_ordinal n s hsm
    have := (ordinal_le_iff ..).mp hle
    exact ⟨j - i, Finset.mem_range.mpr (by omega), by rw [show i + (j - i) = j by omega]⟩
  · intros; rfl

private theorem moment_eq (n : ℕ+) (β : ℝ) (i : ℕ) (hi : i ≤ (n : ℕ) / 2) :
    spinOrdinalMoment n β i = spinOrdinalValue n i ^ 2 * piS β n (spinOrdinalValue n i) := by
  unfold spinOrdinalMoment spinOrdinalMass
  rw [spinOrdinalValue_eq n hi]
  change _ = _ * piS β n (gridSpin n (spinLevelFromBottom n i))
  rw [grid_spin_mass]

/-- Lemma F.17 with both numerical constants on the exact physical spin grid. -/
theorem lemma_F_17 (β : ℝ) (hβ0 : 0 ≤ β) (hβ2 : β < 2) (n : ℕ) (hn : 1 ≤ n) (s : ℝ)
    (hs : s ∈ spins n) (hsm : 8 * Real.sqrt (n / (2 - β)) ≤ s) :
    ∑ l ∈ (spins n).filter (fun l => s ≤ l), l ^ 2 * piS β n l ≤
        4 * n / (s * (2 - β)) * (s ^ 2 * piS β n s) ∧
    ∑ l ∈ (spins n).filter (fun l => s ≤ l), (l - s) * (l ^ 2 * piS β n l) ≤
        16 * n ^ 2 / (s ^ 2 * (2 - β) ^ 2) * (s ^ 2 * piS β n s) := by
  let N : ℕ+ := ⟨n, hn⟩
  obtain ⟨i, hi, rfl⟩ := mem_ordinal N s hs
  have h := spinOrdinalMoment_tail hβ0 hβ2 hi hsm
  dsimp only at h
  rw [moment_eq N β i hi] at h
  have hi' : ∀ d ∈ Finset.range (n / 2 + 1 - i), i + d ≤ n / 2 := by
    intro d hd; have := Finset.mem_range.mp hd; change i ≤ n / 2 at hi; omega
  have diff (d : ℕ) : spinOrdinalValue N (i + d) - spinOrdinalValue N i = d := by
    simp [spinOrdinalValue]
  constructor
  · refine (tail_sum N i hi (fun l ↦ l ^ 2 * piS β N l)).symm.le.trans ?_
    exact (Finset.sum_congr rfl (fun d hd ↦ (moment_eq N β _ (hi' d hd)).symm)).le.trans h.1
  · refine (tail_sum N i hi (fun l ↦ (l - spinOrdinalValue N i) * (l ^ 2 * piS β N l))).symm.le.trans ?_
    refine (Finset.sum_congr rfl (fun d hd ↦ ?_)).le.trans h.2
    rw [diff, moment_eq N β _ (hi' d hd)]

end DaviesPort.WeightedTails

end

open MFHeisGibbs DaviesMFHeis

theorem solution (β : ℝ) (hβ0 : 0 ≤ β) (hβ2 : β < 2) (n : ℕ) (hn : 1 ≤ n) (s : ℝ)
    (hs : s ∈ spins n) (hsm : 8 * Real.sqrt (n / (2 - β)) ≤ s) :
    ∑ l ∈ (spins n).filter (fun l => s ≤ l), l ^ 2 * piS β n l ≤
        4 * n / (s * (2 - β)) * (s ^ 2 * piS β n s) ∧
    ∑ l ∈ (spins n).filter (fun l => s ≤ l), (l - s) * (l ^ 2 * piS β n l) ≤
        16 * n ^ 2 / (s ^ 2 * (2 - β) ^ 2) * (s ^ 2 * piS β n s) := DaviesPort.WeightedTails.lemma_F_17 β hβ0 hβ2 n hn s hs hsm
