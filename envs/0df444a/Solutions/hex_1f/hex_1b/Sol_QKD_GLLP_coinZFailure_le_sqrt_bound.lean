-- Prove2me | solution 1 for QKD.GLLP.coinZFailure_le_sqrt_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:34:55.954359+00:00
-- url     : https://prove2.me/submissions/2ad2ddcd-1814-430f-9376-b665fbd7ab17

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms Finset
open QAlgorithms.Papers.Independent.Intake100.P99
open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cauchy–Schwarz for the entries of a positive semidefinite matrix. -/
theorem psd_norm_sq_le {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
  classical
  have hA0 : 0 ≤ (M i i).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := i))).1
  have hB0 : 0 ≤ (M j j).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := j))).1
  have hjj_im : (M j j).im = 0 := by
    have := (Complex.le_def.mp (hM.diag_nonneg (i := j))).2
    simpa using this.symm
  have hii_im : (M i i).im = 0 := by
    have := (Complex.le_def.mp (hM.diag_nonneg (i := i))).2
    simpa using this.symm
  have hji : M j i = (starRingEnd ℂ) (M i j) := by
    have h := hM.1.apply j i
    simpa using h.symm
  have hnorm : ‖M i j‖ ^ 2 = (M i j).re ^ 2 + (M i j).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have key : ∀ t : ℝ,
      0 ≤ ((M i j).re ^ 2 + (M i j).im ^ 2) * (M i i).re
        - 2 * t * ((M i j).re ^ 2 + (M i j).im ^ 2) + t ^ 2 * (M j j).re := by
    intro t
    have hS := (hM.submatrix ![i, j]).dotProduct_mulVec_nonneg ![M i j, -(t : ℂ)]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def] at hS
    rw [hji] at hS
    have hre := (Complex.le_def.mp hS).1
    simp only [Complex.zero_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im] at hre
    nlinarith [hre, hii_im, hjj_im]
  rw [hnorm]
  set p : ℝ := (M i j).re ^ 2 + (M i j).im ^ 2 with hp
  have hp0 : 0 ≤ p := by positivity
  rcases eq_or_lt_of_le hp0 with hzero | hpos
  · nlinarith [mul_nonneg hA0 hB0]
  · rcases eq_or_lt_of_le hB0 with hB00 | hBpos
    · exfalso
      have h1 := key ((M i i).re / 2 + 1)
      rw [← hB00] at h1
      nlinarith [h1, hpos]
    · have h1 := key (p / (M j j).re)
      have h4 : 0 ≤ (p * (M i i).re - 2 * (p / (M j j).re) * p
          + (p / (M j j).re) ^ 2 * (M j j).re) * (M j j).re := mul_nonneg h1 hB0
      have h5 : (p * (M i i).re - 2 * (p / (M j j).re) * p
          + (p / (M j j).re) ^ 2 * (M j j).re) * (M j j).re
          = p * ((M i i).re * (M j j).re) - p ^ 2 := by
        field_simp
        ring
      rw [h5] at h4
      by_contra hcon
      push_neg at hcon
      nlinarith [h4, hpos, mul_lt_mul_of_pos_left hcon hpos]


/-- A PSD matrix with a vanishing diagonal entry has a vanishing row. -/
theorem psd_apply_eq_zero {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {i : ι}
    (hi : (M i i).re = 0) (j : ι) : M i j = 0 := by
  have h := psd_norm_sq_le hM i j
  rw [hi, zero_mul] at h
  have : ‖M i j‖ = 0 := by nlinarith [norm_nonneg (M i j), sq_nonneg ‖M i j‖]
  simpa using this

/-- Entries of a PSD matrix are bounded via the square roots of the diagonal. -/
theorem psd_norm_le_sqrt {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ≤ Real.sqrt ((M i i).re) * Real.sqrt ((M j j).re) := by
  have h := psd_norm_sq_le hM i j
  have hA : 0 ≤ (M i i).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := i))).1
  have hB : 0 ≤ (M j j).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := j))).1
  have hrhs : Real.sqrt ((M i i).re) * Real.sqrt ((M j j).re)
      = Real.sqrt ((M i i).re * (M j j).re) := (Real.sqrt_mul hA _).symm
  rw [hrhs]
  calc ‖M i j‖ = Real.sqrt (‖M i j‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := Real.sqrt_le_sqrt h


noncomputable def sgn (b : Bool) : ℂ := if b then -1 else 1

theorem sgn_add (x y : Bool) : sgn (x + y) = sgn x * sgn y := by
  rw [Bool.add_eq_xor]; cases x <;> cases y <;> simp [sgn]

theorem sgn_sum {n : ℕ} (s : Finset (Fin n)) (b : Fin n → Bool) :
    sgn (∑ k ∈ s, b k) = ∏ k ∈ s, sgn (b k) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [sgn]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, ← ih, sgn_add]

theorem dotBits_comm {n : ℕ} (i j : Qubits n) : dotBits i j = dotBits j i := by
  simp only [dotBits]
  exact Finset.sum_congr rfl fun k _ => Bool.and_comm _ _

theorem dotBits_add_right {n : ℕ} (i j l : Qubits n) :
    dotBits i j + dotBits i l = dotBits i (fun k => j k + l k) := by
  simp only [dotBits]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.add_eq_xor]
  cases i k <;> cases j k <;> cases l k <;> simp

theorem sum_sgn_dotBits {n : ℕ} (m : Qubits n) :
    ∑ i : Qubits n, sgn (dotBits i m) = if m = (fun _ => false) then (2 ^ n : ℂ) else 0 := by
  classical
  have hstep : ∀ i : Qubits n, sgn (dotBits i m) = ∏ k : Fin n, sgn (i k && m k) := by
    intro i; rw [dotBits, sgn_sum]
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  rw [← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => (Finset.univ : Finset Bool))
      (fun (k : Fin n) (b : Bool) => sgn (b && m k))]
  by_cases hm : m = (fun _ => false)
  · subst hm; simp [sgn]
  · rw [if_neg hm]
    obtain ⟨k, hk⟩ : ∃ k, m k = true := by
      by_contra h
      push_neg at h
      exact hm (funext fun k => by simpa using h k)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, sgn])

theorem hadamardN_apply (n : ℕ) (j i : Qubits n) :
    hadamardN n j i = sgn (dotBits i j) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) := by
  simp only [hadamardN, Matrix.of_apply, sgn]
  by_cases h : dotBits i j <;> simp [h]

theorem coeff_sq (n : ℕ) : ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) ^ 2 * (2 ^ n : ℂ) = 1 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (((Real.sqrt 2)⁻¹ ^ n : ℝ)) ^ 2 = ((2:ℝ) ^ n)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, h2, ← inv_pow]
  have hc : ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) ^ 2 = (((((Real.sqrt 2)⁻¹ ^ n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, hr]; push_cast; field_simp

/-- The `n`-fold Hadamard transform is its own inverse. -/
theorem hadamardN_mul_self (n : ℕ) : hadamardN n * hadamardN n = 1 := by
  ext j l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ i : Qubits n, hadamardN n j i * hadamardN n i l
      = sgn (dotBits i (fun k => j k + l k)) * ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) ^ 2 := by
    intro i
    simp only [hadamardN_apply, dotBits_comm l i]
    rw [← dotBits_add_right i j l, sgn_add]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, sum_sgn_dotBits]
  by_cases hjl : j = l
  · subst hjl
    have hz : (fun k => j k + j k) = (fun _ : Fin n => false) := by
      funext k; simp only [Bool.add_eq_xor]; cases j k <;> simp
    rw [hz, if_pos rfl, if_pos rfl, mul_comm]
    exact coeff_sq n
  · have hne : (fun k => j k + l k) ≠ (fun _ : Fin n => false) := by
      intro h
      apply hjl
      funext k
      have hk := congrFun h k
      simp only [Bool.add_eq_xor] at hk
      cases hjk : j k <;> cases hlk : l k <;> simp [hjk, hlk] at hk ⊢
    rw [if_neg hne, if_neg hjl, zero_mul]

/-- The `n`-fold Hadamard transform is Hermitian. -/
theorem hadamardN_isHermitian (n : ℕ) : (hadamardN n).IsHermitian := by
  ext j i
  simp only [Matrix.conjTranspose_apply, hadamardN_apply, dotBits_comm i j]
  rw [star_mul', ← Complex.conj_conj (sgn (dotBits j i))]
  simp only [sgn]
  by_cases h : dotBits j i <;> simp [h, Complex.conj_ofReal]

/-- The `n`-fold Hadamard transform is unitary. -/
theorem hadamardN_conjTranspose_mul_self (n : ℕ) :
    (hadamardN n)ᴴ * hadamardN n = 1 := by
  rw [(hadamardN_isHermitian n).eq, hadamardN_mul_self]


theorem hadamardN_norm (n : ℕ) (j i : Qubits n) :
    ‖hadamardN n j i‖ = ((Real.sqrt 2)⁻¹ ^ n : ℝ) := by
  have hc : (0:ℝ) ≤ ((Real.sqrt 2)⁻¹ ^ n) := by positivity
  simp only [hadamardN, Matrix.of_apply]
  by_cases h : dotBits i j <;>
    simp [h, Complex.norm_real, abs_of_nonneg hc, abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- Gottesman–Chuang, Appendix A, the per-string bound: if `σ` is a state supported on a set `S`
of computational basis strings, then every diagonal entry of its Hadamard conjugate is at most
`|S| / 2 ^ n`. -/
theorem densityProb_hadamardConj_le' (n : ℕ) (σ : Matrix (Qubits n) (Qubits n) ℂ)
    (hσpsd : σ.PosSemidef) (htr : ∑ x, (σ x x).re ≤ 1) (S : Finset (Qubits n))
    (hsupp : ∀ x ∉ S, (σ x x).re = 0) (z : Qubits n) :
    densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z ≤ (S.card : ℝ) / 2 ^ n := by
  classical
  set c : ℝ := ((Real.sqrt 2)⁻¹ ^ n) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hcsq : c * c = ((2:ℝ) ^ n)⁻¹ := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hcdef, ← pow_two, ← pow_mul, mul_comm, pow_mul, inv_pow, h2, ← inv_pow]
  -- entries outside the support vanish
  have hzero : ∀ x y, x ∉ S → σ x y = 0 := fun x y hx => psd_apply_eq_zero hσpsd (hsupp x hx) y
  have hzero' : ∀ x y, y ∉ S → σ x y = 0 := by
    intro x y hy
    have h1 := psd_apply_eq_zero hσpsd (hsupp y hy) x
    have h2 := hσpsd.1.apply x y
    rw [h1] at h2
    simpa using h2.symm
  -- diagonal entries are nonnegative reals summing to one
  have hdiag0 : ∀ x, 0 ≤ (σ x x).re := fun x => by
    simpa using (Complex.le_def.mp (hσpsd.diag_nonneg (i := x))).1
  -- expand the diagonal entry of the conjugate
  have hexp : (hadamardN n * σ * (hadamardN n)ᴴ) z z
      = ∑ y, (∑ x, hadamardN n z x * σ x y) * hadamardN n y z := by
    rw [(hadamardN_isHermitian n).eq, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_apply]
  have hbound : ‖(hadamardN n * σ * (hadamardN n)ᴴ) z z‖ ≤ (S.card : ℝ) / 2 ^ n := by
    rw [hexp]
    calc ‖∑ y, (∑ x, hadamardN n z x * σ x y) * hadamardN n y z‖
        ≤ ∑ y, ‖(∑ x, hadamardN n z x * σ x y) * hadamardN n y z‖ := norm_sum_le _ _
      _ ≤ ∑ y, (∑ x, c * ‖σ x y‖) * c := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [norm_mul, hadamardN_norm]
          refine mul_le_mul_of_nonneg_right ?_ hc0
          calc ‖∑ x, hadamardN n z x * σ x y‖ ≤ ∑ x, ‖hadamardN n z x * σ x y‖ := norm_sum_le _ _
            _ = ∑ x, c * ‖σ x y‖ := by
                exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, hadamardN_norm]
      _ = (c * c) * ∑ y, ∑ x, ‖σ x y‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum]
          ring
      _ ≤ (c * c) * (S.card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          -- restrict to the support and apply Cauchy-Schwarz
          have hrestrict : ∑ y, ∑ x, ‖σ x y‖ = ∑ y ∈ S, ∑ x ∈ S, ‖σ x y‖ := by
            rw [← Finset.sum_subset (Finset.subset_univ S)
              (fun y _ hy => by simp [hzero' _ y hy])]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ S)
              (fun x _ hx => by simp [hzero x y hx])]
          rw [hrestrict]
          calc ∑ y ∈ S, ∑ x ∈ S, ‖σ x y‖
              ≤ ∑ y ∈ S, ∑ x ∈ S, Real.sqrt ((σ x x).re) * Real.sqrt ((σ y y).re) :=
                Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => psd_norm_le_sqrt hσpsd x y
            _ = (∑ x ∈ S, Real.sqrt ((σ x x).re)) * (∑ y ∈ S, Real.sqrt ((σ y y).re)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul]; ring
            _ = (∑ x ∈ S, Real.sqrt ((σ x x).re)) ^ 2 := by ring
            _ ≤ (S.card : ℝ) * ∑ x ∈ S, (Real.sqrt ((σ x x).re)) ^ 2 :=
                sq_sum_le_card_mul_sum_sq
            _ = (S.card : ℝ) * ∑ x ∈ S, (σ x x).re := by
                congr 1
                exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hdiag0 x)
            _ ≤ (S.card : ℝ) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  (fun x _ _ => hdiag0 x)) htr
            _ = (S.card : ℝ) := mul_one _
      _ = (S.card : ℝ) / 2 ^ n := by rw [hcsq]; ring
  calc densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z
      = ((hadamardN n * σ * (hadamardN n)ᴴ) z z).re := rfl
    _ ≤ ‖(hadamardN n * σ * (hadamardN n)ᴴ) z z‖ := Complex.re_le_norm _
    _ ≤ (S.card : ℝ) / 2 ^ n := hbound



/-- For a Hermitian matrix the sesquilinear form is conjugate-symmetric. -/
theorem herm_form_symm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v w : ι → ℂ) :
    star w ⬝ᵥ (M *ᵥ v) = (starRingEnd ℂ) (star v ⬝ᵥ (M *ᵥ w)) := by
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Pi.star_apply, RCLike.star_def,
    Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h := hM.apply y x
  simp only [RCLike.star_def] at h
  rw [← h]
  ring

/-- Cauchy–Schwarz for the sesquilinear form of a positive semidefinite matrix. -/
theorem psd_form_cauchy_schwarz {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (v w : ι → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ w)‖ ^ 2
      ≤ (star v ⬝ᵥ (M *ᵥ v)).re * (star w ⬝ᵥ (M *ᵥ w)).re := by
  classical
  set β : ℂ := star v ⬝ᵥ (M *ᵥ w) with hβ
  set Qv : ℝ := (star v ⬝ᵥ (M *ᵥ v)).re with hQv
  set Qw : ℝ := (star w ⬝ᵥ (M *ᵥ w)).re with hQw
  have hQv0 : 0 ≤ Qv := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg v)).1
  have hQw0 : 0 ≤ Qw := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg w)).1
  have hQvC : star v ⬝ᵥ (M *ᵥ v) = (Qv : ℂ) := by
    have him := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg v)).2
    simp only [Complex.zero_im] at him
    exact Complex.ext rfl (by simpa [hQv] using him.symm)
  have hQwC : star w ⬝ᵥ (M *ᵥ w) = (Qw : ℂ) := by
    have him := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg w)).2
    simp only [Complex.zero_im] at him
    exact Complex.ext rfl (by simpa [hQw] using him.symm)
  have hsymm : star w ⬝ᵥ (M *ᵥ v) = (starRingEnd ℂ) β := herm_form_symm hM.1 v w
  have key : ∀ t : ℝ, 0 ≤ ‖β‖ ^ 2 * Qv - 2 * t * ‖β‖ ^ 2 + t ^ 2 * Qw := by
    intro t
    have h := hM.dotProduct_mulVec_nonneg (β • v + (-(t : ℂ)) • w)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, star_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, star_smul, smul_eq_mul,
      RCLike.star_def] at h
    rw [hQvC, hQwC, hsymm, ← hβ] at h
    have hmul : (starRingEnd ℂ) β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hid : β * ((starRingEnd ℂ) β * (Qv : ℂ) + (starRingEnd ℂ) (-(t : ℂ)) * (starRingEnd ℂ) β)
        + (-(t : ℂ)) * ((starRingEnd ℂ) β * β + (starRingEnd ℂ) (-(t : ℂ)) * (Qw : ℂ))
        = ((‖β‖ ^ 2 * Qv - 2 * t * ‖β‖ ^ 2 + t ^ 2 * Qw : ℝ) : ℂ) := by
      rw [show (starRingEnd ℂ) (-(t : ℂ)) = -(t : ℂ) from by simp [Complex.conj_ofReal]]
      have hre : β * ((starRingEnd ℂ) β * (Qv : ℂ) + -(t : ℂ) * (starRingEnd ℂ) β)
          + (-(t : ℂ)) * ((starRingEnd ℂ) β * β + -(t : ℂ) * (Qw : ℂ))
          = ((starRingEnd ℂ) β * β) * ((Qv : ℂ) - 2 * (t : ℂ)) + (t : ℂ) ^ 2 * (Qw : ℂ) := by
        ring
      rw [hre, hmul]
      push_cast
      ring
    rw [hid] at h
    exact_mod_cast h
  rcases eq_or_lt_of_le (sq_nonneg ‖β‖) with hzero | hpos
  · nlinarith [mul_nonneg hQv0 hQw0]
  · rcases eq_or_lt_of_le hQw0 with hQw00 | hQwpos
    · exfalso
      have h1 := key (Qv / 2 + 1)
      rw [← hQw00] at h1
      nlinarith [h1, hpos]
    · have h1 := key (‖β‖ ^ 2 / Qw)
      have h4 : 0 ≤ (‖β‖ ^ 2 * Qv - 2 * (‖β‖ ^ 2 / Qw) * ‖β‖ ^ 2
          + (‖β‖ ^ 2 / Qw) ^ 2 * Qw) * Qw := mul_nonneg h1 hQw0
      have h5 : (‖β‖ ^ 2 * Qv - 2 * (‖β‖ ^ 2 / Qw) * ‖β‖ ^ 2
          + (‖β‖ ^ 2 / Qw) ^ 2 * Qw) * Qw = ‖β‖ ^ 2 * (Qv * Qw) - (‖β‖ ^ 2) ^ 2 := by
        field_simp
        ring
      rw [h5] at h4
      by_contra hcon
      push_neg at hcon
      nlinarith [h4, hpos, mul_lt_mul_of_pos_left hcon hpos]

/-- The quadratic form expands with a cross term. -/
theorem form_add {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (a b : ι → ℂ) :
    (star (a + b) ⬝ᵥ (M *ᵥ (a + b))).re
      = (star a ⬝ᵥ (M *ᵥ a)).re + 2 * (star a ⬝ᵥ (M *ᵥ b)).re
        + (star b ⬝ᵥ (M *ᵥ b)).re := by
  simp only [Matrix.mulVec_add, dotProduct_add, star_add, add_dotProduct]
  rw [herm_form_symm hM a b]
  simp only [Complex.add_re, Complex.conj_re]
  ring

/-- The cross term is bounded by the geometric mean of the diagonal terms. -/
theorem form_re_le {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (a b : ι → ℂ) :
    (star a ⬝ᵥ (M *ᵥ b)).re
      ≤ Real.sqrt ((star a ⬝ᵥ (M *ᵥ a)).re) * Real.sqrt ((star b ⬝ᵥ (M *ᵥ b)).re) := by
  have hcs := psd_form_cauchy_schwarz hM a b
  have h1 : (star a ⬝ᵥ (M *ᵥ b)).re ≤ ‖star a ⬝ᵥ (M *ᵥ b)‖ := Complex.re_le_norm _
  have hA : 0 ≤ (star a ⬝ᵥ (M *ᵥ a)).re := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg a)).1
  have hB : 0 ≤ (star b ⬝ᵥ (M *ᵥ b)).re := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg b)).1
  have h2 : ‖star a ⬝ᵥ (M *ᵥ b)‖
      ≤ Real.sqrt ((star a ⬝ᵥ (M *ᵥ a)).re * (star b ⬝ᵥ (M *ᵥ b)).re) := by
    calc ‖star a ⬝ᵥ (M *ᵥ b)‖ = Real.sqrt (‖star a ⬝ᵥ (M *ᵥ b)‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _)]
      _ ≤ _ := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_mul hA] at h2
  linarith

theorem form_conj (A M : Matrix ι ι ℂ) (v : ι → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) = star v ⬝ᵥ ((Aᴴ * M * A) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The diagonal entry of a Hadamard-conjugated matrix as a quadratic form. -/
theorem densityProb_as_form (n : ℕ) (M : Matrix (Qubits n) (Qubits n) ℂ) (z : Qubits n) :
    densityProb (hadamardN n * M * (hadamardN n)ᴴ) z
      = (star (fun x => hadamardN n x z) ⬝ᵥ (M *ᵥ (fun x => hadamardN n x z))).re := by
  have hH := hadamardN_isHermitian n
  have hcc : ∀ a b : Qubits n, (starRingEnd ℂ) (hadamardN n a b) = hadamardN n b a := by
    intro a b
    simpa using hH.apply b a
  have key : (hadamardN n * M * (hadamardN n)ᴴ) z z
      = star (fun x => hadamardN n x z) ⬝ᵥ (M *ᵥ (fun x => hadamardN n x z)) := by
    rw [Matrix.mul_apply]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
      Matrix.conjTranspose_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hcc, hcc]
    ring
  show ((hadamardN n * M * (hadamardN n)ᴴ) z z).re = _
  rw [key]

/-- **Leakage bound.** If a state is only approximately supported on `S` — the diagonal weight
outside `S` being `η` — then the probability that its Hadamard rotation lands in `B` exceeds the
exactly-supported bound by at most the cross terms: `√p ≤ √(|B||S|/2ⁿ) + √η`. -/
theorem leakage_bound (n : ℕ) (σ : Matrix (Qubits n) (Qubits n) ℂ) (hσ : IsDensityMatrix σ)
    (S B : Finset (Qubits n)) :
    ∑ z ∈ B, densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z
      ≤ (Real.sqrt ((B.card : ℝ) * ((S.card : ℝ) / 2 ^ n))
          + Real.sqrt (∑ x ∈ Sᶜ, (σ x x).re)) ^ 2 := by
  classical
  set d : Qubits n → ℂ := fun x => if x ∈ S then 1 else 0 with hd
  set e : Qubits n → ℂ := fun x => if x ∈ S then 0 else 1 with he
  set D : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal d with hD
  set E : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal e with hE
  set v : Qubits n → Qubits n → ℂ := fun z x => hadamardN n x z with hv
  set a : Qubits n → ℝ := fun z => (star (D *ᵥ v z) ⬝ᵥ (σ *ᵥ (D *ᵥ v z))).re with ha
  set b : Qubits n → ℝ := fun z => (star (E *ᵥ v z) ⬝ᵥ (σ *ᵥ (E *ᵥ v z))).re with hb
  set cr : Qubits n → ℝ := fun z => (star (D *ᵥ v z) ⬝ᵥ (σ *ᵥ (E *ᵥ v z))).re with hcr
  -- the two masked matrices
  have hDh : Dᴴ = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [hd, hx]
  have hEh : Eᴴ = E := by
    rw [hE, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [he, hx]
  have hsplit : ∀ z, v z = (D *ᵥ v z) + (E *ᵥ v z) := by
    intro z
    funext x
    simp only [Pi.add_apply, hD, hE, Matrix.mulVec_diagonal, hd, he]
    by_cases hx : x ∈ S <;> simp [hx]
  have hpsdD : (Dᴴ * σ * D).PosSemidef := hσ.1.conjTranspose_mul_mul_same D
  have hpsdE : (Eᴴ * σ * E).PosSemidef := hσ.1.conjTranspose_mul_mul_same E
  have hdiagD : ∀ x, ((Dᴴ * σ * D) x x).re = if x ∈ S then (σ x x).re else 0 := by
    intro x
    rw [hDh, hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hx : x ∈ S <;> simp [hd, hx]
  have hdiagE : ∀ x, ((Eᴴ * σ * E) x x).re = if x ∈ S then 0 else (σ x x).re := by
    intro x
    rw [hEh, hE, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hx : x ∈ S <;> simp [he, hx]
  have hdiag0 : ∀ x, 0 ≤ (σ x x).re := fun x =>
    (Complex.le_def.mp (hσ.1.diag_nonneg (i := x))).1
  have htr1 : ∑ x, (σ x x).re = 1 := by
    have : (σ.trace).re = (1 : ℂ).re := by rw [hσ.2]
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
  -- a z is the per-string quantity of the masked state
  have haD : ∀ z, a z = densityProb (hadamardN n * (Dᴴ * σ * D) * (hadamardN n)ᴴ) z := by
    intro z
    rw [densityProb_as_form, ha, ← form_conj]
  have hbE : ∀ z, b z = densityProb (hadamardN n * (Eᴴ * σ * E) * (hadamardN n)ᴴ) z := by
    intro z
    rw [densityProb_as_form, hb, ← form_conj]
  have habound : ∀ z, a z ≤ (S.card : ℝ) / 2 ^ n := by
    intro z
    rw [haD z]
    refine densityProb_hadamardConj_le' n _ hpsdD ?_ S ?_ z
    · calc ∑ x, ((Dᴴ * σ * D) x x).re = ∑ x, (if x ∈ S then (σ x x).re else 0) :=
            Finset.sum_congr rfl fun x _ => hdiagD x
        _ ≤ ∑ x, (σ x x).re := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : x ∈ S <;> simp [hx, hdiag0 x]
        _ = 1 := htr1
    · intro x hx
      rw [hdiagD x, if_neg hx]
  have ha0 : ∀ z, 0 ≤ a z := fun z =>
    (Complex.le_def.mp (hσ.1.dotProduct_mulVec_nonneg (D *ᵥ v z))).1
  have hb0 : ∀ z, 0 ≤ b z := fun z =>
    (Complex.le_def.mp (hσ.1.dotProduct_mulVec_nonneg (E *ᵥ v z))).1
  -- the leaked mass
  have hbsum : ∑ z ∈ B, b z ≤ ∑ x ∈ Sᶜ, (σ x x).re := by
    have h1 : ∑ z ∈ B, b z ≤ ∑ z : Qubits n, b z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun z _ _ => hb0 z)
    have h2 : ∑ z : Qubits n, b z = ((hadamardN n * (Eᴴ * σ * E) * (hadamardN n)ᴴ).trace).re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_congr rfl fun z _ => hbE z
    have h3 : (hadamardN n * (Eᴴ * σ * E) * (hadamardN n)ᴴ).trace = (Eᴴ * σ * E).trace := by
      rw [(hadamardN_isHermitian n).eq, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
        hadamardN_mul_self, Matrix.one_mul]
    have h4 : ((Eᴴ * σ * E).trace).re = ∑ x ∈ Sᶜ, (σ x x).re := by
      rw [Matrix.trace, Complex.re_sum]
      calc ∑ x : Qubits n, ((Eᴴ * σ * E) x x).re
          = ∑ x : Qubits n, (if x ∈ S then 0 else (σ x x).re) :=
            Finset.sum_congr rfl fun x _ => hdiagE x
        _ = ∑ x ∈ Sᶜ, (σ x x).re := by
            rw [← Finset.sum_compl_add_sum S]
            have h5 : ∑ x ∈ S, (if x ∈ S then (0:ℝ) else (σ x x).re) = 0 :=
              Finset.sum_eq_zero fun x hx => by simp [hx]
            have h6 : ∑ x ∈ Sᶜ, (if x ∈ S then (0:ℝ) else (σ x x).re)
                = ∑ x ∈ Sᶜ, (σ x x).re :=
              Finset.sum_congr rfl fun x hx => by simp [Finset.mem_compl.mp hx]
            rw [h5, h6, add_zero]
    rw [h2, h3, h4] at h1
    exact h1
  -- assemble
  set T : ℝ := (B.card : ℝ) * ((S.card : ℝ) / 2 ^ n) with hT
  set eta : ℝ := ∑ x ∈ Sᶜ, (σ x x).re with heta
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) n))
  have heta0 : 0 ≤ eta := Finset.sum_nonneg fun x _ => hdiag0 x
  have hasum : ∑ z ∈ B, a z ≤ T := by
    calc ∑ z ∈ B, a z ≤ ∑ _z ∈ B, ((S.card : ℝ) / 2 ^ n) := Finset.sum_le_sum fun z _ => habound z
      _ = T := by rw [Finset.sum_const, nsmul_eq_mul, hT]
  have hdecomp : ∀ z, densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z = a z + 2 * cr z + b z := by
    intro z
    rw [densityProb_as_form]
    have hvz : v z = (D *ᵥ v z) + (E *ᵥ v z) := hsplit z
    calc (star (v z) ⬝ᵥ (σ *ᵥ v z)).re
        = (star ((D *ᵥ v z) + (E *ᵥ v z)) ⬝ᵥ (σ *ᵥ ((D *ᵥ v z) + (E *ᵥ v z)))).re := by
          rw [← hvz]
      _ = a z + 2 * cr z + b z := form_add hσ.1.1 _ _
  have hcross : ∀ z, cr z ≤ Real.sqrt (a z) * Real.sqrt (b z) := fun z => form_re_le hσ.1 _ _
  have hCS := Real.sum_sqrt_mul_sqrt_le B ha0 hb0
  have hs1 : Real.sqrt (∑ z ∈ B, a z) ≤ Real.sqrt T := Real.sqrt_le_sqrt hasum
  have hs2 : Real.sqrt (∑ z ∈ B, b z) ≤ Real.sqrt eta := Real.sqrt_le_sqrt hbsum
  calc ∑ z ∈ B, densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z
      = ∑ z ∈ B, (a z + 2 * cr z + b z) := Finset.sum_congr rfl fun z _ => hdecomp z
    _ ≤ ∑ z ∈ B, (a z + 2 * (Real.sqrt (a z) * Real.sqrt (b z)) + b z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have := hcross z
        linarith
    _ = (∑ z ∈ B, a z) + 2 * (∑ z ∈ B, Real.sqrt (a z) * Real.sqrt (b z)) + (∑ z ∈ B, b z) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ T + 2 * (Real.sqrt T * Real.sqrt eta) + eta := by
        have hp1 : 0 ≤ Real.sqrt (∑ z ∈ B, a z) := Real.sqrt_nonneg _
        have hp2 : 0 ≤ Real.sqrt (∑ z ∈ B, b z) := Real.sqrt_nonneg _
        nlinarith [hasum, hbsum, hCS, hs1, hs2, hp1, hp2, Real.sqrt_nonneg T,
          Real.sqrt_nonneg eta]
    _ = (Real.sqrt T + Real.sqrt eta) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hT0, Real.sq_sqrt heta0]
        ring


theorem isDensityMatrix_conj {κ : Type*} [Fintype κ] [DecidableEq κ] {U ρ : Matrix κ κ ℂ}
    (hU : Uᴴ * U = 1) (hρ : IsDensityMatrix ρ) : IsDensityMatrix (U * ρ * Uᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, hρ.2]

/-- The leakage bound in the mission's own vocabulary: the Z-basis failure probability is
controlled by the X-basis failure probability and a pure count. -/
theorem coinZFailure_le_bridge (n : ℕ) (rho : Matrix (Qubits n) (Qubits n) ℂ)
    (hrho : IsDensityMatrix rho) (delta epsilon : ℝ) :
    coinZFailure rho delta epsilon
      ≤ (Real.sqrt
            (((Finset.univ.filter fun z : Qubits n =>
                (n : ℝ) * (entropyGap delta + epsilon)
                  ≤ |(n : ℝ) / 2 - (hammingWeight z : ℝ)|).card : ℝ)
              * (((Finset.univ.filter fun x : Qubits n =>
                    ¬ ((n : ℝ) * delta ≤ (hammingWeight x : ℝ))).card : ℝ) / 2 ^ n))
          + Real.sqrt (coinXFailure rho delta)) ^ 2 := by
  classical
  have hHh : (hadamardN n)ᴴ = hadamardN n := (hadamardN_isHermitian n).eq
  set sig : Matrix (Qubits n) (Qubits n) ℂ := hadamardN n * rho * (hadamardN n)ᴴ with hsig
  have hsigd : IsDensityMatrix sig :=
    isDensityMatrix_conj (hadamardN_conjTranspose_mul_self n) hrho
  have hback : hadamardN n * sig * (hadamardN n)ᴴ = rho := by
    rw [hsig, hHh]
    calc hadamardN n * (hadamardN n * rho * hadamardN n) * hadamardN n
        = (hadamardN n * hadamardN n) * rho * (hadamardN n * hadamardN n) := by
          simp only [Matrix.mul_assoc]
      _ = rho := by rw [hadamardN_mul_self, Matrix.one_mul, Matrix.mul_one]
  set S : Finset (Qubits n) :=
    Finset.univ.filter (fun x : Qubits n => ¬ ((n : ℝ) * delta ≤ (hammingWeight x : ℝ))) with hS
  set B : Finset (Qubits n) :=
    Finset.univ.filter (fun z : Qubits n =>
      (n : ℝ) * (entropyGap delta + epsilon)
        ≤ |(n : ℝ) / 2 - (hammingWeight z : ℝ)|) with hB
  have hZ : coinZFailure rho delta epsilon
      = ∑ z ∈ B, densityProb (hadamardN n * sig * (hadamardN n)ᴴ) z := by
    rw [hback, coinZFailure, hB, Finset.sum_filter, densityEvent]
  have hX : ∑ x ∈ Sᶜ, (sig x x).re = coinXFailure rho delta := by
    rw [coinXFailure, densityEvent, ← hsig]
    have hcompl : Sᶜ = Finset.univ.filter
        (fun x : Qubits n => (n : ℝ) * delta ≤ (hammingWeight x : ℝ)) := by
      rw [hS]
      ext x
      simp [Finset.mem_filter]
    rw [hcompl, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by first | rfl | congr 1
  rw [hZ, ← hX]
  exact leakage_bound n sig hsigd S B


theorem solution (n : ℕ) (rho : Matrix (Qubits n) (Qubits n) ℂ)
    (hrho : IsDensityMatrix rho) (delta epsilon : ℝ) :
    coinZFailure rho delta epsilon
      ≤ (Real.sqrt
            (((Finset.univ.filter fun z : Qubits n =>
                (n : ℝ) * (entropyGap delta + epsilon)
                  ≤ |(n : ℝ) / 2 - (hammingWeight z : ℝ)|).card : ℝ)
              * (((Finset.univ.filter fun x : Qubits n =>
                    ¬ ((n : ℝ) * delta ≤ (hammingWeight x : ℝ))).card : ℝ) / 2 ^ n))
          + Real.sqrt (coinXFailure rho delta)) ^ 2 :=
  coinZFailure_le_bridge n rho hrho delta epsilon

end
