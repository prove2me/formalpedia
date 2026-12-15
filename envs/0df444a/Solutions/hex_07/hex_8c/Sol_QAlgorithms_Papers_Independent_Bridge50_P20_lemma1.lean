-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P20.lemma1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:01:01.313369+00:00
-- url     : https://prove2.me/submissions/5a75a7fb-7e1b-4f31-8847-61b32114ca75

import Definitions.hex_2c.hex_57.Def_QAlgorithms_Papers_Independent_Bridge50_P20

noncomputable section

open QAlgorithms QAlgorithms.Entanglement
open QAlgorithms.Papers.Independent.Bridge50.P20
open QAlgorithms.Papers.Independent.Dependency50.P35 (maxRelative)
open QAlgorithms.Papers.Independent.Information100.P75 (mixedIdentity)
open QAlgorithms.Papers.Independent.Next46.P29 (zRotation)
open QAlgorithms.Papers.Independent.Support50.P11 (choiState)
open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

def pcS (b : Fin 2) : ℝ := if b = 0 then 1 else -1

def pcW (θ : ℝ) (b : Fin 2) : ℂ := Complex.exp (((θ * pcS b / 2 : ℝ) : ℂ) * Complex.I)

lemma pcW_star (θ : ℝ) (b : Fin 2) :
    star (pcW θ b) = Complex.exp (((-(θ * pcS b / 2) : ℝ) : ℂ) * Complex.I) := by
  rw [pcW, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

lemma pcW_norm (θ : ℝ) (b : Fin 2) : star (pcW θ b) * pcW θ b = 1 := by
  rw [pcW_star, pcW, ← Complex.exp_add]
  simp

lemma pcW_norm' (θ : ℝ) (b : Fin 2) : pcW θ b * star (pcW θ b) = 1 := by
  rw [mul_comm]; exact pcW_norm θ b

lemma pc_zRot_neg (θ : ℝ) : zRotation (-θ) = Matrix.diagonal (pcW θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zRotation, pcW, pcS] <;> ring_nf

lemma pc_zRot_pos (θ : ℝ) : zRotation θ = Matrix.diagonal (fun b => star (pcW θ b)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zRotation, pcW_star, pcS] <;> ring_nf

lemma pc_phaseUnitary (θ : ℝ) : phaseUnitary θ =
    Matrix.diagonal (fun x : Fin 2 × Fin 2 => pcW θ x.1 * star (pcW θ x.2)) := by
  rw [phaseUnitary, pc_zRot_neg, pc_zRot_pos]
  exact Matrix.diagonal_kronecker_diagonal _ _

lemma pc_phaseConjugate (θ : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x y) :
    phaseConjugate θ M x y =
      (pcW θ x.1 * star (pcW θ x.2)) * M x y * star (pcW θ y.1 * star (pcW θ y.2)) := by
  rw [phaseConjugate, pc_phaseUnitary, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rfl


def pcSZ (x : Fin 2 × Fin 2) : ℤ := (if x.1 = 0 then 1 else 0) - (if x.2 = 0 then 1 else 0)

lemma pcSZ_cast (x : Fin 2 × Fin 2) : ((pcSZ x : ℤ) : ℝ) = (pcS x.1 - pcS x.2) / 2 := by
  obtain ⟨a, b⟩ := x
  fin_cases a <;> fin_cases b <;> simp [pcSZ, pcS] <;> norm_num

lemma pcSZ_range (x y : Fin 2 × Fin 2) : -2 ≤ pcSZ x - pcSZ y ∧ pcSZ x - pcSZ y ≤ 2 := by
  unfold pcSZ; split_ifs <;> omega

lemma pc_phase (θ : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x y) :
    phaseConjugate θ M x y =
      Complex.exp (((pcSZ x - pcSZ y : ℤ) : ℂ) * Complex.I * θ) * M x y := by
  rw [pc_phaseConjugate, star_mul, star_star, pcW_star, pcW_star]
  simp only [pcW]
  have h : Complex.exp (((pcSZ x - pcSZ y : ℤ) : ℂ) * Complex.I * θ) =
      Complex.exp (((θ * pcS x.1 / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(θ * pcS x.2 / 2) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(θ * pcS y.1 / 2) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((θ * pcS y.2 / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hx := pcSZ_cast x
    have hy := pcSZ_cast y
    push_cast
    have hx' : ((pcSZ x : ℂ)) = ((pcS x.1 : ℂ) - pcS x.2) / 2 := by exact_mod_cast hx
    have hy' : ((pcSZ y : ℂ)) = ((pcS y.1 : ℂ) - pcS y.2) / 2 := by exact_mod_cast hy
    rw [hx', hy']; ring
  rw [h]; ring

lemma pc_int_exp (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * Complex.I * θ) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hc : (n : ℂ) * Complex.I ≠ 0 := by
      simp [hn, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring
    rw [this]; simp

lemma pc_twirl (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x y) :
    phaseTwirl M x y = if pcSZ x = pcSZ y then M x y else 0 := by
  simp only [phaseTwirl, pc_phase]
  rw [intervalIntegral.integral_mul_const, pc_int_exp]
  have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  by_cases h : pcSZ x = pcSZ y
  · simp [h, sub_self]; field_simp
  · have : pcSZ x - pcSZ y ≠ 0 := sub_ne_zero.mpr h
    simp [h, this]

lemma pc_sum4 (n : ℤ) (h1 : -2 ≤ n) (h2 : n ≤ 2) (h0 : n ≠ 0) :
    ∑ k : Fin 4, Complex.exp ((n : ℂ) * Complex.I * (((k : ℕ) : ℝ) * Real.pi / 2 : ℝ)) = 0 := by
  set q := Complex.exp ((n : ℂ) * Complex.I * (Real.pi / 2 : ℝ)) with hq
  have hk : ∀ k : ℕ, Complex.exp ((n : ℂ) * Complex.I * (((k : ℕ) : ℝ) * Real.pi / 2 : ℝ)) = q ^ k := by
    intro k
    rw [hq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [hk, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hq4 : q ^ 4 = 1 := by
    rw [hq, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring
  have hq1 : q ≠ 1 := by
    intro h
    rw [hq, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have : (n : ℂ) = 4 * m := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h3 : ((n : ℂ) - 4 * m) * (Real.pi * Complex.I) = 0 := by
        push_cast at hm
        linear_combination 2 * hm
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact sub_eq_zero.mp h4
      · exact absurd h4 (mul_ne_zero hpi Complex.I_ne_zero)
    have : n = 4 * m := by exact_mod_cast this
    omega
  have : (1 - q) * (q ^ 0 + q ^ 1 + q ^ 2 + q ^ (3 : ℕ)) = 0 := by
    have : (1 - q) * (q ^ 0 + q ^ 1 + q ^ 2 + q ^ (3 : ℕ)) = 1 - q ^ 4 := by ring
    rw [this, hq4, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h).symm hq1
  · simpa using h

lemma pc_twirl_discrete (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    phaseTwirl M = (1 / 4 : ℂ) • ∑ k : Fin 4, phaseConjugate (((k : ℕ) : ℝ) * Real.pi / 2) M := by
  ext x y
  rw [pc_twirl, Matrix.smul_apply, Matrix.sum_apply]
  simp only [pc_phase, ← Finset.sum_mul, smul_eq_mul]
  by_cases h : pcSZ x = pcSZ y
  · simp [h, Fin.sum_univ_four]
  · have hr := pcSZ_range x y
    rw [pc_sum4 (pcSZ x - pcSZ y) hr.1 hr.2 (sub_ne_zero.mpr h)]
    simp [h]

lemma pc_angle_mem (k : Fin 4) : (((k : ℕ) : ℝ) * Real.pi / 2) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have hk : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor
  · positivity
  · nlinarith [Real.pi_pos]

lemma pc_unitary (θ : ℝ) : (phaseUnitary θ)ᴴ * phaseUnitary θ = 1 := by
  rw [pc_phaseUnitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; funext x
  simp only [Pi.star_apply, star_mul, star_star]
  have a := pcW_norm θ x.1
  have b := pcW_norm' θ x.2
  linear_combination (star (pcW θ x.2) * pcW θ x.2) * a + b

lemma pc_zunit (a : ℝ) : (zRotation a)ᴴ * zRotation a = 1 := by
  have : zRotation a = zRotation (-(-a)) := by rw [neg_neg]
  rw [this, pc_zRot_neg, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; funext b
  exact pcW_norm _ b

lemma pc_density_conj {n : Type} [Fintype n] [DecidableEq n] (U A : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (hA : IsDensityMatrix A) : IsDensityMatrix (U * A * Uᴴ) := by
  refine ⟨hA.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hA.2]

lemma pc_conj_kron (θ : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseConjugate θ (Matrix.kronecker A B) =
      Matrix.kronecker (zRotation (-θ) * A * (zRotation (-θ))ᴴ)
        (zRotation θ * B * (zRotation θ)ᴴ) := by
  simp only [phaseConjugate, phaseUnitary, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]

lemma pc_conj_sum {q : ℕ} (θ : ℝ) (w : Fin q → ℂ) (X : Fin q → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    phaseConjugate θ (∑ j, w j • X j) = ∑ j, w j • phaseConjugate θ (X j) := by
  simp only [phaseConjugate, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma pc_sep_twirl (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : IsSeparableDensity σ) :
    IsSeparableDensity (phaseTwirl σ) := by
  obtain ⟨q, w, A, B, hw, hsum, hAB, rfl⟩ := hσ
  let e : Fin q × Fin 4 ≃ Fin (q * 4) := finProdFinEquiv
  refine ⟨q * 4, fun i => w (e.symm i).1 / 4,
    fun i => zRotation (-(((e.symm i).2 : ℕ) * Real.pi / 2)) * A (e.symm i).1 *
      (zRotation (-(((e.symm i).2 : ℕ) * Real.pi / 2)))ᴴ,
    fun i => zRotation ((((e.symm i).2 : ℕ) * Real.pi / 2)) * B (e.symm i).1 *
      (zRotation ((((e.symm i).2 : ℕ) * Real.pi / 2)))ᴴ, ?_, ?_, ?_, ?_⟩
  · intro i; exact div_nonneg (hw _) (by norm_num)
  · rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four]
    have : ∀ x, w x / 4 + w x / 4 + w x / 4 + w x / 4 = w x := by intro x; ring
    simp only [this, hsum]
  · intro i
    exact ⟨pc_density_conj _ _ (pc_zunit _) (hAB _).1, pc_density_conj _ _ (pc_zunit _) (hAB _).2⟩
  · rw [pc_twirl_discrete, ← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pc_conj_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pc_conj_kron, smul_smul]
    congr 1
    push_cast; ring

lemma pc_maxrel_le (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hinv : IsPhaseInvariant ρ) :
    maxRelative ρ (phaseTwirl σ) ≤ maxRelative ρ σ := by
  unfold maxRelative
  apply sInf_le_sInf
  rintro v ⟨l, rfl, hl⟩
  refine ⟨l, rfl, ?_⟩
  have hρ : ρ = (1 / 4 : ℂ) • ∑ k : Fin 4, phaseConjugate (((k : ℕ) : ℝ) * Real.pi / 2) ρ := by
    rw [Finset.sum_congr rfl (fun k _ => hinv _ (pc_angle_mem k))]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have : ((((2 : ℝ) ^ l : ℝ) : ℂ) • phaseTwirl σ - ρ) =
      (1 / 4 : ℂ) • ∑ k : Fin 4, phaseConjugate (((k : ℕ) : ℝ) * Real.pi / 2)
        ((((2 : ℝ) ^ l : ℝ) : ℂ) • σ - ρ) := by
    conv_lhs => rw [hρ, pc_twirl_discrete]
    simp only [phaseConjugate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
    rw [smul_comm]
  rw [this]
  have h4 : (0 : ℂ) ≤ 1 / 4 := by
    have := Complex.zero_le_real.mpr (by norm_num : (0:ℝ) ≤ 1/4)
    simpa using this
  refine Matrix.PosSemidef.smul ?_ h4
  refine Matrix.posSemidef_sum _ (fun k _ => ?_)
  exact hl.mul_mul_conjTranspose_same _

lemma pc_marginal (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (h : traceRight σ = mixedIdentity (Fin 2)) :
    traceRight (phaseTwirl σ) = mixedIdentity (Fin 2) := by
  rw [← h]
  ext j k
  have hjk := congrFun (congrFun h j) k
  simp only [traceRight, Matrix.of_apply, mixedIdentity, Matrix.smul_apply, Matrix.one_apply] at hjk ⊢
  simp only [pc_twirl, Fin.sum_univ_two]
  fin_cases j <;> fin_cases k <;> simp [pcSZ] at hjk ⊢ <;> simp [hjk]

theorem solution (rho : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hrho : IsDensityMatrix rho) (hinv : IsPhaseInvariant rho) :
    ∀ (fixed : Bool) (sigma : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsComparisonOptimizer rho sigma fixed →
      IsSeparableDensity (phaseTwirl sigma) ∧
      maxRelative rho sigma = maxRelative rho (phaseTwirl sigma) ∧
      (fixed = true → traceRight (phaseTwirl sigma) = mixedIdentity (Fin 2)) := by
  intro fixed sigma ⟨⟨hsep, hmarg⟩, hopt⟩
  have hs := pc_sep_twirl sigma hsep
  have hm : fixed = true → traceRight (phaseTwirl sigma) = mixedIdentity (Fin 2) :=
    fun hf => pc_marginal sigma (hmarg hf)
  refine ⟨hs, le_antisymm (hopt _ ⟨hs, hm⟩) (pc_maxrel_le rho sigma hinv), hm⟩
