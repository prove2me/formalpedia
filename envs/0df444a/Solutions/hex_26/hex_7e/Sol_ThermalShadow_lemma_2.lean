-- Prove2me | solution 1 for ThermalShadow.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:43:25.845862+00:00
-- url     : https://prove2.me/submissions/bfd583d3-20b8-457a-a1e6-4cb71a12a5bf

import Mathlib
import Definitions.hex_d7.hex_ea.Def_ThermalShadow_MeasChannel

open Matrix ThermalShadow
open scoped MatrixOrder ComplexOrder

namespace L2T

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the averaged channel fixes a full-rank state it is KMS-balanced for -/
lemma kraus_fix {O : Type*} [Fintype O] (ρ : Matrix ι ι ℂ) (hρ : IsFullRank ρ)
    (K : O → Matrix ι ι ℂ) (hKr : IsKraus K) (hKMS : IsKMSBalanced ρ (krausMap K)) :
    krausMap K ρ = ρ := by
  set s := CFC.sqrt ρ with hs
  have hρ0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ.1.posSemidef
  have hss : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ hρ0
  have hdet : IsUnit s.det := by
    have h1 : s.det * s.det = ρ.det := by rw [← Matrix.det_mul, hss]
    have h2 : ρ.det ≠ 0 := hρ.1.det_pos.ne'
    rw [isUnit_iff_ne_zero]
    intro h0
    apply h2
    rw [← h1, h0, zero_mul]
  -- trace preservation
  have htp : ∀ Y : Matrix ι ι ℂ, (krausMap K Y).trace = Y.trace := by
    intro Y
    unfold krausMap
    rw [Matrix.trace_sum]
    have : ∀ o, (K o * Y * (K o)ᴴ).trace = ((K o)ᴴ * K o * Y).trace := by
      intro o
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [this, ← Matrix.trace_sum, ← Finset.sum_mul]
    unfold IsKraus at hKr
    rw [hKr, Matrix.one_mul]
  set Z := s⁻¹ * krausMap K (s * 1 * s) * s⁻¹ with hZ
  have hkey : ∀ Y : Matrix ι ι ℂ, (Zᴴ * Y).trace = Y.trace := by
    intro Y
    have h := hKMS 1 Y
    rw [Matrix.conjTranspose_one, Matrix.one_mul, htp] at h
    exact h.symm
  have hZ1 : Z = 1 := by
    have h0 : ((Z - 1)ᴴ * (Z - 1)).trace = 0 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.trace_sub,
        hkey, Matrix.one_mul, sub_self]
    have := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
    exact sub_eq_zero.mp this
  rw [hZ, Matrix.mul_one, hss] at hZ1
  have h2 : s * (s⁻¹ * krausMap K ρ * s⁻¹) * s = s * 1 * s := by rw [hZ1]
  rw [Matrix.mul_one, hss, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one] at h2
  exact h2

/-- trace preservation of a Kraus family -/
lemma kraus_trace {O : Type*} [Fintype O] (K : O → Matrix ι ι ℂ) (hKr : IsKraus K)
    (Y : Matrix ι ι ℂ) : (∑ o, K o * Y * (K o)ᴴ).trace = Y.trace := by
  rw [Matrix.trace_sum]
  have : ∀ o, (K o * Y * (K o)ᴴ).trace = ((K o)ᴴ * K o * Y).trace := by
    intro o
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [this, ← Matrix.trace_sum, ← Finset.sum_mul]
  unfold IsKraus at hKr
  rw [hKr, Matrix.one_mul]

/-- peeling the last measurement -/
lemma seqOp_snoc {X : Type*} {k : ℕ} (K : X → Matrix ι ι ℂ) (o : Fin k → X) (x : X) :
    seqOp (fun _ : Fin (k + 1) => K) (Fin.snoc o x) = K x * seqOp (fun _ : Fin k => K) o := by
  unfold seqOp
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [List.concat_eq_append, List.reverse_append]
  simp

lemma seqPost_snoc {X : Type*} {k : ℕ} (ρ : Matrix ι ι ℂ) (K : X → Matrix ι ι ℂ)
    (o : Fin k → X) (x : X) :
    seqPost ρ (fun _ : Fin (k + 1) => K) (Fin.snoc o x) =
      K x * seqPost ρ (fun _ : Fin k => K) o * (K x)ᴴ := by
  unfold seqPost
  rw [seqOp_snoc, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma sum_snoc {X : Type*} [Fintype X] {k : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (k + 1) → X) → M) :
    ∑ o, F o = ∑ x, ∑ o' : Fin k → X, F (Fin.snoc o' x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => X)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_seqPost {X : Type*} [Fintype X] (ρ : Matrix ι ι ℂ) (K : X → Matrix ι ι ℂ)
    (hfix : krausMap K ρ = ρ) (k : ℕ) :
    ∑ o : Fin k → X, seqPost ρ (fun _ : Fin k => K) o = ρ := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    simp [seqPost, seqOp]
  | succ k ih =>
    rw [sum_snoc]
    simp only [seqPost_snoc]
    have : ∀ x, ∑ o' : Fin k → X, K x * seqPost ρ (fun _ : Fin k => K) o' * (K x)ᴴ =
        K x * ρ * (K x)ᴴ := by
      intro x
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ih]
    simp only [this]
    exact hfix

lemma seqProb_snoc {X : Type*} {k : ℕ} (ρ : Matrix ι ι ℂ) (K : X → Matrix ι ι ℂ)
    (o : Fin k → X) (x : X) :
    seqProb ρ (fun _ : Fin (k + 1) => K) (Fin.snoc o x) =
      (K x * seqPost ρ (fun _ : Fin k => K) o * (K x)ᴴ).trace.re := by
  unfold seqProb
  rw [seqPost_snoc]

lemma sum_seqProb_snoc {X : Type*} [Fintype X] {k : ℕ} (ρ : Matrix ι ι ℂ) (K : X → Matrix ι ι ℂ)
    (hKr : IsKraus K) (o : Fin k → X) :
    ∑ x, seqProb ρ (fun _ : Fin (k + 1) => K) (Fin.snoc o x) = seqProb ρ (fun _ : Fin k => K) o := by
  simp only [seqProb_snoc]
  rw [← Complex.re_sum, ← Matrix.trace_sum, kraus_trace K hKr]
  rfl

/-- the marginal law of a single outcome is that of measuring `ρ` -/
lemma marginal {X : Type*} [Fintype X] (ρ : Matrix ι ι ℂ) (K : X → Matrix ι ι ℂ) (hKr : IsKraus K)
    (hfix : krausMap K ρ = ρ) (g : X → ℝ) :
    ∀ (k : ℕ) (j : Fin k), ∑ o : Fin k → X, seqProb ρ (fun _ : Fin k => K) o * g (o j) =
      ∑ x, g x * (K x * ρ * (K x)ᴴ).trace.re := by
  intro k
  induction k with
  | zero => intro j; exact j.elim0
  | succ k ih =>
    intro j
    rw [sum_snoc]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      rw [Finset.sum_comm]
      have : ∀ o' : Fin k → X, ∑ x, seqProb ρ (fun _ : Fin (k + 1) => K) (Fin.snoc o' x) * g (o' j') =
          seqProb ρ (fun _ : Fin k => K) o' * g (o' j') := by
        intro o'
        rw [← Finset.sum_mul, sum_seqProb_snoc ρ K hKr]
      simp only [this]
      exact ih j'
    · simp only [Fin.snoc_last, seqProb_snoc]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_mul, mul_comm, ← Complex.re_sum, ← Matrix.trace_sum]
      congr 3
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_seqPost ρ K hfix]

lemma sum_seqProb {X : Type*} [Fintype X] (ρ : Matrix ι ι ℂ) (K : X → Matrix ι ι ℂ)
    (hfix : krausMap K ρ = ρ) (k : ℕ) :
    ∑ o : Fin k → X, seqProb ρ (fun _ : Fin k => K) o = ρ.trace.re := by
  unfold seqProb
  rw [← Complex.re_sum, ← Matrix.trace_sum, sum_seqPost ρ K hfix]

lemma seqPost_psd {X : Type*} {k : ℕ} (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (K : X → Matrix ι ι ℂ)
    (o : Fin k → X) : (seqPost ρ (fun _ : Fin k => K) o).PosSemidef := by
  unfold seqPost
  exact hρ.mul_mul_conjTranspose_same _

lemma seqProb_nonneg {X : Type*} {k : ℕ} (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef)
    (K : X → Matrix ι ι ℂ) (o : Fin k → X) : 0 ≤ seqProb ρ (fun _ : Fin k => K) o := by
  unfold seqProb
  have := (seqPost_psd ρ hρ K o).trace_nonneg
  exact (RCLike.nonneg_iff.mp this).1

noncomputable def vn (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

lemma vn_eq (v : ι → ℂ) : vn v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma cs (u v : ι → ℂ) : ‖star u ⬝ᵥ v‖ ≤ vn u * vn v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 v : EuclideanSpace ℂ ι)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [vn_eq, vn_eq, dotProduct_comm]
  exact h

lemma vn_mulVec_le (M : Matrix ι ι ℂ) (v : ι → ℂ) : vn (M *ᵥ v) ≤ opNorm M * vn v := by
  rw [vn_eq, vn_eq, ← Matrix.toEuclideanCLM_toLp]
  exact ContinuousLinearMap.le_opNorm _ _

lemma trace_mul_vmv (D : Matrix ι ι ℂ) (a b : ι → ℂ) :
    trace (D * vecMulVec a b) = b ⬝ᵥ (D *ᵥ a) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- rank-one decomposition of a positive semidefinite matrix -/
lemma psd_decomp (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    ∃ (lam : ι → ℝ) (ψ : ι → ι → ℂ), (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = σ.trace.re) ∧
      (∀ k, vn (ψ k) = 1) ∧ σ = ∑ k, ((lam k : ℝ) : ℂ) • vecMulVec (ψ k) (star (ψ k)) := by
  have hH := hσ.1
  refine ⟨hH.eigenvalues, fun k => ⇑(hH.eigenvectorBasis k), fun k => hσ.eigenvalues_nonneg k,
    ?_, ?_, ?_⟩
  · have htr := hH.trace_eq_sum_eigenvalues
    have := congrArg Complex.re htr
    simp only [Complex.re_sum, Complex.ofReal_re] at this
    exact this.symm
  · intro k
    rw [vn_eq]
    exact (hH.eigenvectorBasis).orthonormal.1 k
  · conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext a b
    rw [Matrix.mul_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.smul_apply, vecMulVec_apply, Matrix.star_apply]
    simp only [Function.comp_apply, IsHermitian.eigenvectorUnitary_apply, Pi.star_apply,
      RCLike.star_def, smul_eq_mul]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    ring

/-- `Re Tr[Mσ] ≤ ‖M‖ Tr σ` for positive semidefinite `σ` -/
lemma trace_le_opNorm (M σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    (M * σ).trace.re ≤ opNorm M * σ.trace.re := by
  obtain ⟨lam, ψ, hlam0, hlam1, hψ, hdec⟩ := psd_decomp σ hσ
  have hnorm0 : 0 ≤ opNorm M := norm_nonneg _
  rw [hdec, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hterm : ∀ k, (M * (((lam k : ℝ) : ℂ) • vecMulVec (ψ k) (star (ψ k)))).trace.re ≤
      lam k * opNorm M := by
    intro k
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, trace_mul_vmv]
    apply mul_le_mul_of_nonneg_left _ (hlam0 k)
    calc (star (ψ k) ⬝ᵥ (M *ᵥ ψ k)).re ≤ ‖star (ψ k) ⬝ᵥ (M *ᵥ ψ k)‖ := Complex.re_le_norm _
      _ ≤ vn (ψ k) * vn (M *ᵥ ψ k) := cs _ _
      _ ≤ 1 * (opNorm M * 1) := by
          rw [hψ k]
          apply mul_le_mul_of_nonneg_left _ zero_le_one
          have := vn_mulVec_le M (ψ k)
          rw [hψ k] at this
          exact this
      _ = opNorm M := by ring
  calc ∑ k, (M * (((lam k : ℝ) : ℂ) • vecMulVec (ψ k) (star (ψ k)))).trace.re
      ≤ ∑ k, lam k * opNorm M := Finset.sum_le_sum fun k _ => hterm k
    _ = opNorm M * (∑ k, ((lam k : ℝ) : ℂ) • vecMulVec (ψ k) (star (ψ k))).trace.re := by
        rw [← hdec, ← hlam1, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring

lemma binom_step (π : ℝ) (φ : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K - j) *
        ((1 - π) * φ j + π * φ (j + 1)) =
      ∑ j ∈ Finset.range (K + 2), ((K + 1).choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j := by
  -- split the left side
  have hL : ∀ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K - j) *
      ((1 - π) * φ j + π * φ (j + 1)) =
      (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j +
        (K.choose j : ℝ) * π ^ (j + 1) * (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : K + 1 - j = (K - j) + 1 := by omega
    have e2 : K + 1 - (j + 1) = K - j := by omega
    rw [e1, e2, pow_succ, pow_succ]
    ring
  rw [Finset.sum_congr rfl hL, Finset.sum_add_distrib]
  -- peel the right side
  rw [Finset.sum_range_succ' (fun j => ((K + 1).choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j)]
  have hpas : ∀ j ∈ Finset.range (K + 1), ((K + 1).choose (j + 1) : ℝ) * π ^ (j + 1) *
      (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) =
      (K.choose j : ℝ) * π ^ (j + 1) * (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) +
        (K.choose (j + 1) : ℝ) * π ^ (j + 1) * (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) := by
    intro j _
    rw [Nat.choose_succ_succ']
    push_cast
    ring
  rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
  have htail : ∑ j ∈ Finset.range (K + 1), (K.choose (j + 1) : ℝ) * π ^ (j + 1) *
      (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) +
      ((K + 1).choose 0 : ℝ) * π ^ 0 * (1 - π) ^ (K + 1 - 0) * φ 0 =
      ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j := by
    have h1 := Finset.sum_range_succ' (fun j => (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j)
      (K + 1)
    have h2 := Finset.sum_range_succ (fun j => (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j)
      (K + 1)
    simp only [Nat.choose_zero_right, Nat.choose_succ_self, Nat.cast_zero, zero_mul,
      add_zero] at h1 h2
    simp only [Nat.choose_zero_right]
    rw [← h1, h2]
  rw [add_assoc, htail]
  ring

/-- the number of nonzero outcomes -/
def Ncnt {k : ℕ} (o : Fin k → Outcome3) : ℕ := (Finset.univ.filter (fun j => o j ≠ Outcome3.zero)).card

lemma Ncnt_eq_sum {k : ℕ} (o : Fin k → Outcome3) :
    Ncnt o = ∑ j, (if o j ≠ Outcome3.zero then 1 else 0) := by
  unfold Ncnt
  rw [Finset.card_filter]

lemma Ncnt_snoc {k : ℕ} (o : Fin k → Outcome3) (x : Outcome3) :
    Ncnt (Fin.snoc o x : Fin (k + 1) → Outcome3) = Ncnt o + (if x ≠ Outcome3.zero then 1 else 0) := by
  rw [Ncnt_eq_sum, Ncnt_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma Ncnt_le {k : ℕ} (o : Fin k → Outcome3) : Ncnt o ≤ k := by
  unfold Ncnt
  calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

lemma sum_outcome3 {M : Type*} [AddCommMonoid M] (f : Outcome3 → M) :
    ∑ x, f x = f Outcome3.plus + f Outcome3.zero + f Outcome3.minus := by
  have : (Finset.univ : Finset Outcome3) = {Outcome3.plus, Outcome3.zero, Outcome3.minus} := rfl
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- binomial domination of the number of nonzero outcomes -/
lemma ddom (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re = 1)
    (K : Outcome3 → Matrix ι ι ℂ) (hKr : IsKraus K) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hq : ∀ σ : Matrix ι ι ℂ, σ.PosSemidef →
      (K Outcome3.plus * σ * (K Outcome3.plus)ᴴ).trace.re +
        (K Outcome3.minus * σ * (K Outcome3.minus)ᴴ).trace.re ≤ π * σ.trace.re) :
    ∀ (k : ℕ) (φ : ℕ → ℝ), Monotone φ →
      ∑ o : Fin k → Outcome3, seqProb ρ (fun _ : Fin k => K) o * φ (Ncnt o) ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * φ j := by
  intro k
  induction k with
  | zero =>
    intro φ _
    rw [Fintype.sum_unique]
    have h0 : Ncnt (default : Fin 0 → Outcome3) = 0 := by simp [Ncnt]
    simp only [h0]
    have hp : seqProb ρ (fun _ : Fin 0 => K) default = 1 := by
      simp [seqProb, seqPost, seqOp, hρ1]
    rw [hp]
    simp
  | succ k ih =>
    intro φ hφ
    rw [sum_snoc, Finset.sum_comm]
    set ψ : ℕ → ℝ := fun j => (1 - π) * φ j + π * φ (j + 1) with hψ
    have hψmono : Monotone ψ := by
      intro a b hab
      simp only [hψ]
      have h1 := hφ hab
      have h2 := hφ (Nat.succ_le_succ hab)
      have h3 : 0 ≤ 1 - π := by linarith
      nlinarith
    have hstep : ∀ o' : Fin k → Outcome3,
        ∑ x, seqProb ρ (fun _ : Fin (k + 1) => K) (Fin.snoc o' x) * φ (Ncnt (Fin.snoc o' x : Fin (k + 1) → Outcome3)) ≤
          seqProb ρ (fun _ : Fin k => K) o' * ψ (Ncnt o') := by
      intro o'
      have htot := sum_seqProb_snoc ρ K hKr o'
      rw [sum_outcome3] at htot ⊢
      simp only [Ncnt_snoc, seqProb_snoc] at htot ⊢
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true, not_true_eq_false, if_false,
        add_zero] at htot ⊢
      set σ := seqPost ρ (fun _ : Fin k => K) o' with hσ
      have hσpsd : σ.PosSemidef := seqPost_psd ρ hρ K o'
      have hqσ := hq σ hσpsd
      have hp0 : 0 ≤ (K Outcome3.zero * σ * (K Outcome3.zero)ᴴ).trace.re := by
        have := (hσpsd.mul_mul_conjTranspose_same (K Outcome3.zero)).trace_nonneg
        exact (RCLike.nonneg_iff.mp this).1
      have hseq : seqProb ρ (fun _ : Fin k => K) o' = σ.trace.re := rfl
      have hΔ : 0 ≤ φ (Ncnt o' + 1) - φ (Ncnt o') := sub_nonneg.mpr (hφ (Nat.le_succ _))
      have hq' : (K Outcome3.plus * σ * (K Outcome3.plus)ᴴ).trace.re +
          (K Outcome3.minus * σ * (K Outcome3.minus)ᴴ).trace.re ≤ π * seqProb ρ (fun _ : Fin k => K) o' := by
        rw [hseq]; exact hqσ
      simp only [hψ]
      have e1 := congrArg (fun t => t * φ (Ncnt o')) htot
      have h := mul_le_mul_of_nonneg_right hq' hΔ
      nlinarith [e1, h]
    calc ∑ o' : Fin k → Outcome3, ∑ x, seqProb ρ (fun _ : Fin (k + 1) => K) (Fin.snoc o' x) *
          φ (Ncnt (Fin.snoc o' x : Fin (k + 1) → Outcome3))
        ≤ ∑ o' : Fin k → Outcome3, seqProb ρ (fun _ : Fin k => K) o' * ψ (Ncnt o') :=
          Finset.sum_le_sum fun o' _ => hstep o'
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * ψ j := ih ψ hψmono
      _ = _ := binom_step π φ k

/-- `e^x − 1 ≤ x + x²/2 + (2/9)x³` on `[0,1]` -/
lemma exp_sub_one_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x - 1 ≤ x + x ^ 2 / 2 + 2 / 9 * x ^ 3 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add, Nat.succ_eq_add_one] at h
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).2
  norm_num at h2
  nlinarith [h2]

/-- `e^z − 1 − z ≤ z²/2 + z³/6 + (5/96) z⁴` on `[0,1]` -/
lemma exp_sub_one_sub_le (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    Real.exp z - 1 - z ≤ z ^ 2 / 2 + z ^ 3 / 6 + 5 / 96 * z ^ 4 := by
  have h := Real.exp_bound (x := z) (by rw [abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add, Nat.succ_eq_add_one] at h
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).2
  norm_num at h2
  nlinarith [h2]

/-- monotonicity of `y ↦ e^y − 1 − y` on `[0, ∞)` -/
lemma g_mono (y y' : ℝ) (h0 : 0 ≤ y) (h : y ≤ y') :
    Real.exp y - 1 - y ≤ Real.exp y' - 1 - y' := by
  have h1 : Real.exp y * (1 + (y' - y)) ≤ Real.exp y' := by
    have := Real.add_one_le_exp (y' - y)
    calc Real.exp y * (1 + (y' - y)) ≤ Real.exp y * Real.exp (y' - y) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos y).le
      _ = Real.exp y' := by rw [← Real.exp_add]; ring_nf
  have h2 : 1 ≤ Real.exp y := Real.one_le_exp h0
  nlinarith

lemma s0_bounds : (2 / Real.sqrt 3) ^ 2 = 4 / 3 ∧ 2 / Real.sqrt 3 ≤ 1.15475 ∧ 0 < 2 / Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_pow, h3]; norm_num
  · rw [div_le_iff₀ hpos]
    nlinarith [h3, hpos]

lemma poly_ineq (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 0.205) :
    2 / 3 * (lam + lam ^ 2 / 4 + lam ^ 3 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam ^ 3) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 4) + 1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18) ≤
      1.95 * lam ^ 2 / (2 * (1 - lam)) := by
  have hlt : 0 < 2 * (1 - lam) := by norm_num at h1; linarith
  rw [le_div_iff₀ hlt]
  have hb : 0 ≤ 0.205 - lam := by linarith
  have hl2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  -- divide out `lam²`: show the bracket is at most `1.95`
  have key : (2 / 3 * (1 + lam / 4 + lam ^ 2 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 2) + 1.15475 * (1 / 4 + lam / 18)) * (2 * (1 - lam)) ≤ 1.95 := by
    nlinarith [mul_nonneg h0 hb, mul_nonneg (mul_nonneg h0 h0) hb, mul_nonneg (mul_nonneg h0 h0) h0,
      mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) hb, mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) h0]
  have expand : (2 / 3 * (lam + lam ^ 2 / 4 + lam ^ 3 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam ^ 3) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 4) + 1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18)) * (2 * (1 - lam)) =
      lam ^ 2 * ((2 / 3 * (1 + lam / 4 + lam ^ 2 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 2) + 1.15475 * (1 / 4 + lam / 18)) * (2 * (1 - lam))) := by
    ring
  rw [expand]
  calc lam ^ 2 * ((2 / 3 * (1 + lam / 4 + lam ^ 2 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 2) + 1.15475 * (1 / 4 + lam / 18)) * (2 * (1 - lam)))
      ≤ lam ^ 2 * 1.95 := mul_le_mul_of_nonneg_left key hl2
    _ = 1.95 * lam ^ 2 := by ring

/-- the analytic heart: the binomial-type log-mgf is at most `1.95 λ² / (2(1−λ))` -/
lemma analytic (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 0.205) (s a : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ 2 / Real.sqrt 3) (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Real.exp ((s / a) * (Real.exp (lam * a) - 1)) - 1 - lam * s ≤
      1.95 * lam ^ 2 / (2 * (1 - lam)) := by
  obtain ⟨hs0sq, hs0le, hs0pos⟩ := s0_bounds
  set s0 := 2 / Real.sqrt 3 with hs0def
  set c := lam + lam ^ 2 / 4 + lam ^ 3 / 18 with hc
  have hx0 : 0 ≤ lam * a := mul_nonneg h0 ha0.le
  have hx1 : lam * a ≤ 1 := by nlinarith
  -- step 1
  have hstep1 : (s / a) * (Real.exp (lam * a) - 1) ≤ s * c := by
    have he := exp_sub_one_le (lam * a) hx0 hx1
    have h2 : (s / a) * (Real.exp (lam * a) - 1) ≤ (s / a) * (lam * a + (lam * a) ^ 2 / 2 +
        2 / 9 * (lam * a) ^ 3) := mul_le_mul_of_nonneg_left he (div_nonneg hs0 ha0.le)
    have h3 : (s / a) * (lam * a + (lam * a) ^ 2 / 2 + 2 / 9 * (lam * a) ^ 3) =
        s * (lam + lam ^ 2 * a / 2 + 2 / 9 * lam ^ 3 * a ^ 2) := by
      field_simp
    have h4 : lam ^ 2 * a / 2 ≤ lam ^ 2 / 4 := by nlinarith [sq_nonneg lam]
    have h5 : 2 / 9 * lam ^ 3 * a ^ 2 ≤ lam ^ 3 / 18 := by
      have : a ^ 2 ≤ 1 / 4 := by nlinarith
      have hl3 : 0 ≤ lam ^ 3 := pow_nonneg h0 3
      nlinarith
    rw [h3] at h2
    have h6 : s * (lam + lam ^ 2 * a / 2 + 2 / 9 * lam ^ 3 * a ^ 2) ≤ s * c := by
      apply mul_le_mul_of_nonneg_left _ hs0
      rw [hc]; linarith
    linarith
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hclam : lam ≤ c := by rw [hc]; nlinarith [sq_nonneg lam, pow_nonneg h0 3]
  -- step 2: monotone in `s`
  have hstep2 : Real.exp ((s / a) * (Real.exp (lam * a) - 1)) - 1 - lam * s ≤
      (Real.exp (s0 * c) - 1 - s0 * c) + s0 * (c - lam) := by
    have e1 : Real.exp ((s / a) * (Real.exp (lam * a) - 1)) ≤ Real.exp (s * c) :=
      Real.exp_le_exp.mpr hstep1
    have e2 := g_mono (s * c) (s0 * c) (mul_nonneg hs0 hc0)
      (mul_le_mul_of_nonneg_right hs hc0)
    have e3 : s * (c - lam) ≤ s0 * (c - lam) :=
      mul_le_mul_of_nonneg_right hs (by linarith)
    nlinarith
  -- step 3: Taylor bound
  -- step 4: polynomial inequality
  have hl2le : lam ^ 2 ≤ 0.205 * lam := by nlinarith
  have hl3le : lam ^ 3 ≤ 0.042025 * lam := by
    have : lam ^ 3 = lam * lam ^ 2 := by ring
    have hl2' : lam ^ 2 ≤ 0.042025 := by nlinarith
    rw [this]; nlinarith
  have hd : c ≤ 1.0536 * lam := by rw [hc]; linarith
  have hc3 : c ^ 3 ≤ 1.171 * lam ^ 3 := by
    have h := pow_le_pow_left₀ hc0 hd 3
    rw [mul_pow] at h
    have hl3 : 0 ≤ lam ^ 3 := pow_nonneg h0 3
    have hn : (1.0536 : ℝ) ^ 3 ≤ 1.171 := by norm_num
    calc c ^ 3 ≤ 1.0536 ^ 3 * lam ^ 3 := h
      _ ≤ 1.171 * lam ^ 3 := mul_le_mul_of_nonneg_right hn hl3
  have hc4 : c ^ 4 ≤ 1.233 * lam ^ 4 := by
    have h := pow_le_pow_left₀ hc0 hd 4
    rw [mul_pow] at h
    have hl4 : 0 ≤ lam ^ 4 := pow_nonneg h0 4
    have hn : (1.0536 : ℝ) ^ 4 ≤ 1.233 := by norm_num
    calc c ^ 4 ≤ 1.0536 ^ 4 * lam ^ 4 := h
      _ ≤ 1.233 * lam ^ 4 := mul_le_mul_of_nonneg_right hn hl4
  have hz0 : 0 ≤ s0 * c := mul_nonneg hs0pos.le hc0
  have hz1 : s0 * c ≤ 1 := by
    have hc1 : c ≤ 0.216 := by norm_num at h1 ⊢; linarith
    have := mul_le_mul hs0le hc1 hc0 (by norm_num)
    norm_num at this ⊢
    linarith
  have hstep3 := exp_sub_one_sub_le (s0 * c) hz0 hz1
  have hs03 : s0 ^ 3 ≤ 1.5397 := by
    have : s0 ^ 3 = s0 ^ 2 * s0 := by ring
    rw [this, hs0sq]; nlinarith
  have hs04 : s0 ^ 4 = 16 / 9 := by
    have : s0 ^ 4 = (s0 ^ 2) ^ 2 := by ring
    rw [this, hs0sq]; norm_num
  have hbound : (Real.exp (s0 * c) - 1 - s0 * c) + s0 * (c - lam) ≤
      2 / 3 * c ^ 2 + 1.5397 / 6 * (1.171 * lam ^ 3) + 5 / 96 * (16 / 9) * (1.233 * lam ^ 4) +
        1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18) := by
    have t1 : (s0 * c) ^ 2 / 2 = 2 / 3 * c ^ 2 := by rw [mul_pow, hs0sq]; ring
    have t2 : (s0 * c) ^ 3 / 6 ≤ 1.5397 / 6 * (1.171 * lam ^ 3) := by
      rw [mul_pow]
      have := mul_le_mul hs03 hc3 (pow_nonneg hc0 3) (by norm_num)
      linarith
    have t3 : 5 / 96 * (s0 * c) ^ 4 ≤ 5 / 96 * (16 / 9) * (1.233 * lam ^ 4) := by
      rw [mul_pow, hs04]
      linarith only [hc4]
    have t4 : s0 * (c - lam) ≤ 1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18) := by
      have : c - lam = lam ^ 2 / 4 + lam ^ 3 / 18 := by rw [hc]; ring
      rw [this]
      apply mul_le_mul_of_nonneg_right hs0le
      positivity
    linarith only [hstep3, t1, t2, t3, t4]
  have hfinal : 2 / 3 * c ^ 2 + 1.5397 / 6 * (1.171 * lam ^ 3) + 5 / 96 * (16 / 9) * (1.233 * lam ^ 4) +
        1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18) ≤ 1.95 * lam ^ 2 / (2 * (1 - lam)) := by
    rw [hc]; exact poly_ineq lam h0 h1
  linarith only [hstep2, hbound, hfinal]

/-! ### Binomial sums -/

lemma binom_one (π : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) = 1 := by
  have h := (add_pow π (1 - π) k).symm
  rw [show π + (1 - π) = 1 by ring, one_pow] at h
  calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j)
      = ∑ m ∈ Finset.range (k + 1), π ^ m * (1 - π) ^ (k - m) * (k.choose m : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = 1 := h

lemma binom_exp (π x : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * Real.exp (x * j) =
      (π * Real.exp x + (1 - π)) ^ k := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

lemma binom_mean (π : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * (j : ℝ) = k * π := by
  cases k with
  | zero => simp
  | succ K =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have h : ∀ i ∈ Finset.range (K + 1), ((K + 1).choose (i + 1) : ℝ) * π ^ (i + 1) *
        (1 - π) ^ (K + 1 - (i + 1)) * ((i + 1 : ℕ) : ℝ) =
        ((K + 1 : ℕ) : ℝ) * π * ((K.choose i : ℝ) * π ^ i * (1 - π) ^ (K - i)) := by
      intro i _
      have hc := Nat.add_one_mul_choose_eq K i
      have hcR : ((K + 1 : ℕ) : ℝ) * (K.choose i : ℝ) = ((K + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast hc
      rw [show K + 1 - (i + 1) = K - i by omega]
      calc ((K + 1).choose (i + 1) : ℝ) * π ^ (i + 1) * (1 - π) ^ (K - i) * ((i + 1 : ℕ) : ℝ)
          = (((K + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) * π ^ (i + 1) * (1 - π) ^ (K - i) := by
            ring
        _ = ((K + 1 : ℕ) : ℝ) * (K.choose i : ℝ) * π ^ (i + 1) * (1 - π) ^ (K - i) := by rw [hcR]
        _ = _ := by ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, binom_one]
    push_cast
    ring

lemma binom_psi (π lam a : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) *
        (Real.exp (lam * a * j) - 1 - lam * a * j) =
      (π * Real.exp (lam * a) + (1 - π)) ^ k - 1 - lam * a * (k * π) := by
  have e1 := binom_exp π (lam * a) k
  have e2 := binom_one π k
  have e3 := binom_mean π k
  have hsplit : ∀ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) *
      (Real.exp (lam * a * j) - 1 - lam * a * j) =
      (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * Real.exp (lam * a * j) -
        (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) -
        lam * a * ((k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * (j : ℝ)) := by
    intro j _; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    e1, e2, e3]

/-- `ψ(t) := eᵗ − 1 − t` is dominated by its value at `|t|` -/
lemma psi_abs (t : ℝ) : Real.exp t - 1 - t ≤ Real.exp |t| - 1 - |t| := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have hs := Real.sinh_le_self_iff.mpr h.le
    rw [Real.sinh_eq] at hs
    linarith

lemma aVal_abs (w : ℝ) (hw0 : 0 < w) (x : Outcome3) :
    |aVal w x| = (if x ≠ Outcome3.zero then 1 else 0) / w := by
  cases x <;> simp [aVal, abs_div, abs_of_pos hw0]

/-- the single-copy estimator is unbiased -/
lemma copy_unbiased (ρ A : Matrix ι ι ℂ) (hρ : IsFullRank ρ) (w : ℝ) (hw0 : 0 < w)
    (K : Outcome3 → Matrix ι ι ℂ) (hK : IsWeakMeasChannel ρ A w (2 / Real.sqrt 3 * w) K lam3)
    (k : ℕ) (hk : 1 ≤ k) :
    ∑ o : Fin k → Outcome3, seqProb ρ (fun _ : Fin k => K) o * copyMean w o = expect ρ A := by
  obtain ⟨hKr, hKMS, -, hlin, -⟩ := hK
  have hfix := kraus_fix ρ hρ K hKr hKMS
  have hmarg := marginal ρ K hKr hfix (aVal w) k
  have hone : ∑ x, aVal w x * (K x * ρ * (K x)ᴴ).trace.re = expect ρ A := by
    have e : ∀ x, (K x * ρ * (K x)ᴴ).trace.re = expect ρ ((K x)ᴴ * K x) := by
      intro x
      unfold expect
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [e]
    rw [sum_outcome3] at hlin ⊢
    simp only [lam3, aVal] at hlin ⊢
    field_simp
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold copyMean
  simp only [mul_div_assoc', Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [hmarg, hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma filter_lam3 : (Finset.univ.filter (fun o : Outcome3 => lam3 o ≠ 0)) =
    {Outcome3.plus, Outcome3.minus} := by
  ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  cases o <;> norm_num [lam3] <;> exact ⟨by decide, by decide⟩

/-- the per-copy moment generating function bound -/
lemma copy_mgf (ρ A : Matrix ι ι ℂ) (hρ : IsFullRank ρ) (w : ℝ) (hw0 : 0 < w)
    (K : Outcome3 → Matrix ι ι ℂ) (hK : IsWeakMeasChannel ρ A w (2 / Real.sqrt 3 * w) K lam3)
    (k : ℕ) (hk : 1 ≤ k) (hkw : 2 ≤ (k : ℝ) * w) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 0.205)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∑ o : Fin k → Outcome3, seqProb ρ (fun _ : Fin k => K) o *
        Real.exp (lam * (σ * (copyMean w o - expect ρ A))) ≤
      Real.exp (1.95 * lam ^ 2 / (2 * (1 - lam))) := by
  have hmean := copy_unbiased ρ A hρ w hw0 K hK k hk
  obtain ⟨hKr, hKMS, -, -, hbnd⟩ := hK
  have hfix := kraus_fix ρ hρ K hKr hKMS
  have hρpsd : ρ.PosSemidef := hρ.1.posSemidef
  have hρ1 : ρ.trace.re = 1 := by rw [hρ.2]; simp
  set p : (Fin k → Outcome3) → ℝ := fun o => seqProb ρ (fun _ : Fin k => K) o with hpdef
  have hp0 : ∀ o, 0 ≤ p o := fun o => seqProb_nonneg ρ hρpsd K o
  have hp1 : ∑ o, p o = 1 := by rw [hpdef]; simp only; rw [sum_seqProb ρ K hfix k, hρ1]
  set π := min 1 (2 / Real.sqrt 3 * w) with hπ
  have hπ0 : 0 ≤ π := le_min zero_le_one (by positivity)
  have hπ1 : π ≤ 1 := min_le_left _ _
  have hπw : π ≤ 2 / Real.sqrt 3 * w := min_le_right _ _
  have hq : ∀ τ : Matrix ι ι ℂ, τ.PosSemidef →
      (K Outcome3.plus * τ * (K Outcome3.plus)ᴴ).trace.re +
        (K Outcome3.minus * τ * (K Outcome3.minus)ᴴ).trace.re ≤ π * τ.trace.re := by
    intro τ hτ
    have htr0 : 0 ≤ τ.trace.re := (RCLike.nonneg_iff.mp hτ.trace_nonneg).1
    have hp0' : 0 ≤ (K Outcome3.zero * τ * (K Outcome3.zero)ᴴ).trace.re :=
      (RCLike.nonneg_iff.mp (hτ.mul_mul_conjTranspose_same (K Outcome3.zero)).trace_nonneg).1
    have htot : (K Outcome3.plus * τ * (K Outcome3.plus)ᴴ).trace.re +
        (K Outcome3.zero * τ * (K Outcome3.zero)ᴴ).trace.re +
        (K Outcome3.minus * τ * (K Outcome3.minus)ᴴ).trace.re = τ.trace.re := by
      have h := kraus_trace K hKr τ
      rw [sum_outcome3] at h
      rw [← h]
      simp only [Matrix.trace_add, Complex.add_re]
    have h1 : (K Outcome3.plus * τ * (K Outcome3.plus)ᴴ).trace.re +
        (K Outcome3.minus * τ * (K Outcome3.minus)ᴴ).trace.re ≤ τ.trace.re := by linarith
    have h2 : (K Outcome3.plus * τ * (K Outcome3.plus)ᴴ).trace.re +
        (K Outcome3.minus * τ * (K Outcome3.minus)ᴴ).trace.re ≤ 2 / Real.sqrt 3 * w * τ.trace.re := by
      have hM := trace_le_opNorm (∑ o ∈ Finset.univ.filter (fun o => lam3 o ≠ 0), (K o)ᴴ * K o) τ hτ
      rw [filter_lam3, Finset.sum_insert (by decide), Finset.sum_singleton] at hM hbnd
      have e : ∀ x, (K x * τ * (K x)ᴴ).trace = ((K x)ᴴ * K x * τ).trace := by
        intro x; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      rw [e, e, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul]
      exact le_trans hM (mul_le_mul_of_nonneg_right hbnd htr0)
    calc _ ≤ min (τ.trace.re) (2 / Real.sqrt 3 * w * τ.trace.re) := le_min h1 h2
      _ = π * τ.trace.re := by rw [hπ, min_mul_of_nonneg _ _ htr0, one_mul]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℝ := 1 / (k * w) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hmle : ∀ o : Fin k → Outcome3, |copyMean w o| ≤ a * Ncnt o := by
    intro o
    unfold copyMean
    rw [abs_div, abs_of_pos hkpos]
    have h1 : |∑ j, aVal w (o j)| ≤ ∑ j, |aVal w (o j)| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ j, |aVal w (o j)| = (Ncnt o : ℝ) / w := by
      simp only [aVal_abs w hw0]
      rw [← Finset.sum_div, Ncnt_eq_sum]
      push_cast
      rfl
    rw [h2] at h1
    calc |∑ j, aVal w (o j)| / k ≤ (Ncnt o : ℝ) / w / k := div_le_div_of_nonneg_right h1 hkpos.le
      _ = a * Ncnt o := by rw [ha]; field_simp
  have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set φ : ℕ → ℝ := fun j => Real.exp (lam * a * j) - 1 - lam * a * j with hφ
  have hφmono : Monotone φ := by
    intro i j hij
    apply g_mono
    · positivity
    · apply mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)
  have hpt : ∀ o : Fin k → Outcome3, Real.exp (lam * σ * copyMean w o) ≤
      1 + lam * σ * copyMean w o + φ (Ncnt o) := by
    intro o
    have h1 := psi_abs (lam * σ * copyMean w o)
    have h2 : |lam * σ * copyMean w o| ≤ lam * a * (Ncnt o) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hl0, hσabs, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmle o) hl0
    have h3 := g_mono |lam * σ * copyMean w o| (lam * a * (Ncnt o)) (abs_nonneg _) h2
    simp only [hφ]
    linarith
  have hE : ∑ o, p o * Real.exp (lam * σ * copyMean w o) ≤
      1 + lam * σ * expect ρ A + ∑ o, p o * φ (Ncnt o) := by
    calc ∑ o, p o * Real.exp (lam * σ * copyMean w o)
        ≤ ∑ o, p o * (1 + lam * σ * copyMean w o + φ (Ncnt o)) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hpt o) (hp0 o)
      _ = ∑ o, p o + lam * σ * ∑ o, p o * copyMean w o + ∑ o, p o * φ (Ncnt o) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro o _
          ring
      _ = 1 + lam * σ * expect ρ A + ∑ o, p o * φ (Ncnt o) := by
          rw [hp1, hmean]
  have hR : ∑ o, p o * φ (Ncnt o) ≤ 1.95 * lam ^ 2 / (2 * (1 - lam)) := by
    have hdom := ddom ρ hρpsd hρ1 K hKr π hπ0 hπ1 hq k φ hφmono
    rw [show (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * φ j) =
      (π * Real.exp (lam * a) + (1 - π)) ^ k - 1 - lam * a * (k * π) from binom_psi π lam a k] at hdom
    set s := π / w with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 2 / Real.sqrt 3 := by
      rw [hs, div_le_iff₀ hw0]; exact hπw
    have hkπ : (k : ℝ) * π = s / a := by
      rw [hs, ha]; field_simp
    have hpow : (π * Real.exp (lam * a) + (1 - π)) ^ k ≤
        Real.exp ((s / a) * (Real.exp (lam * a) - 1)) := by
      have hbase : π * Real.exp (lam * a) + (1 - π) = 1 + π * (Real.exp (lam * a) - 1) := by ring
      have hx : 0 ≤ π * (Real.exp (lam * a) - 1) := by
        apply mul_nonneg hπ0
        linarith [Real.one_le_exp (show 0 ≤ lam * a by positivity)]
      rw [hbase]
      calc (1 + π * (Real.exp (lam * a) - 1)) ^ k ≤ (Real.exp (π * (Real.exp (lam * a) - 1))) ^ k := by
            apply pow_le_pow_left₀ (by linarith)
            have := Real.add_one_le_exp (π * (Real.exp (lam * a) - 1))
            linarith
        _ = Real.exp ((s / a) * (Real.exp (lam * a) - 1)) := by
            rw [← Real.exp_nat_mul, ← hkπ]; ring_nf
    have hlin : lam * a * (k * π) = lam * s := by
      rw [hkπ]; field_simp
    have han := analytic lam hl0 hl1 s a hs0 hs1 ha0 ha1
    linarith
  have hfac : ∀ o : Fin k → Outcome3, Real.exp (lam * (σ * (copyMean w o - expect ρ A))) =
      Real.exp (-(lam * σ * expect ρ A)) * Real.exp (lam * σ * copyMean w o) := by
    intro o; rw [← Real.exp_add]; ring_nf
  show ∑ o, p o * Real.exp (lam * (σ * (copyMean w o - expect ρ A))) ≤ _
  simp only [hfac]
  have hsum : ∑ o, p o * (Real.exp (-(lam * σ * expect ρ A)) * Real.exp (lam * σ * copyMean w o)) =
      Real.exp (-(lam * σ * expect ρ A)) * ∑ o, p o * Real.exp (lam * σ * copyMean w o) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  rw [hsum]
  calc Real.exp (-(lam * σ * expect ρ A)) * ∑ o, p o * Real.exp (lam * σ * copyMean w o)
      ≤ Real.exp (-(lam * σ * expect ρ A)) * (1 + lam * σ * expect ρ A + ∑ o, p o * φ (Ncnt o)) :=
        mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    _ ≤ Real.exp (-(lam * σ * expect ρ A)) * Real.exp (lam * σ * expect ρ A + ∑ o, p o * φ (Ncnt o)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have := Real.add_one_le_exp (lam * σ * expect ρ A + ∑ o, p o * φ (Ncnt o))
        linarith
    _ = Real.exp (∑ o, p o * φ (Ncnt o)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (1.95 * lam ^ 2 / (2 * (1 - lam))) := Real.exp_le_exp.mpr hR

/-- one tail of the array estimator -/
lemma array_tail (ρ A : Matrix ι ι ℂ) (hρ : IsFullRank ρ) (w : ℝ) (hw0 : 0 < w)
    (K : Outcome3 → Matrix ι ι ℂ) (hK : IsWeakMeasChannel ρ A w (2 / Real.sqrt 3 * w) K lam3)
    (k : ℕ) (hk : 1 ≤ k) (hkw : 2 ≤ (k : ℝ) * w) (S : ℕ) (lam : ℝ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 0.205) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    ∑ o : Fin S → Fin k → Outcome3,
        (if t ≤ ∑ s, σ * (copyMean w (o s) - expect ρ A) then repeatArrayProb ρ K o else 0) ≤
      Real.exp (-lam * t) * Real.exp (1.95 * lam ^ 2 / (2 * (1 - lam))) ^ S := by
  have hρpsd : ρ.PosSemidef := hρ.1.posSemidef
  set p : (Fin k → Outcome3) → ℝ := fun o => seqProb ρ (fun _ : Fin k => K) o with hpdef
  have hp0 : ∀ o, 0 ≤ p o := fun o => seqProb_nonneg ρ hρpsd K o
  have hP : ∀ o : Fin S → Fin k → Outcome3, repeatArrayProb ρ K o = ∏ s, p (o s) := fun o => rfl
  have hP0 : ∀ o : Fin S → Fin k → Outcome3, 0 ≤ repeatArrayProb ρ K o := by
    intro o; rw [hP]; exact Finset.prod_nonneg fun s _ => hp0 _
  have hind : ∀ o : Fin S → Fin k → Outcome3,
      (if t ≤ ∑ s, σ * (copyMean w (o s) - expect ρ A) then repeatArrayProb ρ K o else 0) ≤
        Real.exp (-lam * t) * ∏ s, (p (o s) * Real.exp (lam * (σ * (copyMean w (o s) - expect ρ A)))) := by
    intro o
    rw [Finset.prod_mul_distrib, ← hP, ← Real.exp_sum]
    split_ifs with h
    · have h1 : 1 ≤ Real.exp (-lam * t) * Real.exp (∑ s, lam * (σ * (copyMean w (o s) - expect ρ A))) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        rw [← Finset.mul_sum]
        nlinarith
      nlinarith [hP0 o]
    · have : 0 ≤ Real.exp (-lam * t) * Real.exp (∑ s, lam * (σ * (copyMean w (o s) - expect ρ A))) :=
        by positivity
      nlinarith [hP0 o]
  calc ∑ o : Fin S → Fin k → Outcome3,
        (if t ≤ ∑ s, σ * (copyMean w (o s) - expect ρ A) then repeatArrayProb ρ K o else 0)
      ≤ ∑ o : Fin S → Fin k → Outcome3,
          Real.exp (-lam * t) * ∏ s, (p (o s) * Real.exp (lam * (σ * (copyMean w (o s) - expect ρ A)))) :=
        Finset.sum_le_sum fun o _ => hind o
    _ = Real.exp (-lam * t) * ∏ _s : Fin S, ∑ y : Fin k → Outcome3,
          p y * Real.exp (lam * (σ * (copyMean w y - expect ρ A))) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Fintype.prod_sum]
    _ ≤ Real.exp (-lam * t) * Real.exp (1.95 * lam ^ 2 / (2 * (1 - lam))) ^ S := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc ∏ _s : Fin S, ∑ y : Fin k → Outcome3,
              p y * Real.exp (lam * (σ * (copyMean w y - expect ρ A)))
            ≤ ∏ _s : Fin S, Real.exp (1.95 * lam ^ 2 / (2 * (1 - lam))) := by
              apply Finset.prod_le_prod
              · intro s _
                exact Finset.sum_nonneg fun y _ => mul_nonneg (hp0 y) (Real.exp_pos _).le
              · intro s _
                exact copy_mgf ρ A hρ w hw0 K hK k hk hkw lam hl0 hl1 σ hσ
          _ = Real.exp (1.95 * lam ^ 2 / (2 * (1 - lam))) ^ S := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end L2T


open L2T in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ A : Matrix ι ι ℂ) (w : ℝ)
    (K : Outcome3 → Matrix ι ι ℂ) (hρ : IsFullRank ρ) (hA : A.IsHermitian) (hAn : opNorm A ≤ 1)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hK : IsWeakMeasChannel ρ A w (2 / Real.sqrt 3 * w) K lam3)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (S : ℕ) (hS : (3.9 + 2 * ε) * Real.log (2 / δ) / ε ^ 2 ≤ S) :
    (∑ o : Fin S → Fin ⌈2 / w⌉₊ → Outcome3, repeatArrayProb ρ K o * arrayMean w o =
        expect ρ A) ∧
    (1 - δ ≤ ∑ o : Fin S → Fin ⌈2 / w⌉₊ → Outcome3,
        if |arrayMean w o - expect ρ A| ≤ ε then repeatArrayProb ρ K o else 0) ∧
    (∑ o : Fin ⌈2 / w⌉₊ → Outcome3, seqPost ρ (fun _ => K) o = ρ) := by
  set k := ⌈2 / w⌉₊ with hkdef
  have hkw' : 2 / w ≤ k := Nat.le_ceil _
  have hkw : 2 ≤ (k : ℝ) * w := by
    have := (div_le_iff₀ hw0).mp hkw'
    linarith
  have hk : 1 ≤ k := by
    have h2 : (2 : ℝ) ≤ 2 / w := by rw [le_div_iff₀ hw0]; linarith
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hKr := hK.1
  have hKMS := hK.2.1
  have hfix := kraus_fix ρ hρ K hKr hKMS
  have hρpsd : ρ.PosSemidef := hρ.1.posSemidef
  have hρ1 : ρ.trace.re = 1 := by rw [hρ.2]; simp
  set p : (Fin k → Outcome3) → ℝ := fun o => seqProb ρ (fun _ : Fin k => K) o with hpdef
  have hp1 : ∑ o, p o = 1 := by rw [hpdef]; simp only; rw [sum_seqProb ρ K hfix k, hρ1]
  have hP : ∀ o : Fin S → Fin k → Outcome3, repeatArrayProb ρ K o = ∏ s, p (o s) := fun o => rfl
  have hPsum : ∑ o : Fin S → Fin k → Outcome3, repeatArrayProb ρ K o = 1 := by
    simp only [hP]
    rw [← Fintype.prod_sum]
    simp [hp1]
  have hmean := copy_unbiased ρ A hρ w hw0 K hK k hk
  have hSpos : (0 : ℝ) < S := by
    have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    exact lt_of_lt_of_le (by positivity) hS
  refine ⟨?_, ?_, sum_seqPost ρ K hfix k⟩
  · -- unbiasedness
    have hcol : ∀ s : Fin S, ∑ o : Fin S → Fin k → Outcome3, repeatArrayProb ρ K o * copyMean w (o s) =
        expect ρ A := by
      intro s
      have hrw : ∀ o : Fin S → Fin k → Outcome3, repeatArrayProb ρ K o * copyMean w (o s) =
          ∏ t, (p (o t) * (if t = s then copyMean w (o t) else 1)) := by
        intro o
        rw [Finset.prod_mul_distrib, ← hP, Finset.prod_ite_eq' Finset.univ s]
        simp
      simp only [hrw]
      rw [← Fintype.prod_sum (fun (t : Fin S) (y : Fin k → Outcome3) =>
        p y * (if t = s then copyMean w y else 1))]
      have hval : ∀ t : Fin S, ∑ y : Fin k → Outcome3, p y * (if t = s then copyMean w y else 1) =
          if t = s then expect ρ A else 1 := by
        intro t
        split_ifs
        · exact hmean
        · simp only [mul_one]; exact hp1
      simp only [hval]
      rw [Finset.prod_ite_eq' Finset.univ s]
      simp
    unfold arrayMean
    simp only [mul_div_assoc', Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · -- concentration
    set lam := ε / (1.95 + ε) with hlam
    have hl0 : 0 ≤ lam := by positivity
    have hl1 : lam ≤ 0.205 := by
      rw [hlam, div_le_iff₀ (by positivity)]
      norm_num
      linarith
    set B := 1.95 * lam ^ 2 / (2 * (1 - lam)) with hB
    have hval : Real.exp (-lam * (S * ε)) * Real.exp B ^ S ≤ δ / 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have halg : -lam * (S * ε) + S * B = -(S * ε ^ 2 / (2 * (1.95 + ε))) := by
        rw [hB, hlam]
        field_simp
        ring
      rw [halg]
      have hge : Real.log (2 / δ) ≤ S * ε ^ 2 / (2 * (1.95 + ε)) := by
        rw [le_div_iff₀ (by positivity)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp hS
        nlinarith
      calc Real.exp (-(S * ε ^ 2 / (2 * (1.95 + ε)))) ≤ Real.exp (-Real.log (2 / δ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = δ / 2 := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
            field_simp
    have hup := array_tail ρ A hρ w hw0 K hK k hk hkw S lam hl0 hl1 1 (Or.inl rfl) (S * ε)
    have hlo := array_tail ρ A hρ w hw0 K hK k hk hkw S lam hl0 hl1 (-1) (Or.inr rfl) (S * ε)
    have hP0 : ∀ o : Fin S → Fin k → Outcome3, 0 ≤ repeatArrayProb ρ K o := by
      intro o; rw [hP]
      exact Finset.prod_nonneg fun s _ => seqProb_nonneg ρ hρpsd K _
    -- pointwise: good + up + low ≥ total
    have hpt : ∀ o : Fin S → Fin k → Outcome3, repeatArrayProb ρ K o ≤
        (if |arrayMean w o - expect ρ A| ≤ ε then repeatArrayProb ρ K o else 0) +
        (if S * ε ≤ ∑ s, (1 : ℝ) * (copyMean w (o s) - expect ρ A) then repeatArrayProb ρ K o else 0) +
        (if S * ε ≤ ∑ s, (-1 : ℝ) * (copyMean w (o s) - expect ρ A) then repeatArrayProb ρ K o else 0) := by
      intro o
      have hdiff : arrayMean w o - expect ρ A = (∑ s, (copyMean w (o s) - expect ρ A)) / S := by
        unfold arrayMean
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      by_cases hg : |arrayMean w o - expect ρ A| ≤ ε
      · rw [if_pos hg]
        have h1 : 0 ≤ (if S * ε ≤ ∑ s, (1 : ℝ) * (copyMean w (o s) - expect ρ A) then repeatArrayProb ρ K o else 0) := by
          split_ifs <;> simp [hP0 o]
        have h2 : 0 ≤ (if S * ε ≤ ∑ s, (-1 : ℝ) * (copyMean w (o s) - expect ρ A) then repeatArrayProb ρ K o else 0) := by
          split_ifs <;> simp [hP0 o]
        linarith
      · rw [if_neg hg]
        push_neg at hg
        rw [hdiff, abs_div, abs_of_pos hSpos, lt_div_iff₀ hSpos] at hg
        rcases le_or_gt 0 (∑ s, (copyMean w (o s) - expect ρ A)) with h | h
        · rw [abs_of_nonneg h] at hg
          have hc : S * ε ≤ ∑ s, (1 : ℝ) * (copyMean w (o s) - expect ρ A) := by
            simp only [one_mul]; linarith
          rw [if_pos hc]
          have h2 : 0 ≤ (if S * ε ≤ ∑ s, (-1 : ℝ) * (copyMean w (o s) - expect ρ A) then repeatArrayProb ρ K o else 0) := by
            split_ifs <;> simp [hP0 o]
          linarith
        · rw [abs_of_neg h] at hg
          have hc : S * ε ≤ ∑ s, (-1 : ℝ) * (copyMean w (o s) - expect ρ A) := by
            simp only [neg_one_mul, Finset.sum_neg_distrib]; linarith
          rw [if_pos hc]
          have h1 : 0 ≤ (if S * ε ≤ ∑ s, (1 : ℝ) * (copyMean w (o s) - expect ρ A) then repeatArrayProb ρ K o else 0) := by
            split_ifs <;> simp [hP0 o]
          linarith
    have hsum := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => hpt o)
    rw [hPsum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    rw [← hB] at hup hlo
    linarith
