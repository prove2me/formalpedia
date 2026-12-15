-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P63.classical_branches_minEntropy
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:30:37.221848+00:00
-- url     : https://prove2.me/submissions/433feac4-58cb-4b3a-9082-9e0f10e0b839

import Definitions.hex_00.hex_c2.Def_QAlgorithms_Papers_Independent_Intakenext100_P63

noncomputable section

open QAlgorithms Filter

open QAlgorithms.Papers.Independent.Information100.P63 (Mat)

open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

open QAlgorithms.Papers.Independent.Information100.P71 (channelPower dilationMap SupportIncluded)

open QAlgorithms.Papers.Independent.Bridge50.P47 (SymmetricIndex universalSymmetricDilation)

open QAlgorithms.Learning (IsDistribution)

open QAlgorithms.Papers.Independent.Intakenext100.P63

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

namespace CBM

section gen
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma spec_eq {b : Matrix I I ℂ} (hb : b.IsHermitian) :
    b = (hb.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun k => ((hb.eigenvalues k : ℝ) : ℂ)) * star (hb.eigenvectorUnitary : Matrix I I ℂ) := by
  conv_lhs => rw [hb.spectral_theorem]
  simp [Function.comp_def]

lemma traceNorm_herm {Δ : Matrix I I ℂ} (hΔ : Δ.IsHermitian) :
    traceNorm Δ = ∑ i, |hΔ.eigenvalues i| := by
  have hsa : IsSelfAdjoint Δ := hΔ
  unfold traceNorm
  have h1 : Δᴴ * Δ = cfc (fun x : ℝ => x ^ 2) Δ := by
    rw [cfc_pow (fun x : ℝ => x) 2 Δ, cfc_id' ℝ Δ, hΔ.eq, pow_two]
  rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) Δ]
  have h2 : (Real.sqrt ∘ fun x : ℝ => x ^ 2) = fun x => |x| := by
    funext x; simp [Real.sqrt_sq_eq_abs]
  rw [h2, hΔ.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp

/-- conjugating a diagonal matrix by the eigenvector unitary -/
lemma conj_psd {Δ : Matrix I I ℂ} (hΔ : Δ.IsHermitian) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ((hΔ.eigenvectorUnitary : Matrix I I ℂ) * Matrix.diagonal (fun k => ((f k : ℝ) : ℂ)) *
      star (hΔ.eigenvectorUnitary : Matrix I I ℂ)).PosSemidef := by
  rw [Matrix.star_eq_conjTranspose]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  refine Matrix.PosSemidef.diagonal fun k => ?_
  exact Complex.zero_le_real.2 (hf k)

lemma one_eq_conj {Δ : Matrix I I ℂ} (hΔ : Δ.IsHermitian) :
    (1 : Matrix I I ℂ) = (hΔ.eigenvectorUnitary : Matrix I I ℂ) * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) *
      star (hΔ.eigenvectorUnitary : Matrix I I ℂ) := by
  have : Matrix.diagonal (fun _ : I => ((1 : ℝ) : ℂ)) = 1 := by
    simp
  rw [this, Matrix.mul_one]; exact (Unitary.coe_mul_star_self _).symm

lemma diag_add (f g : I → ℝ) : Matrix.diagonal (fun k => ((f k + g k : ℝ) : ℂ)) =
    Matrix.diagonal (fun k => ((f k : ℝ) : ℂ)) + Matrix.diagonal (fun k => ((g k : ℝ) : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]

lemma diag_sub (f g : I → ℝ) : Matrix.diagonal (fun k => ((f k - g k : ℝ) : ℂ)) =
    Matrix.diagonal (fun k => ((f k : ℝ) : ℂ)) - Matrix.diagonal (fun k => ((g k : ℝ) : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]

/-- existence of the sign operator -/
lemma exists_sign {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    ∃ S : Matrix I I ℂ, (1 - S).PosSemidef ∧ (1 + S).PosSemidef ∧
      traceNorm H = (S * H).trace.re := by
  set U : Matrix I I ℂ := (hH.eigenvectorUnitary : Matrix I I ℂ) with hU
  have h1 : U * star U = 1 := Unitary.coe_mul_star_self _
  have h2 : star U * U = 1 := Unitary.coe_star_mul_self _
  set sg : I → ℝ := fun k => if 0 ≤ hH.eigenvalues k then 1 else -1 with hsg
  have hsg1 : ∀ k, sg k ≤ 1 := fun k => by simp only [hsg]; split_ifs <;> norm_num
  have hsg2 : ∀ k, -1 ≤ sg k := fun k => by simp only [hsg]; split_ifs <;> norm_num
  refine ⟨U * Matrix.diagonal (fun k => ((sg k : ℝ) : ℂ)) * star U, ?_, ?_, ?_⟩
  · have := conj_psd hH (fun k => 1 - sg k) (fun k => by linarith [hsg1 k])
    rw [diag_sub, Matrix.mul_sub, Matrix.sub_mul, ← one_eq_conj hH] at this
    exact this
  · have := conj_psd hH (fun k => 1 + sg k) (fun k => by linarith [hsg2 k])
    rw [diag_add, Matrix.mul_add, Matrix.add_mul, ← one_eq_conj hH] at this
    exact this
  · rw [traceNorm_herm hH]
    conv_rhs => rw [spec_eq hH]
    rw [← hU]
    have : U * Matrix.diagonal (fun k => ((sg k : ℝ) : ℂ)) * star U *
        (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * star U) =
        U * (Matrix.diagonal (fun k => ((sg k : ℝ) : ℂ)) *
          Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ))) * star U := by
      calc _ = U * Matrix.diagonal (fun k => ((sg k : ℝ) : ℂ)) * (star U * U) *
            Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * star U := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_cycle, h2, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [hsg]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring

/-- duality inequality -/
lemma trace_le_eigs {X S : Matrix I I ℂ} (hX : X.IsHermitian)
    (h1 : (1 - S).PosSemidef) (h2 : (1 + S).PosSemidef) :
    (S * X).trace.re ≤ ∑ i, |hX.eigenvalues i| := by
  set U : Matrix I I ℂ := (hX.eigenvectorUnitary : Matrix I I ℂ) with hU
  have hu1 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hu2 : star U * U = 1 := Unitary.coe_star_mul_self _
  set W : Matrix I I ℂ := star U * S * U with hW
  have hW1 : (1 - W).PosSemidef := by
    have := h1.conjTranspose_mul_mul_same U
    rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu2] at this
    exact this
  have hW2 : (1 + W).PosSemidef := by
    have := h2.conjTranspose_mul_mul_same U
    rw [← Matrix.star_eq_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu2] at this
    exact this
  have htr : (S * X).trace = ∑ i, W i i * ((hX.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [spec_eq hX]
    rw [← hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← hW, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have a1 : (W i i).re ≤ 1 := by
    have := (Complex.nonneg_iff.1 (hW1.diag_nonneg (i := i))).1
    simp at this; linarith
  have a2 : -1 ≤ (W i i).re := by
    have := (Complex.nonneg_iff.1 (hW2.diag_nonneg (i := i))).1
    simp at this; linarith
  rw [Complex.re_mul_ofReal]
  rcases le_total 0 (hX.eigenvalues i) with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

lemma trace_le_traceNorm {X S : Matrix I I ℂ} (hX : X.IsHermitian)
    (h1 : (1 - S).PosSemidef) (h2 : (1 + S).PosSemidef) :
    (S * X).trace.re ≤ traceNorm X := by
  rw [traceNorm_herm hX]; exact trace_le_eigs hX h1 h2

lemma trace_le_trace {X S : Matrix I I ℂ} (hX : X.PosSemidef)
    (h1 : (1 - S).PosSemidef) (h2 : (1 + S).PosSemidef) :
    (S * X).trace.re ≤ X.trace.re := by
  refine (trace_le_eigs hX.1 h1 h2).trans (le_of_eq ?_)
  rw [hX.1.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum, RCLike.ofReal_real_eq_id, id]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg (hX.eigenvalues_nonneg i)]; simp

end gen

section norms
open scoped Matrix.Norms.L2Operator MatrixOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma norm_psd {rho : Matrix I I ℂ} (h : rho.IsHermitian) (L : ℝ) (hL : specNorm rho ≤ L) :
    ((L : ℂ) • (1 : Matrix I I ℂ) - rho).PosSemidef := by
  have hsa : IsSelfAdjoint rho := h
  have h1 : rho ≤ algebraMap ℝ (Matrix I I ℂ) ‖rho‖ := hsa.le_algebraMap_norm_self
  rw [Matrix.le_iff] at h1
  have h2 : (((L - ‖rho‖ : ℝ) : ℂ) • (1 : Matrix I I ℂ)).PosSemidef := by
    have h0 : (0:ℝ) ≤ L - ‖rho‖ := sub_nonneg.2 hL
    have := (Matrix.PosSemidef.one (n := I) (R := ℂ)).smul (Complex.zero_le_real.2 h0)
    exact this
  have := h2.add h1
  convert this using 1
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
  ring

lemma specNorm_nonneg (X : Matrix I I ℂ) : 0 ≤ specNorm X := by
  have : specNorm X = ‖X‖ := rfl
  rw [this]; exact norm_nonneg _

end norms

section blocks
open scoped MatrixOrder
variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

lemma blockDiagonal_psd (B : J → Matrix A A ℂ) (hB : ∀ j, (B j).PosSemidef) :
    (Matrix.blockDiagonal B).PosSemidef := by
  have : ∀ j, ∃ C : Matrix A A ℂ, B j = Cᴴ * C := fun j => by
    have h0 : 0 ≤ B j := Matrix.nonneg_iff_posSemidef.2 (hB j)
    refine ⟨CFC.sqrt (B j), ?_⟩
    rw [← Matrix.star_eq_conjTranspose, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
      CFC.sqrt_mul_sqrt_self _ h0]
  choose C hC using this
  have : Matrix.blockDiagonal B = (Matrix.blockDiagonal C)ᴴ * Matrix.blockDiagonal C := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    congr 1; funext j; exact hC j
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma qc_eq (q : J → ℝ) (rho : J → Mat A) :
    qcBranchDensity q rho = Matrix.blockDiagonal (fun j => (q j : ℂ) • rho j) := by
  ext ⟨a, j⟩ ⟨b, k⟩
  simp only [qcBranchDensity, Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul]

lemma qc_density (q : J → ℝ) (hq : IsDistribution q) (rho : J → Mat A)
    (hrho : ∀ j, IsDensityMatrix (rho j)) : IsDensityMatrix (qcBranchDensity q rho) := by
  rw [qc_eq]
  refine ⟨blockDiagonal_psd _ fun j => (hrho j).1.smul (Complex.zero_le_real.2 (hq.1 j)), ?_⟩
  rw [Matrix.trace_blockDiagonal]
  simp only [Matrix.trace_smul, (hrho _).2, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sum, hq.2]; simp

end blocks

section cme
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]

lemma cme_le (r : Mat (A × B)) (hr : IsDensityMatrix r) :
    QAlgorithms.Papers.Independent.Information100.P67.conditionalMinEntropy r ≤
      ((Real.logb 2 (Fintype.card A) : ℝ) : EReal) := by
  unfold QAlgorithms.Papers.Independent.Information100.P67.conditionalMinEntropy
  refine sSup_le ?_
  rintro h ⟨lam, rfl, sigma, hs, hpsd⟩
  rw [EReal.coe_le_coe_iff]
  have htr := hpsd.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, hr.2] at htr
  have hk : (Matrix.kronecker (1 : Matrix A A ℂ) sigma).trace = (Fintype.card A : ℂ) := by
    have := Matrix.trace_kronecker (1 : Matrix A A ℂ) sigma
    rw [show Matrix.kronecker (1 : Matrix A A ℂ) sigma = Matrix.kroneckerMap (· * ·) 1 sigma from rfl,
      this, hs.2, Matrix.trace_one]; simp
  rw [hk, smul_eq_mul] at htr
  have hc : (Real.rpow 2 (-lam) : ℂ) * (Fintype.card A : ℂ) - 1 =
      ((Real.rpow 2 (-lam) * (Fintype.card A : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hc] at htr
  have h0 : (0:ℝ) ≤ Real.rpow 2 (-lam) * (Fintype.card A : ℝ) - 1 := Complex.zero_le_real.1 htr
  have hcard : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (-lam) * (Fintype.card A : ℝ) := by
    have : Real.rpow 2 (-lam) = (2:ℝ) ^ (-lam) := rfl
    rw [this] at h0; linarith
  have h2 : (2:ℝ) ^ lam ≤ Fintype.card A := by
    rw [Real.rpow_neg (by norm_num)] at h1
    have hp : (0:ℝ) < (2:ℝ) ^ lam := Real.rpow_pos_of_pos (by norm_num) _
    rw [inv_mul_eq_div, le_div_iff₀ hp] at h1
    linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) hcard]
  exact h2

lemma cmb_le (r : Mat (A × B)) (hr : IsDensityMatrix r) :
    conditionalMinBits r ≤ Real.logb 2 (Fintype.card A) := by
  unfold conditionalMinBits
  have h := cme_le r hr
  have hlog : (0:ℝ) ≤ Real.logb 2 (Fintype.card A) := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Fintype.card_pos
  by_cases hb : QAlgorithms.Papers.Independent.Information100.P67.conditionalMinEntropy r = ⊥
  · rw [hb]; simpa using hlog
  · have := EReal.toReal_le_toReal h hb (EReal.coe_ne_top _)
    simpa using this

end cme

section main1
variable {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J] [DecidableEq J]

lemma branch_bound (q : J → ℝ) (hq : IsDistribution q) (rho : J → Mat A)
    (hrho : ∀ j, IsDensityMatrix (rho j)) (m : ℝ) (hm : ∀ j, m ≤ stateMinBits (rho j)) :
    m ≤ conditionalMinBits (qcBranchDensity q rho) := by
  have hden := qc_density q hq rho hrho
  have hle := cme_le _ hden
  have hge : (m : EReal) ≤
      QAlgorithms.Papers.Independent.Information100.P67.conditionalMinEntropy
        (qcBranchDensity q rho) := by
    unfold QAlgorithms.Papers.Independent.Information100.P67.conditionalMinEntropy
    refine le_sSup ⟨m, rfl, Matrix.diagonal (fun j => (q j : ℂ)), ⟨?_, ?_⟩, ?_⟩
    · exact Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.2 (hq.1 j)
    · rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hq.2]; simp
    · have heq : (Real.rpow 2 (-m) : ℂ) • Matrix.kronecker (1 : Matrix A A ℂ)
            (Matrix.diagonal (fun j => (q j : ℂ))) - qcBranchDensity q rho =
          Matrix.blockDiagonal (fun j => (q j : ℂ) •
            ((Real.rpow 2 (-m) : ℂ) • (1 : Matrix A A ℂ) - rho j)) := by
        ext ⟨a, j⟩ ⟨b, k⟩
        simp only [qcBranchDensity, Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.sub_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.diagonal_apply]
        by_cases hjk : j = k
        · subst hjk
          by_cases hab : a = b
          · subst hab; simp; ring
          · simp [hab]
        · simp [hjk]
      rw [heq]
      refine blockDiagonal_psd _ fun j => ?_
      refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.2 (hq.1 j))
      refine norm_psd (hrho j).1.1 _ ?_
      have h1 := hm j
      unfold stateMinBits at h1
      have hn : 0 ≤ specNorm (rho j) := specNorm_nonneg _
      rcases hn.eq_or_lt with h0 | h0
      · rw [← h0]; exact (Real.rpow_pos_of_pos (by norm_num) _).le
      · have : Real.logb 2 (specNorm (rho j)) ≤ -m := by linarith
        exact (Real.logb_le_iff_le_rpow (by norm_num) h0).1 this
  unfold conditionalMinBits
  have := EReal.toReal_le_toReal hge (EReal.coe_ne_bot _) (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle)
  simpa using this

end main1

section main2
variable {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J] [DecidableEq J]

def blk (S : Mat (A × J)) (j : J) : Mat A := Matrix.of fun a b => S (a, j) (b, j)

lemma traceNorm_zero' : traceNorm (0 : Mat A) = 0 := by
  rw [traceNorm_herm (Matrix.isHermitian_zero)]
  have h : traceNorm (0 : Mat A) = 0 := by
    unfold traceNorm
    simp [cfc_zero]
  rw [traceNorm_herm (Matrix.isHermitian_zero)] at h
  exact h

lemma trace_block (S : Mat (A × J)) (B : J → Mat A) :
    (S * Matrix.blockDiagonal B).trace =
      ∑ j, (blk S j * B j).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, blk, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma sub_block_psd (S : Mat (A × J)) (h : (1 - S).PosSemidef) (j : J) :
    (1 - blk S j).PosSemidef := by
  have := h.submatrix (fun a : A => (a, j))
  convert this using 1
  ext a b
  simp [Matrix.sub_apply, Matrix.one_apply, blk]

lemma add_block_psd (S : Mat (A × J)) (h : (1 + S).PosSemidef) (j : J) :
    (1 + blk S j).PosSemidef := by
  have := h.submatrix (fun a : A => (a, j))
  convert this using 1
  ext a b
  simp [Matrix.add_apply, Matrix.one_apply, blk]

lemma neg_trace_le {X S : Mat A} (hX : IsDensityMatrix X)
    (h1 : (1 - S).PosSemidef) (h2 : (1 + S).PosSemidef) :
    -1 ≤ (S * X).trace.re := by
  have h := trace_le_trace (S := -S) hX.1 (by simpa using h2) (by simpa [sub_eq_add_neg] using h1)
  rw [hX.2] at h
  simp only [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, Complex.one_re] at h
  linarith

lemma dist_bound (q : J → ℝ) (hq : IsDistribution q) (rho R : J → Mat A)
    (hrho : ∀ j, IsDensityMatrix (rho j)) (hR : ∀ j, IsDensityMatrix (R j))
    (T : Finset J) (eps : ℝ) (he : 0 ≤ eps)
    (hT : 0 < ∑ j ∈ T, q j)
    (hclose : ∀ j ∈ T, traceNorm (rho j - R j) / 2 ≤ eps) :
    traceNorm (qcBranchDensity q rho -
      qcBranchDensity (fun j => if j ∈ T then q j / ∑ j ∈ T, q j else 0) R) ≤
      2 * eps + 2 * (1 - ∑ j ∈ T, q j) := by
  set qT := ∑ j ∈ T, q j with hqT
  set q' : J → ℝ := fun j => if j ∈ T then q j / qT else 0 with hq'
  have hqT1 : qT ≤ 1 := by
    rw [← hq.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hq.1 j
  have hD : qcBranchDensity q rho - qcBranchDensity q' R =
      Matrix.blockDiagonal (fun j => (q j : ℂ) • rho j - (q' j : ℂ) • R j) := by
    rw [qc_eq, qc_eq, ← Matrix.blockDiagonal_sub]; rfl
  have hH : (qcBranchDensity q rho - qcBranchDensity q' R).IsHermitian := by
    rw [hD]
    unfold Matrix.IsHermitian
    rw [Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext j
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      (hrho j).1.1.eq, (hR j).1.1.eq]
    simp
  obtain ⟨S, hS1, hS2, hS⟩ := exists_sign hH
  rw [hS, hD, trace_block, Complex.re_sum]
  have hterm : ∀ j, ((blk S j *
      ((q j : ℂ) • rho j - (q' j : ℂ) • R j)).trace).re ≤
      if j ∈ T then 2 * eps * q j + (q j / qT - q j) else q j := by
    intro j
    have b1 := sub_block_psd S hS1 j
    have b2 := add_block_psd S hS2 j
    by_cases hj : j ∈ T
    · rw [if_pos hj]
      have hsplit : (q j : ℂ) • rho j - (q' j : ℂ) • R j =
          (q j : ℂ) • (rho j - R j) + ((q j - q' j : ℝ) : ℂ) • R j := by
        push_cast; rw [smul_sub, sub_smul]; abel
      rw [hsplit, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have hherm : (rho j - R j).IsHermitian := (hrho j).1.1.sub (hR j).1.1
      have t1 := trace_le_traceNorm hherm b1 b2
      have t2 := neg_trace_le (hR j) b1 b2
      have hq'j : q' j = q j / qT := by simp [hq', hj]
      have hge : q j ≤ q j / qT := by
        rw [le_div_iff₀ hT]; nlinarith [hq.1 j]
      have hc := hclose j hj
      have hqj := hq.1 j
      rw [hq'j]
      nlinarith
    · rw [if_neg hj]
      have hq'j : q' j = 0 := by simp [hq', hj]
      rw [hq'j]
      simp only [Complex.ofReal_zero, zero_smul, sub_zero]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have t := trace_le_trace (hrho j).1 b1 b2
      rw [(hrho j).2, Complex.one_re] at t
      nlinarith [hq.1 j]
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.sum_add_sum_compl T]
  have s1 : ∑ j ∈ T, (if j ∈ T then 2 * eps * q j + (q j / qT - q j) else q j) =
      2 * eps * qT + (1 - qT) := by
    rw [Finset.sum_congr rfl (fun j hj => if_pos hj)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      ← hqT, div_self hT.ne']
  have s2 : ∑ j ∈ Tᶜ, (if j ∈ T then 2 * eps * q j + (q j / qT - q j) else q j) = 1 - qT := by
    rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_compl.1 hj))]
    have := Finset.sum_add_sum_compl T q
    rw [hq.2] at this; linarith
  rw [s1, s2]
  nlinarith

end main2

end CBM

open CBM in
theorem solution {A J : Type}
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (q : J → ℝ) (hq : IsDistribution q) (rho : J → Mat A)
    (hrho : ∀ j, IsDensityMatrix (rho j)) (eps delta : ℝ)
    (he : 0 ≤ eps) (hd0 : 0 ≤ delta) (hd1 : delta < 1)
    (T : Finset J) (hT : ∑ j ∈ Tᶜ, q j ≤ delta) :
    (sInf (Set.range (fun j => stateMinBits (rho j))) ≤ conditionalMinBits (qcBranchDensity q rho)) ∧
    (sInf {h | ∃ j ∈ T, h = traceSmoothStateMinBits eps (rho j)} ≤
      traceSmoothConditionalMinBits (eps + delta) (qcBranchDensity q rho)) := by
  constructor
  · refine branch_bound q hq rho hrho _ fun j => ?_
    exact csInf_le (Set.finite_range _).bddBelow ⟨j, rfl⟩
  · have hsum := Finset.sum_add_sum_compl T q
    rw [hq.2] at hsum
    have hqT : 0 < ∑ j ∈ T, q j := by linarith
    have hTne : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hqT; simp at hqT
    obtain ⟨j0, hj0⟩ := hTne
    set F : J → ℝ := fun j => traceSmoothStateMinBits eps (rho j) with hF
    have hset : {h | ∃ j ∈ T, h = traceSmoothStateMinBits eps (rho j)} = ((T.image F : Finset ℝ) : Set ℝ) := by
      ext h; simp [hF, eq_comm]
    have hbdd : BddBelow {h | ∃ j ∈ T, h = traceSmoothStateMinBits eps (rho j)} := by
      rw [hset]; exact (Finset.image F T).bddBelow
    set s := sInf {h | ∃ j ∈ T, h = traceSmoothStateMinBits eps (rho j)} with hs
    have hsle : ∀ j ∈ T, s ≤ F j := fun j hj => csInf_le hbdd ⟨j, hj, rfl⟩
    have hbddR : BddAbove {h | ∃ r : Mat (A × J), IsDensityMatrix r ∧
        traceNorm (qcBranchDensity q rho - r) / 2 ≤ eps + delta ∧ h = conditionalMinBits r} := by
      refine ⟨Real.logb 2 (Fintype.card A), ?_⟩
      rintro h ⟨r, hr, -, rfl⟩
      exact cmb_le r hr
    refine le_of_forall_pos_le_add fun γ hγ => ?_
    have hwit : ∀ j ∈ T, ∃ r : Mat A, IsDensityMatrix r ∧ s - γ ≤ stateMinBits r ∧
        traceNorm (rho j - r) / 2 ≤ eps := by
      intro j hj
      have hne : {h | ∃ r : Mat A, IsDensityMatrix r ∧ traceNorm (rho j - r) / 2 ≤ eps ∧
          h = stateMinBits r}.Nonempty :=
        ⟨_, rho j, hrho j, by rw [sub_self, traceNorm_zero']; simpa using he, rfl⟩
      have hlt : s - γ < sSup {h | ∃ r : Mat A, IsDensityMatrix r ∧
          traceNorm (rho j - r) / 2 ≤ eps ∧ h = stateMinBits r} := by
        have := hsle j hj
        simp only [hF, traceSmoothStateMinBits] at this
        linarith
      obtain ⟨h, ⟨r, hr, hc, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup hne hlt
      exact ⟨r, hr, hlt'.le, hc⟩
    have hall : ∀ j, ∃ r : Mat A, IsDensityMatrix r ∧ s - γ ≤ stateMinBits r ∧
        (j ∈ T → traceNorm (rho j - r) / 2 ≤ eps) := by
      intro j
      by_cases hj : j ∈ T
      · obtain ⟨r, h1, h2, h3⟩ := hwit j hj
        exact ⟨r, h1, h2, fun _ => h3⟩
      · obtain ⟨r, h1, h2, -⟩ := hwit j0 hj0
        exact ⟨r, h1, h2, fun h => absurd h hj⟩
    choose R hR1 hR2 hR3 using hall
    set q' : J → ℝ := fun j => if j ∈ T then q j / ∑ j ∈ T, q j else 0 with hq'
    have hq'd : IsDistribution q' := by
      refine ⟨fun j => ?_, ?_⟩
      · simp only [hq']; split_ifs
        · exact div_nonneg (hq.1 j) hqT.le
        · exact le_rfl
      · rw [← Finset.sum_add_sum_compl T q']
        have e1 : ∑ j ∈ T, q' j = ∑ j ∈ T, q j / ∑ j ∈ T, q j :=
          Finset.sum_congr rfl (fun j hj => by simp only [hq']; rw [if_pos hj])
        have e2 : ∑ j ∈ Tᶜ, q' j = 0 :=
          Finset.sum_eq_zero (fun j hj => by simp only [hq']; rw [if_neg (Finset.mem_compl.1 hj)])
        rw [e1, e2, ← Finset.sum_div, div_self hqT.ne', add_zero]
    have hdist := dist_bound q hq rho R hrho hR1 T eps he hqT (fun j hj => hR3 j hj)
    have hmem : conditionalMinBits (qcBranchDensity q' R) ∈ {h | ∃ r : Mat (A × J), IsDensityMatrix r ∧
        traceNorm (qcBranchDensity q rho - r) / 2 ≤ eps + delta ∧ h = conditionalMinBits r} := by
      refine ⟨_, qc_density q' hq'd R hR1, ?_, rfl⟩
      linarith
    have h1 := branch_bound q' hq'd R hR1 (s - γ) hR2
    have h2 := le_csSup hbddR hmem
    unfold traceSmoothConditionalMinBits
    linarith
