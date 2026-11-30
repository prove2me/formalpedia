-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.projected_davis_kahan
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:35.358767+00:00
-- url     : https://prove2.me/submissions/d6aa428f-ef84-4113-8928-fdd5f3c42415

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma braket_eq (a b : ι → ℂ) : braket a b = star a ⬝ᵥ b := rfl
lemma ip_eq_inner (a b : ι → ℂ) :
    star a ⬝ᵥ b = inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
lemma normSq2_eq_norm (v : ι → ℂ) :
    normSq2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [normSq2, Complex.normSq_eq_norm_sq]
lemma normSq2_nonneg (v : ι → ℂ) : 0 ≤ normSq2 v := by
  rw [normSq2_eq_norm]; positivity
lemma ip_self (v : ι → ℂ) : star v ⬝ᵥ v = (normSq2 v : ℂ) := by
  rw [ip_eq_inner, inner_self_eq_norm_sq_to_K, normSq2_eq_norm]; push_cast; rfl
lemma norm_mulVec_le (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤ ‖A‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
lemma norm_ip_le (a b : ι → ℂ) :
    ‖star a ⬝ᵥ b‖ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖ := by
  rw [ip_eq_inner]; exact norm_inner_le_norm _ _
lemma norm_ip_mulVec_le (A : Matrix ι ι ℂ) (a b : ι → ℂ) :
    ‖star a ⬝ᵥ (A *ᵥ b)‖ ≤ ‖A‖ * (‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖) := by
  calc ‖star a ⬝ᵥ (A *ᵥ b)‖ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 (A *ᵥ b) : EuclideanSpace ℂ ι)‖ := norm_ip_le _ _
    _ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * (‖A‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖) := by
        gcongr; exact norm_mulVec_le A b
    _ = _ := by ring
lemma re_ip_mulVec_le (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    |(star u ⬝ᵥ (A *ᵥ u)).re| ≤ ‖A‖ * normSq2 u := by
  rw [normSq2_eq_norm, sq]
  exact (Complex.abs_re_le_norm _).trans (norm_ip_mulVec_le A u u)
lemma ip_herm {A : Matrix ι ι ℂ} (hA : Aᴴ = A) (a b : ι → ℂ) :
    star a ⬝ᵥ (A *ᵥ b) = star (A *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, star_mulVec, hA]
lemma star_ip (a b : ι → ℂ) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
  rw [star_dotProduct, star_star, dotProduct_comm]
lemma trace_eq_rank_of_idem (P : Matrix ι ι ℂ) (h : P * P = P) : P.trace = (P.rank : ℂ) := by
  have hi : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  rfl
lemma psd_cs {N : Matrix ι ι ℂ} (hN : N.PosSemidef) (a b : ι → ℂ) :
    ‖star a ⬝ᵥ (N *ᵥ b)‖ ^ 2 ≤ (star a ⬝ᵥ (N *ᵥ a)).re * (star b ⬝ᵥ (N *ᵥ b)).re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
  have key : ∀ x y : ι → ℂ, star x ⬝ᵥ ((star B * B) *ᵥ y) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
    intro x y
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose]
  rw [key, key, key, ip_self, ip_self]
  simp only [Complex.ofReal_re]
  have := norm_ip_le (B *ᵥ a) (B *ᵥ b)
  rw [normSq2_eq_norm, normSq2_eq_norm]
  calc ‖star (B *ᵥ a) ⬝ᵥ (B *ᵥ b)‖ ^ 2 ≤ (‖(WithLp.toLp 2 (B *ᵥ a) : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 (B *ᵥ b) : EuclideanSpace ℂ ι)‖) ^ 2 := by
        gcongr
    _ = _ := by ring
lemma psd_rayleigh_le_trace {N : Matrix ι ι ℂ} (hN : N.PosSemidef) (v : ι → ℂ) :
    (star v ⬝ᵥ (N *ᵥ v)).re ≤ N.trace.re * normSq2 v := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
  have key : star v ⬝ᵥ ((star B * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose]
  rw [key, ip_self]
  simp only [Complex.ofReal_re]
  have htr : (star B * B).trace.re = ∑ i, ∑ j, Complex.normSq (B i j) := by
    rw [Matrix.trace, Finset.sum_comm]
    simp only [diag, mul_apply, star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp
  rw [htr, normSq2, normSq2, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have := norm_ip_le (fun j => star (B i j)) v
  have h1 : (B *ᵥ v) i = star (fun j => star (B i j)) ⬝ᵥ v := by
    simp [mulVec, dotProduct]
  rw [h1, Complex.normSq_eq_norm_sq]
  calc ‖star (fun j => star (B i j)) ⬝ᵥ v‖ ^ 2 ≤ (‖(WithLp.toLp 2 (fun j => star (B i j)) : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖) ^ 2 := by gcongr
    _ = normSq2 (fun j => star (B i j)) * normSq2 v := by rw [normSq2_eq_norm, normSq2_eq_norm]; ring
    _ = _ := by simp [normSq2]
end QuantumOnePCA369.PauliPCA.SPECaux
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma vmv_mulVec (a b x : ι → ℂ) : vecMulVec a (star b) *ᵥ x = (star b ⬝ᵥ x) • a := by
  ext i; simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, mul_comm, mul_left_comm]
lemma ip_smul_left (c : ℂ) (a b : ι → ℂ) : star (c • a) ⬝ᵥ b = star c * (star a ⬝ᵥ b) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]
lemma ip_smul_right (c : ℂ) (a b : ι → ℂ) : star a ⬝ᵥ (c • b) = c * (star a ⬝ᵥ b) := by
  rw [dotProduct_smul, smul_eq_mul]
lemma normSq2_smul (c : ℂ) (u : ι → ℂ) : normSq2 (c • u) = Complex.normSq c * normSq2 u := by
  simp [normSq2, Complex.normSq_mul, Finset.mul_sum]
lemma rayleigh_smul (S : Matrix ι ι ℂ) (c : ℂ) (u : ι → ℂ) :
    (star (c • u) ⬝ᵥ (S *ᵥ (c • u))).re = Complex.normSq c * (star u ⬝ᵥ (S *ᵥ u)).re := by
  rw [mulVec_smul, ip_smul_left, ip_smul_right, ← mul_assoc, Complex.star_def,
    mul_comm ((starRingEnd ℂ) c), Complex.mul_conj]
  simp
lemma normSq2_eq_zero {u : ι → ℂ} (h : normSq2 u = 0) : u = 0 := by
  rw [normSq2_eq_norm] at h
  have : (WithLp.toLp 2 u : EuclideanSpace ℂ ι) = 0 := by
    rw [← norm_eq_zero]; nlinarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℂ ι)]
  simpa using congrArg WithLp.ofLp this
lemma exists_unit {u : ι → ℂ} (hu : u ≠ 0) :
    ∃ c : ℂ, normSq2 (c • u) = 1 ∧ Complex.normSq c * normSq2 u = 1 := by
  have hpos : 0 < normSq2 u := by
    rcases (normSq2_nonneg u).lt_or_eq with h | h
    · exact h
    · exact absurd (normSq2_eq_zero h.symm) hu
  have h2 : Complex.normSq (((Real.sqrt (normSq2 u))⁻¹ : ℝ) : ℂ) * normSq2 u = 1 := by
    rw [Complex.normSq_ofReal]
    have hs : Real.sqrt (normSq2 u) ^ 2 = normSq2 u := Real.sq_sqrt hpos.le
    have hs0 : 0 < Real.sqrt (normSq2 u) := Real.sqrt_pos.mpr hpos
    field_simp
    nlinarith
  exact ⟨((Real.sqrt (normSq2 u))⁻¹ : ℝ), by rw [normSq2_smul]; exact h2, h2⟩
lemma mulVec_eq_of_mul_comm {A B : Matrix ι ι ℂ} (h : A * B = B * A) (x : ι → ℂ) :
    A *ᵥ (B *ᵥ x) = B *ᵥ (A *ᵥ x) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
lemma psd_of_re {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (h : ∀ x, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM (fun x => ?_)
  have him := hM.im_star_dotProduct_mulVec_self x
  rw [Complex.nonneg_iff]
  exact ⟨h x, by simpa using him.symm⟩
lemma trace_re_nonneg_of_psd {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  have := hM.trace_nonneg
  exact (Complex.nonneg_iff.mp this).1
lemma proj_quad {R : Matrix ι ι ℂ} (hRH : Rᴴ = R) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((R * A * R) *ᵥ x) = star (R *ᵥ x) ⬝ᵥ (A *ᵥ (R *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ip_herm hRH]
lemma proj_norm {R : Matrix ι ι ℂ} (hRR : R * R = R) (hRH : Rᴴ = R) (x : ι → ℂ) :
    star x ⬝ᵥ (R *ᵥ x) = (normSq2 (R *ᵥ x) : ℂ) := by
  rw [← ip_self]
  have : R *ᵥ x = R *ᵥ (R *ᵥ x) := by rw [mulVec_mulVec, hRR]
  conv_lhs => rw [this]
  rw [ip_herm hRH]
lemma topk_ker_unit {S P ν ξ : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℝ} {k : ℕ}
    (hS : S = (lam : ℂ) • vecMulVec v (star v) + ν + ξ) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hk : 1 ≤ k) (hP : IsTopKProj S P k) (w : ι → ℂ) (hw : P *ᵥ w = 0) (hw1 : normSq2 w = 1) :
    (star w ⬝ᵥ (S *ᵥ w)).re ≤ ν.trace.re / k + ‖ξ‖ := by
  obtain ⟨⟨hPP, hPH⟩, hrank, hcomm, htop⟩ := hP
  simp only [braket_eq] at htop
  have hSH : Sᴴ = S := by
    rw [hS]
    have h1 : (vecMulVec v (star v))ᴴ = vecMulVec v (star v) := by
      ext i j; simp [vecMulVec, mul_comm]
    simp [conjTranspose_add, conjTranspose_smul, h1, hν.isHermitian.eq, hξ.eq]
  set r := (star w ⬝ᵥ (S *ᵥ w)).re with hr
  have hge : ∀ u, P *ᵥ u = u → r * normSq2 u ≤ (star u ⬝ᵥ (S *ᵥ u)).re := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [normSq2]
    obtain ⟨c, hc1, hc2⟩ := exists_unit hu0
    have hPc : P *ᵥ (c • u) = c • u := by rw [mulVec_smul, hu]
    have := htop (c • u) w hPc hw hc1 hw1
    rw [rayleigh_smul] at this
    have hpos : 0 < normSq2 u := by
      rcases (normSq2_nonneg u).lt_or_eq with h | h
      · exact h
      · exact absurd (normSq2_eq_zero h.symm) hu0
    have hcpos : 0 < Complex.normSq c := by
      by_contra hcn; push Not at hcn
      have : Complex.normSq c = 0 := le_antisymm hcn (Complex.normSq_nonneg c)
      rw [this] at hc2; simp at hc2
    calc r * normSq2 u ≤ Complex.normSq c * (star u ⬝ᵥ (S *ᵥ u)).re * normSq2 u :=
          mul_le_mul_of_nonneg_right (hr ▸ this) hpos.le
      _ = (star u ⬝ᵥ (S *ᵥ u)).re * (Complex.normSq c * normSq2 u) := by ring
      _ = _ := by rw [hc2, mul_one]
  set W := vecMulVec w (star w) with hW
  have hWx : ∀ x, W *ᵥ x = (star w ⬝ᵥ x) • w := fun x => vmv_mulVec w w x
  have hww : star w ⬝ᵥ w = 1 := by rw [ip_self, hw1]; simp
  have hPw' : star w ᵥ* P = 0 := by
    have : star (Pᴴ *ᵥ w) = star w ᵥ* P := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [← this, hPH, hw]; simp
  have hPW : P * W = 0 := by rw [hW, mul_vecMulVec, hw]; ext i j; simp [vecMulVec]
  have hWP : W * P = 0 := by rw [hW, vecMulVec_mul, hPw']; ext i j; simp [vecMulVec]
  have hWW : W * W = W := by rw [hW, vecMulVec_mul_vecMulVec, hww, one_smul]
  have hWH : Wᴴ = W := by ext i j; simp [hW, vecMulVec, mul_comm]
  set R1 := P + W with hR1
  have hR1R1 : R1 * R1 = R1 := by
    rw [hR1, add_mul, mul_add, mul_add, hPP, hPW, hWP, hWW]; abel
  have hR1H : R1ᴴ = R1 := by rw [hR1, conjTranspose_add, hPH, hWH]
  have hge1 : ∀ z, R1 *ᵥ z = z → r * normSq2 z ≤ (star z ⬝ᵥ (S *ᵥ z)).re := by
    intro z hz
    set p := P *ᵥ z with hp
    set c := star w ⬝ᵥ z with hc
    have hzdec : z = p + c • w := by
      conv_lhs => rw [← hz]
      rw [hR1, add_mulVec, hWx]
    have hPp : P *ᵥ p = p := by rw [hp, mulVec_mulVec, hPP]
    have hpw : star p ⬝ᵥ w = 0 := by
      rw [hp, ← ip_herm hPH, hw]; simp
    have hwp : star w ⬝ᵥ p = 0 := by rw [← star_ip, hpw]; simp
    have hpSw : star p ⬝ᵥ (S *ᵥ w) = 0 := by
      rw [hp, ← ip_herm hPH, mulVec_eq_of_mul_comm hcomm, hw]; simp
    have hwSp : star w ⬝ᵥ (S *ᵥ p) = 0 := by
      rw [ip_herm hSH, ← star_ip, hpSw]; simp
    have hn : normSq2 z = normSq2 p + Complex.normSq c := by
      have h1 : (normSq2 z : ℂ) = normSq2 p + Complex.normSq c := by
        rw [← ip_self, ← ip_self, hzdec, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
          ip_smul_left, ip_smul_right, ip_smul_right, ip_smul_left, hpw, hwp, hww]
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]; push_cast; ring
      exact_mod_cast h1
    have hR : (star z ⬝ᵥ (S *ᵥ z)).re = (star p ⬝ᵥ (S *ᵥ p)).re + Complex.normSq c * r := by
      have h1 : star z ⬝ᵥ (S *ᵥ z) = star p ⬝ᵥ (S *ᵥ p) + (star c * c) * (star w ⬝ᵥ (S *ᵥ w)) := by
        rw [hzdec, mulVec_add, mulVec_smul, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
          ip_smul_left, ip_smul_right, ip_smul_right, ip_smul_left, hpSw, hwSp]
        ring
      rw [h1, Complex.add_re, Complex.star_def, mul_comm ((starRingEnd ℂ) c), Complex.mul_conj, hr]
      simp
    rw [hR, hn]
    have := hge p hPp
    nlinarith [Complex.normSq_nonneg c]
  set y := R1 *ᵥ v with hy
  have hR1y : R1 *ᵥ y = y := by rw [hy, mulVec_mulVec, hR1R1]
  have hR1w : R1 *ᵥ w = w := by rw [hR1, add_mulVec, hw, hWx, hww]; simp
  obtain ⟨e, he1, hR1e, hev⟩ : ∃ e : ι → ℂ, star e ⬝ᵥ e = 1 ∧ R1 *ᵥ e = e ∧ y = (star e ⬝ᵥ v) • e := by
    by_cases hy0 : y = 0
    · refine ⟨w, hww, hR1w, ?_⟩
      have : star w ⬝ᵥ v = 0 := by
        have h' : star w ⬝ᵥ v = star w ⬝ᵥ y := by rw [hy, ip_herm hR1H, hR1w]
        rw [h', hy0]; simp
      rw [this, hy0, zero_smul]
    · obtain ⟨c, hc1, hc2⟩ := exists_unit hy0
      refine ⟨c • y, by rw [ip_self, hc1]; simp, by rw [mulVec_smul, hR1y], ?_⟩
      have hev : star (c • y) ⬝ᵥ v = star c * (normSq2 y : ℂ) := by
        have h1 : star y ⬝ᵥ (R1 *ᵥ v) = star y ⬝ᵥ v := by rw [ip_herm hR1H, hR1y]
        rw [ip_smul_left, ← h1, ← hy, ip_self]
      rw [hev, smul_smul]
      have : star c * (normSq2 y : ℂ) * c = 1 := by
        rw [mul_comm, ← mul_assoc, Complex.star_def, Complex.mul_conj]
        exact_mod_cast hc2
      rw [this, one_smul]
  set E := vecMulVec e (star e) with hE
  have hEx : ∀ x, E *ᵥ x = (star e ⬝ᵥ x) • e := fun x => vmv_mulVec e e x
  have hee' : star e ᵥ* R1 = star e := by
    have : star (R1ᴴ *ᵥ e) = star e ᵥ* R1 := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [← this, hR1H, hR1e]
  have hR1E : R1 * E = E := by rw [hE, mul_vecMulVec, hR1e]
  have hER1 : E * R1 = E := by rw [hE, vecMulVec_mul, hee']
  have hEE : E * E = E := by rw [hE, vecMulVec_mul_vecMulVec, he1, one_smul]
  have hEH : Eᴴ = E := by ext i j; simp [hE, vecMulVec, mul_comm]
  set R' := R1 - E with hR'
  have hR'R' : R' * R' = R' := by
    rw [hR', sub_mul, mul_sub, mul_sub, hR1R1, hR1E, hER1, hEE]; abel
  have hR'H : R'ᴴ = R' := by rw [hR', conjTranspose_sub, hR1H, hEH]
  have hR1R' : R1 * R' = R' := by rw [hR', mul_sub, hR1R1, hR1E]
  have hR'v : R' *ᵥ v = 0 := by rw [hR', sub_mulVec, ← hy, hEx, ← hev, sub_self]
  have htrP : P.trace = (k : ℂ) := by rw [trace_eq_rank_of_idem P hPP, hrank]
  have htrR' : R'.trace = (k : ℂ) := by
    rw [hR', trace_sub, hR1, trace_add, htrP, hW, hE, trace_vecMulVec, trace_vecMulVec,
      dotProduct_comm, hww, dotProduct_comm, he1]; ring
  have hRSR : ((R' * S * R').trace).re ≥ r * k := by
    set M := R' * S * R' - (r : ℂ) • R' with hM
    have hMH : M.IsHermitian := by
      unfold IsHermitian
      rw [hM, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hR'H, hSH]
      simp [mul_assoc]
    have hMpsd : M.PosSemidef := by
      refine psd_of_re hMH (fun x => ?_)
      have hq : star x ⬝ᵥ (M *ᵥ x) = star (R' *ᵥ x) ⬝ᵥ (S *ᵥ (R' *ᵥ x)) - (r : ℂ) * (normSq2 (R' *ᵥ x) : ℂ) := by
        rw [hM, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
          proj_quad hR'H, proj_norm hR'R' hR'H]
      rw [hq, Complex.sub_re]
      have hz : R1 *ᵥ (R' *ᵥ x) = R' *ᵥ x := by rw [mulVec_mulVec, hR1R']
      have := hge1 _ hz
      have h2 : ((r : ℂ) * (normSq2 (R' *ᵥ x) : ℂ)).re = r * normSq2 (R' *ᵥ x) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h2]; linarith
    have := trace_re_nonneg_of_psd hMpsd
    rw [hM, trace_sub, trace_smul, htrR', Complex.sub_re] at this
    simp at this
    linarith
  have hcyc : (R' * S * R').trace = (R' * S).trace := by
    rw [trace_mul_cycle, hR'R']
  have hRv0 : (R' * vecMulVec v (star v)).trace = 0 := by
    rw [mul_vecMulVec, hR'v, trace_vecMulVec]; simp
  have hνbd : ((R' * ν).trace).re ≤ ν.trace.re := by
    have hpsd := hν.conjTranspose_mul_mul_same (1 - R')
    have h0 := trace_re_nonneg_of_psd hpsd
    have heq : ((1 - R')ᴴ * ν * (1 - R')).trace = ν.trace - (R' * ν).trace := by
      rw [trace_mul_cycle, conjTranspose_sub, conjTranspose_one, hR'H]
      have : (1 - R') * (1 - R') = 1 - R' := IsIdempotentElem.one_sub hR'R'
      rw [this, sub_mul, one_mul, trace_sub]
    rw [heq, Complex.sub_re] at h0
    linarith
  have hξbd : ((R' * ξ).trace).re ≤ ‖ξ‖ * k := by
    set M := (‖ξ‖ : ℂ) • R' - R' * ξ * R' with hM
    have hMH : M.IsHermitian := by
      unfold IsHermitian
      rw [hM, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hR'H, hξ.eq]
      simp [mul_assoc]
    have hMpsd : M.PosSemidef := by
      refine psd_of_re hMH (fun x => ?_)
      have hq : star x ⬝ᵥ (M *ᵥ x) = (‖ξ‖ : ℂ) * (normSq2 (R' *ᵥ x) : ℂ) - star (R' *ᵥ x) ⬝ᵥ (ξ *ᵥ (R' *ᵥ x)) := by
        rw [hM, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
          proj_quad hR'H, proj_norm hR'R' hR'H]
      rw [hq, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      have := re_ip_mulVec_le ξ (R' *ᵥ x)
      have := le_abs_self (star (R' *ᵥ x) ⬝ᵥ (ξ *ᵥ (R' *ᵥ x))).re
      linarith
    have h0 := trace_re_nonneg_of_psd hMpsd
    have hc : (R' * ξ * R').trace = (R' * ξ).trace := by rw [trace_mul_cycle, hR'R']
    rw [hM, trace_sub, trace_smul, htrR', hc, Complex.sub_re] at h0
    simp at h0
    linarith
  have htot : ((R' * S * R').trace).re ≤ ν.trace.re + ‖ξ‖ * k := by
    rw [hcyc, hS, mul_add, mul_add, mul_smul_comm, trace_add, trace_add, trace_smul, hRv0]
    simp only [smul_zero, zero_add, Complex.add_re]
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_add' _ _ _ hkpos.ne', le_div_iff₀ hkpos]
  linarith
lemma normSq2_pos {u : ι → ℂ} (hu : u ≠ 0) : 0 < normSq2 u := by
  rcases (normSq2_nonneg u).lt_or_eq with h | h
  · exact h
  · exact absurd (normSq2_eq_zero h.symm) hu
lemma topk_ker {S P ν ξ : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℝ} {k : ℕ}
    (hS : S = (lam : ℂ) • vecMulVec v (star v) + ν + ξ) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hk : 1 ≤ k) (hP : IsTopKProj S P k) (w : ι → ℂ) (hw : P *ᵥ w = 0) :
    (star w ⬝ᵥ (S *ᵥ w)).re ≤ (ν.trace.re / k + ‖ξ‖) * normSq2 w := by
  by_cases hw0 : w = 0
  · subst hw0; simp [normSq2]
  obtain ⟨c, hc1, hc2⟩ := exists_unit hw0
  have hPc : P *ᵥ (c • w) = 0 := by rw [mulVec_smul, hw, smul_zero]
  have h := topk_ker_unit hS hν hξ hk hP (c • w) hPc hc1
  rw [rayleigh_smul] at h
  have hcpos : 0 < Complex.normSq c := by
    by_contra hcn; push Not at hcn
    have : Complex.normSq c = 0 := le_antisymm hcn (Complex.normSq_nonneg c)
    rw [this] at hc2; simp at hc2
  have hpos := normSq2_pos hw0
  have e : (star w ⬝ᵥ (S *ᵥ w)).re = (Complex.normSq c * (star w ⬝ᵥ (S *ᵥ w)).re) * normSq2 w := by
    have : Complex.normSq c * (star w ⬝ᵥ (S *ᵥ w)).re * normSq2 w
        = (star w ⬝ᵥ (S *ᵥ w)).re * (Complex.normSq c * normSq2 w) := by ring
    rw [this, hc2, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h hpos.le
end QuantumOnePCA369.PauliPCA.SPECaux
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma rayleigh_diag (d : ι → ℝ) (z : ι → ℂ) (m : ℝ) (hm : ∀ i, d i ≤ m) :
    (star z ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ z)).re ≤ m * normSq2 z := by
  simp only [mulVec_diagonal, dotProduct, Complex.re_sum, normSq2, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have : (star z i * ((d i : ℂ) * z i)).re = d i * Complex.normSq (z i) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (hm i) (Complex.normSq_nonneg _)
lemma herm_top [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ (a : ℝ) (φ : ι → ℂ), normSq2 φ = 1 ∧ A *ᵥ φ = (a : ℂ) • φ ∧
      ∀ y, (star y ⬝ᵥ (A *ᵥ y)).re ≤ a * normSq2 y := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  refine ⟨hA.eigenvalues i0, ⇑(hA.eigenvectorBasis i0), ?_, ?_, ?_⟩
  · rw [normSq2_eq_norm]
    simp [(hA.eigenvectorBasis).orthonormal.1 i0]
  · rw [hA.mulVec_eigenvectorBasis i0]
    ext j; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  · intro y
    set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
    have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
      conv_lhs => rw [hA.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]; rfl
    set z := star U *ᵥ y with hz
    have hyz : y = U *ᵥ z := by rw [hz, mulVec_mulVec, hUU', one_mulVec]
    have e1 : star y ⬝ᵥ (A *ᵥ y) = star z ⬝ᵥ (diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ z) := by
      conv_lhs => rw [hspec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hz, dotProduct_mulVec, star_mulVec,
        star_eq_conjTranspose, conjTranspose_conjTranspose]
    have e2 : normSq2 z = normSq2 y := by
      have h : (normSq2 z : ℂ) = normSq2 y := by
        rw [← ip_self, ← ip_self, hz, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose,
          conjTranspose_conjTranspose, vecMul_vecMul, ← star_eq_conjTranspose, hUU', vecMul_one]
      exact_mod_cast h
    rw [e1, ← e2]
    exact rayleigh_diag _ z _ (fun i => hi0 i (Finset.mem_univ i))
end QuantumOnePCA369.PauliPCA.SPECaux
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma conj_mul_eq (c : ℂ) : star c * c = (Complex.normSq c : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
lemma pyth (a b : ι → ℂ) (h : star a ⬝ᵥ b = 0) : normSq2 (a + b) = normSq2 a + normSq2 b := by
  have h' : star b ⬝ᵥ a = 0 := by rw [← star_ip, h, star_zero]
  have : (normSq2 (a + b) : ℂ) = normSq2 a + normSq2 b := by
    rw [← ip_self, ← ip_self, ← ip_self, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      h, h']; ring
  exact_mod_cast this
lemma off_norm (e y : ι → ℂ) (he : star e ⬝ᵥ e = 1) :
    normSq2 (y - (star e ⬝ᵥ y) • e) = normSq2 y - Complex.normSq (star e ⬝ᵥ y) := by
  set c := star e ⬝ᵥ y with hc
  have hye : star y ⬝ᵥ e = star c := by rw [hc, star_ip]
  have : (normSq2 (y - c • e) : ℂ) = normSq2 y - Complex.normSq c := by
    rw [← ip_self, ← ip_self, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      ip_smul_left, ip_smul_right, ip_smul_right, ip_smul_left, he, hye, ← hc,
      Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    ring
  exact_mod_cast this
lemma off_orth (e y : ι → ℂ) (he : star e ⬝ᵥ e = 1) :
    star e ⬝ᵥ (y - (star e ⬝ᵥ y) • e) = 0 := by
  rw [dotProduct_sub, ip_smul_right, he, mul_one, sub_self]
lemma normSq_ip_comm (a b : ι → ℂ) : Complex.normSq (star a ⬝ᵥ b) = Complex.normSq (star b ⬝ᵥ a) := by
  rw [← star_ip, Complex.star_def, Complex.normSq_conj]
lemma par_le (p q : ι → ℂ) : normSq2 (p + q) ≤ 2 * normSq2 p + 2 * normSq2 q := by
  rw [normSq2_eq_norm, normSq2_eq_norm, normSq2_eq_norm]
  have h := norm_add_le (WithLp.toLp 2 p : EuclideanSpace ℂ ι) (WithLp.toLp 2 q)
  have e : (WithLp.toLp 2 (p + q) : EuclideanSpace ℂ ι) = WithLp.toLp 2 p + WithLp.toLp 2 q := rfl
  rw [e]
  have h0 := norm_nonneg (WithLp.toLp 2 p + WithLp.toLp 2 q : EuclideanSpace ℂ ι)
  nlinarith [sq_nonneg (‖(WithLp.toLp 2 p : EuclideanSpace ℂ ι)‖ - ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖)]
lemma angle_le (ψ φ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : normSq2 φ = 1) (γ : ℂ) :
    1 - Complex.normSq (star φ ⬝ᵥ ψ) ≤ normSq2 (φ - γ • ψ) := by
  set X := star ψ ⬝ᵥ φ with hX
  have e : φ - γ • ψ = (φ - X • ψ) + (X - γ) • ψ := by
    rw [sub_smul]; abel
  have hor : star (φ - X • ψ) ⬝ᵥ ((X - γ) • ψ) = 0 := by
    rw [ip_smul_right, ← star_ip, off_orth ψ φ hψ, star_zero, mul_zero]
  rw [e, pyth _ _ hor, off_norm ψ φ hψ, hφ, normSq2_smul, ← hX, normSq_ip_comm φ ψ, ← hX]
  have h1 : normSq2 ψ = 1 := by
    have : (normSq2 ψ : ℂ) = 1 := by rw [← ip_self, hψ]
    exact_mod_cast this
  rw [h1]
  nlinarith [Complex.normSq_nonneg (X - γ)]
lemma nu_bound {ν : Matrix ι ι ℂ} (hν : ν.PosSemidef) (ψ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hνψ : ν *ᵥ ψ = 0) (y : ι → ℂ) :
    (star y ⬝ᵥ (ν *ᵥ y)).re ≤ ‖ν‖ * (normSq2 y - Complex.normSq (star ψ ⬝ᵥ y)) := by
  set c := star ψ ⬝ᵥ y with hc
  set y' := y - c • ψ with hy'
  have h1 : ν *ᵥ y' = ν *ᵥ y := by rw [hy', mulVec_sub, mulVec_smul, hνψ, smul_zero, sub_zero]
  have h2 : star ψ ⬝ᵥ (ν *ᵥ y) = 0 := by
    rw [ip_herm hν.isHermitian.eq, hνψ]; simp
  have h3 : star y' ⬝ᵥ (ν *ᵥ y') = star y ⬝ᵥ (ν *ᵥ y) := by
    rw [h1, hy', star_sub, sub_dotProduct, ip_smul_left, h2, mul_zero, sub_zero]
  have := re_ip_mulVec_le ν y'
  rw [h3, hy', off_norm ψ y hψ] at this
  exact le_trans (le_abs_self _) this
end QuantumOnePCA369.PauliPCA.SPECaux
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1000000 in
lemma dk_core (ψ φ : ι → ℂ) (lam Δ : ℝ) (ν ξ P : Matrix ι ι ℂ)
    (hψ : normSq2 ψ = 1) (hlam : 0 < lam) (hν : ν.PosSemidef) (hνψ : star ψ ⬝ᵥ (ν *ᵥ ψ) = 0)
    (hΔ : 0 < Δ) (hΔν : Δ ≤ lam - ‖ν‖) (hξ : ξ.IsHermitian) (hPP : P * P = P) (hPH : Pᴴ = P)
    (hT : IsTopEigvec (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P + ξ) φ)
    (hr : lam * normSq2 ((1 - P) *ᵥ ψ) < Δ / 16) (hg : 4 * ‖ξ‖ < Δ) :
    1 - Complex.normSq (star φ ⬝ᵥ ψ) ≤
      2 * (lam * normSq2 ((1 - P) *ᵥ ψ) / Δ) + 2 * (4 * ‖ξ‖ ^ 2 / Δ ^ 2) := by
  obtain ⟨hφ1, μ, hφeig, hμtop⟩ := hT
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by rw [ip_self, hψ]; simp
  have hνψ0 : ν *ᵥ ψ = 0 := (hν.dotProduct_mulVec_zero_iff ψ).mp hνψ
  have hν0 : 0 ≤ ‖ν‖ := norm_nonneg _
  have hg0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  set g := ‖ξ‖ with hgdef
  set σ := (lam : ℂ) • vecMulVec ψ (star ψ) + ν with hσ
  have hvvH : (vecMulVec ψ (star ψ))ᴴ = vecMulVec ψ (star ψ) := by
    ext i j; simp [vecMulVec, mul_comm]
  have hσH : σᴴ = σ := by
    rw [hσ, conjTranspose_add, conjTranspose_smul, hvvH, hν.isHermitian.eq]; simp
  have hσq : ∀ z, (star z ⬝ᵥ (σ *ᵥ z)).re
      = lam * Complex.normSq (star ψ ⬝ᵥ z) + (star z ⬝ᵥ (ν *ᵥ z)).re := by
    intro z
    have e : star z ⬝ᵥ (σ *ᵥ z) = (lam : ℂ) * (Complex.normSq (star ψ ⬝ᵥ z) : ℂ)
        + star z ⬝ᵥ (ν *ᵥ z) := by
      rw [hσ, add_mulVec, smul_mulVec, vmv_mulVec, dotProduct_add, dotProduct_smul,
        ip_smul_right, smul_eq_mul, ← conj_mul_eq, ← star_ip ψ z]
      ring
    rw [e, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  set A := P * σ * P with hA
  have hAH : Aᴴ = A := by
    rw [hA, conjTranspose_mul, conjTranspose_mul, hPH, hσH, mul_assoc]
  have hPA : P * A = A := by rw [hA, ← mul_assoc, ← mul_assoc, hPP]
  have hAq : ∀ y, star y ⬝ᵥ (A *ᵥ y) = star (P *ᵥ y) ⬝ᵥ (σ *ᵥ (P *ᵥ y)) :=
    fun y => proj_quad hPH σ y
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [normSq2] at hφ1
  obtain ⟨a1, φ0, hφ01, hAφ0, hA1⟩ := herm_top (A := A) hAH
  have hφ0φ0 : star φ0 ⬝ᵥ φ0 = 1 := by rw [ip_self, hφ01]; simp
  set Q := 1 - P with hQ
  have hQQ : Q * Q = Q := IsIdempotentElem.one_sub hPP
  have hQH : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPH]
  have hPQ : P * Q = 0 := by rw [hQ, mul_sub, mul_one, hPP, sub_self]
  set u := P *ᵥ ψ with hu
  set r := normSq2 (Q *ᵥ ψ) with hrdef
  set x0 := normSq2 u with hx0
  have hr0 : 0 ≤ r := normSq2_nonneg _
  have hpythP : ∀ z : ι → ℂ, normSq2 z = normSq2 (P *ᵥ z) + normSq2 (Q *ᵥ z) := by
    intro z
    have hz : z = P *ᵥ z + Q *ᵥ z := by rw [hQ, sub_mulVec, one_mulVec]; abel
    have hor : star (P *ᵥ z) ⬝ᵥ (Q *ᵥ z) = 0 := by
      rw [← ip_herm hPH, mulVec_mulVec, hPQ, zero_mulVec, dotProduct_zero]
    conv_lhs => rw [hz]
    exact pyth _ _ hor
  have hx0r : x0 + r = 1 := by rw [hx0, hrdef, ← hpythP ψ, hψ]
  have hΔlam : Δ ≤ lam := by linarith
  have hr1 : r < 1 / 16 := by
    by_contra h; push Not at h
    have : lam / 16 ≤ lam * r := by nlinarith
    linarith
  have hψu : star ψ ⬝ᵥ u = (x0 : ℂ) := by rw [hu, proj_norm hPP hPH ψ]
  have hPu : P *ᵥ u = u := by rw [hu, mulVec_mulVec, hPP]
  have ha1 : lam * x0 ≤ a1 := by
    have h1 := hA1 u
    rw [hAq, hPu, hσq, hψu, Complex.normSq_ofReal] at h1
    have h2 : 0 ≤ (star u ⬝ᵥ (ν *ᵥ u)).re :=
      (Complex.nonneg_iff.mp (hν.dotProduct_mulVec_nonneg u)).1
    have hx0p : 0 < x0 := by linarith
    have : lam * x0 * x0 ≤ a1 * x0 := by nlinarith
    exact le_of_mul_le_mul_right this hx0p
  have ha1pos : 0 < a1 := by
    have : 0 < x0 := by linarith
    have := mul_pos hlam this
    linarith
  have hPφ0 : P *ᵥ φ0 = φ0 := by
    have h : (a1 : ℂ) • (P *ᵥ φ0) = (a1 : ℂ) • φ0 := by
      rw [← mulVec_smul, ← hAφ0, mulVec_mulVec, hPA]
    exact smul_right_injective _ (by exact_mod_cast ha1pos.ne') h
  have hRa1 : (star φ0 ⬝ᵥ (A *ᵥ φ0)).re = a1 := by
    rw [hAφ0, ip_smul_right, hφ0φ0, mul_one, Complex.ofReal_re]
  set f0 := Complex.normSq (star ψ ⬝ᵥ φ0) with hf0
  have hf01 : 0 ≤ 1 - f0 := by
    have := off_norm ψ φ0 hψψ
    rw [hφ01] at this
    rw [← this]; exact normSq2_nonneg _
  have hb : Δ * (1 - f0) ≤ lam * r := by
    have h1 := hRa1
    rw [hAq, hPφ0, hσq] at h1
    have h2 := nu_bound hν ψ hψψ hνψ0 φ0
    rw [hφ01] at h2
    have h3 : ‖ν‖ * (1 - f0) ≤ (lam - Δ) * (1 - f0) := mul_le_mul_of_nonneg_right (by linarith) hf01
    nlinarith
  have hf0pos : 0 < f0 := by nlinarith
  have hgapu : ∀ z, star u ⬝ᵥ z = 0 → (star z ⬝ᵥ (A *ᵥ z)).re ≤ (lam - Δ) * normSq2 z := by
    intro z hz
    rw [hAq, hσq]
    have h1 : star ψ ⬝ᵥ (P *ᵥ z) = 0 := by rw [ip_herm hPH, ← hu, hz]
    rw [h1, Complex.normSq_zero, mul_zero, zero_add]
    have h2 := le_trans (le_abs_self _) (re_ip_mulVec_le ν (P *ᵥ z))
    have h3 : normSq2 (P *ᵥ z) ≤ normSq2 z := by
      rw [hpythP z]; linarith [normSq2_nonneg (Q *ᵥ z)]
    have h4 : ‖ν‖ * normSq2 (P *ᵥ z) ≤ (lam - Δ) * normSq2 z :=
      mul_le_mul (by linarith) h3 (normSq2_nonneg _) (by linarith)
    linarith
  have hgap : ∀ y, star φ0 ⬝ᵥ y = 0 → (star y ⬝ᵥ (A *ᵥ y)).re ≤ (lam - Δ) * normSq2 y := by
    intro y hy
    set cy := star u ⬝ᵥ y with hcy
    set c0 := star u ⬝ᵥ φ0 with hc0
    set z := cy • φ0 - c0 • y with hz
    have hyφ0 : star y ⬝ᵥ φ0 = 0 := by rw [← star_ip, hy, star_zero]
    have huz : star u ⬝ᵥ z = 0 := by
      rw [hz, dotProduct_sub, ip_smul_right, ip_smul_right, ← hcy, ← hc0]; ring
    have hφ0Ay : star φ0 ⬝ᵥ (A *ᵥ y) = 0 := by
      rw [ip_herm hAH, hAφ0, ip_smul_left, hy, mul_zero]
    have hyAφ0 : star y ⬝ᵥ (A *ᵥ φ0) = 0 := by
      rw [hAφ0, ip_smul_right, hyφ0, mul_zero]
    have hzA : star z ⬝ᵥ (A *ᵥ z) = (Complex.normSq cy : ℂ) * a1
        + (Complex.normSq c0 : ℂ) * (star y ⬝ᵥ (A *ᵥ y)) := by
      rw [hz, mulVec_sub, mulVec_smul, mulVec_smul, star_sub, sub_dotProduct, dotProduct_sub,
        dotProduct_sub]
      simp only [ip_smul_left, ip_smul_right]
      have hφ0Aφ0c : star φ0 ⬝ᵥ (A *ᵥ φ0) = (a1 : ℂ) := by
        rw [hAφ0, ip_smul_right, hφ0φ0, mul_one]
      simp only [hφ0Ay, hyAφ0, hφ0Aφ0c]
      rw [← conj_mul_eq, ← conj_mul_eq]
      ring
    have hzn : normSq2 z = Complex.normSq cy + Complex.normSq c0 * normSq2 y := by
      have e : z = cy • φ0 + (-c0) • y := by rw [hz, neg_smul, sub_eq_add_neg]
      have hor : star (cy • φ0) ⬝ᵥ ((-c0) • y) = 0 := by
        rw [ip_smul_left, ip_smul_right, hy]; ring
      rw [e, pyth _ _ hor, normSq2_smul, normSq2_smul, hφ01, Complex.normSq_neg, mul_one]
    have h1 := hgapu z huz
    have hzre : (star z ⬝ᵥ (A *ᵥ z)).re = Complex.normSq cy * a1
        + Complex.normSq c0 * (star y ⬝ᵥ (A *ᵥ y)).re := by
      rw [hzA, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_ofReal_mul]
    rw [hzre, hzn] at h1
    have hc0f : Complex.normSq c0 = f0 := by
      rw [hc0, hu, ← ip_herm hPH, hPφ0]
    rw [hc0f] at h1
    have ha1' : lam - Δ ≤ a1 := by nlinarith
    have h2 : Complex.normSq cy * (lam - Δ) ≤ Complex.normSq cy * a1 :=
      mul_le_mul_of_nonneg_left ha1' (Complex.normSq_nonneg _)
    have h3 : f0 * (star y ⬝ᵥ (A *ᵥ y)).re ≤ f0 * ((lam - Δ) * normSq2 y) := by nlinarith
    exact le_of_mul_le_mul_left h3 hf0pos
  set M := A + ξ with hM
  have hMH : Mᴴ = M := by rw [hM, conjTranspose_add, hAH, hξ.eq]
  obtain ⟨aM, φM, hφM1, hMφM, hM1⟩ := herm_top (A := M) hMH
  have haMμ : aM ≤ μ := by
    have hne : φM ≠ 0 := by
      intro h; rw [h] at hφM1; simp [normSq2] at hφM1
    have := hμtop φM aM hne hMφM
    simpa using this
  have hRM : ∀ y, (star y ⬝ᵥ (M *ᵥ y)).re ≤ μ * normSq2 y := fun y =>
    le_trans (hM1 y) (mul_le_mul_of_nonneg_right haMμ (normSq2_nonneg y))
  have hμ1 : a1 - g ≤ μ := by
    have h1 := hRM φ0
    rw [hM, add_mulVec, dotProduct_add, Complex.add_re, hRa1, hφ01, mul_one] at h1
    have h2 := neg_le_of_abs_le (re_ip_mulVec_le ξ φ0)
    rw [hφ01, mul_one] at h2
    linarith
  set c := star φ0 ⬝ᵥ φ with hc
  set w := φ - c • φ0 with hw
  have hw0 : star φ0 ⬝ᵥ w = 0 := off_orth φ0 φ hφ0φ0
  have hwn : normSq2 w = 1 - Complex.normSq c := by rw [hw, off_norm φ0 φ hφ0φ0, hφ1]
  have hwφ0 : star w ⬝ᵥ φ0 = 0 := by rw [← star_ip, hw0, star_zero]
  have hφdec : φ = w + c • φ0 := by rw [hw]; abel
  have hwφ : star w ⬝ᵥ φ = (normSq2 w : ℂ) := by
    conv_lhs => rw [hφdec]
    rw [dotProduct_add, ip_smul_right, hwφ0, mul_zero, add_zero, ip_self]
  have hwAφ : star w ⬝ᵥ (A *ᵥ φ) = star w ⬝ᵥ (A *ᵥ w) := by
    conv_lhs => rw [hφdec]
    rw [mulVec_add, mulVec_smul, hAφ0, dotProduct_add, ip_smul_right, ip_smul_right, hwφ0]
    ring
  have hkey : (star w ⬝ᵥ (A *ᵥ w)).re + (star w ⬝ᵥ (ξ *ᵥ φ)).re = μ * normSq2 w := by
    have e : star w ⬝ᵥ (M *ᵥ φ) = (μ : ℂ) * (normSq2 w : ℂ) := by
      rw [hφeig, ip_smul_right, hwφ]
    rw [hM, add_mulVec, dotProduct_add, hwAφ] at e
    have := congrArg Complex.re e
    rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re] at this
    exact this
  have hgw := hgap w hw0
  set nw := ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ with hnw
  have hnw0 : 0 ≤ nw := norm_nonneg _
  have hwnw : normSq2 w = nw ^ 2 := normSq2_eq_norm w
  have hφn : ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ ι)‖ = 1 := by
    have := normSq2_eq_norm φ
    rw [hφ1] at this
    have h0 := norm_nonneg (WithLp.toLp 2 φ : EuclideanSpace ℂ ι)
    nlinarith
  have hξw : (star w ⬝ᵥ (ξ *ᵥ φ)).re ≤ g * nw := by
    have h1 := norm_ip_mulVec_le ξ w φ
    rw [hφn, mul_one] at h1
    exact le_trans (Complex.re_le_norm _) h1
  have hgapμ : Δ / 2 < μ - (lam - Δ) := by nlinarith
  have hnwb : nw ^ 2 ≤ 4 * g ^ 2 / Δ ^ 2 := by
    have h1 : (μ - (lam - Δ)) * nw ^ 2 ≤ g * nw := by rw [← hwnw]; nlinarith
    have h2 : Δ / 2 * nw ^ 2 ≤ g * nw := le_trans (mul_le_mul_of_nonneg_right hgapμ.le (sq_nonneg _)) h1
    have h3 : Δ * nw ≤ 2 * g := by
      rcases hnw0.lt_or_eq with hp | he
      · have : Δ / 2 * nw * nw ≤ g * nw := by nlinarith
        have := le_of_mul_le_mul_right this hp
        linarith
      · rw [← he]; linarith
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul h3 h3 (by positivity) (by linarith)
    nlinarith
  set δ := star ψ ⬝ᵥ φ0 with hδ
  set y0 := φ0 - δ • ψ with hy0
  have hy0n : normSq2 y0 = 1 - f0 := by rw [hy0, off_norm ψ φ0 hψψ, hφ01]
  have hdec : φ - (c * δ) • ψ = w + c • y0 := by
    rw [hw, hy0, smul_sub, smul_smul]; abel
  have hcn : Complex.normSq c ≤ 1 := by
    have := normSq2_nonneg w; rw [hwn] at this; linarith
  have h1 := angle_le ψ φ hψψ hφ1 (c * δ)
  rw [hdec] at h1
  have h2 := par_le w (c • y0)
  rw [normSq2_smul, hy0n] at h2
  have h3 : Complex.normSq c * (1 - f0) ≤ 1 - f0 := by nlinarith
  have h4 : 1 - f0 ≤ lam * r / Δ := by rw [le_div_iff₀ hΔ]; linarith
  rw [hwnw] at h2
  have : 1 - Complex.normSq (star φ ⬝ᵥ ψ) ≤ 2 * nw ^ 2 + 2 * (1 - f0) := by linarith
  linarith
end QuantumOnePCA369.PauliPCA.SPECaux
namespace QuantumOnePCA369.PauliPCA.SPECaux
lemma dk_final {ι : Type} [Fintype ι] [DecidableEq ι] (ψ φ : ι → ℂ) (lam Δ : ℝ) (ν ξ P : Matrix ι ι ℂ)
    (hψ : normSq2 ψ = 1) (hlam : 0 < lam) (hν : ν.PosSemidef) (hνψ : star ψ ⬝ᵥ (ν *ᵥ ψ) = 0)
    (hΔ : 0 < Δ) (hΔν : Δ ≤ lam - ‖ν‖) (hξ : ξ.IsHermitian) (hPP : P * P = P) (hPH : Pᴴ = P)
    (hT : IsTopEigvec (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P + ξ) φ) :
    1 - Complex.normSq (star φ ⬝ᵥ ψ) ≤
      16 * (lam / Δ * normSq2 ((1 - P) *ᵥ ψ) + ‖ξ‖ ^ 2 / Δ ^ 2) := by
  have hr0 := normSq2_nonneg ((1 - P) *ᵥ ψ)
  have hA : 0 ≤ lam / Δ * normSq2 ((1 - P) *ᵥ ψ) := by positivity
  have hB : 0 ≤ ‖ξ‖ ^ 2 / Δ ^ 2 := by positivity
  have hX := Complex.normSq_nonneg (star φ ⬝ᵥ ψ)
  by_cases h1 : lam * normSq2 ((1 - P) *ᵥ ψ) < Δ / 16
  · by_cases h2 : 4 * ‖ξ‖ < Δ
    · have := dk_core ψ φ lam Δ ν ξ P hψ hlam hν hνψ hΔ hΔν hξ hPP hPH hT h1 h2
      have e1 : lam * normSq2 ((1 - P) *ᵥ ψ) / Δ = lam / Δ * normSq2 ((1 - P) *ᵥ ψ) := by ring
      have e2 : 4 * ‖ξ‖ ^ 2 / Δ ^ 2 = 4 * (‖ξ‖ ^ 2 / Δ ^ 2) := by ring
      rw [e1, e2] at this
      linarith
    · push Not at h2
      have : 1 / 16 ≤ ‖ξ‖ ^ 2 / Δ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
  · push Not at h1
    have : 1 / 16 ≤ lam / Δ * normSq2 ((1 - P) *ᵥ ψ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hΔ]; linarith
    linarith
end QuantumOnePCA369.PauliPCA.SPECaux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∃ C : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ψhat : ι → ℂ) (lam Δ : ℝ)
      (ν ξ Pj : Matrix ι ι ℂ),
      normSq2 ψ = 1 → 0 < lam → ν.PosSemidef → braket ψ (ν.mulVec ψ) = 0 →
      0 < Δ → Δ ≤ lam - opNorm ν → ξ.IsHermitian → IsOrthProj Pj →
      IsTopEigvec (Pj * ((lam : ℂ) • Matrix.vecMulVec ψ (star ψ) + ν) * Pj + ξ) ψhat →
      1 - Complex.normSq (braket ψhat ψ) ≤
        C * (lam / Δ * normSq2 ((1 - Pj).mulVec ψ) + opNorm ξ ^ 2 / Δ ^ 2) := by
  refine ⟨16, ?_⟩
  intro ι _ _ ψ ψhat lam Δ ν ξ Pj hψ hlam hν hνψ hΔ hΔν hξ hP hT
  exact SPECaux.dk_final ψ ψhat lam Δ ν ξ Pj hψ hlam hν hνψ hΔ hΔν hξ hP.1 hP.2 hT
