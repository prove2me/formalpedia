-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pruning_energy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:56:48.889263+00:00
-- url     : https://prove2.me/submissions/cfbd4b3b-6224-479d-a816-643b4ecb8b25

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
lemma real_case1 (x lam u g s G A t k : ℝ) (hk0 : 0 < k) (hAt : 0 < A + t) (hx : 0 ≤ x)
    (hu0 : 0 ≤ u) (hg : 0 ≤ g) (hus : u ≤ s) (hG0 : 0 ≤ G)
    (H1 : lam * x ^ 2 ≤ (u + 2 * g) * x) (hks : k * s = t) (hGe : (A + t) * G = k * g ^ 2)
    (h1 : A ≤ 2 * t) : x * lam ≤ 96 * (s + G) := by
  have hlx : lam * x ≤ u + 2 * g := by
    rcases hx.lt_or_eq with hxp | hxe
    · have : lam * x * x ≤ (u + 2 * g) * x := by
        have e : lam * x ^ 2 = lam * x * x := by ring
        linarith
      exact le_of_mul_le_mul_right this hxp
    · rw [← hxe]; simp; positivity
  have e : (3 * s + G) * (k * (A + t)) = 3 * t * (A + t) + k * (k * g ^ 2) := by
    linear_combination (3 * (A + t)) * hks + k * hGe
  have hkAt : 0 < k * (A + t) := by positivity
  have h2g : 2 * g * (k * (A + t)) ≤ (3 * s + G) * (k * (A + t)) := by
    rw [e]
    have i1 := sq_nonneg (A + t - k * g)
    have i2 := mul_nonneg hAt.le (sub_nonneg.mpr h1)
    nlinarith
  have h2g' : 2 * g ≤ 3 * s + G := le_of_mul_le_mul_right h2g hkAt
  rw [mul_comm]
  linarith
lemma real_case2 (x lam V g G A t k : ℝ) (hk : 1 ≤ k) (hA : A = lam * V) (hA0 : 0 < A)
    (hAt : 0 < A + t) (hlam : 0 < lam) (hg : 0 ≤ g) (hGe : (A + t) * G = k * g ^ 2)
    (H3 : x ≤ V) (h1 : 2 * t < A) (h2 : A ≤ 4 * g) (s : ℝ) (hs0 : 0 ≤ s) : x * lam ≤ 96 * (s + G) := by
  have hxA : x * lam ≤ A := by
    rw [hA, mul_comm]; exact mul_le_mul_of_nonneg_left H3 hlam.le
  have e1 : A * (A + t) ≤ 96 * ((A + t) * G) := by
    rw [hGe]
    have i1 : A * (A + t) ≤ A * (3 / 2 * A) := mul_le_mul_of_nonneg_left (by linarith) hA0.le
    have i2 : A * A ≤ (4 * g) * (4 * g) := mul_le_mul h2 h2 hA0.le (by linarith)
    have i3 : g ^ 2 ≤ k * g ^ 2 := by
      have := sq_nonneg g
      nlinarith
    nlinarith
  have hc : A ≤ 96 * G := by
    have : A * (A + t) ≤ (96 * G) * (A + t) := by linarith
    exact le_of_mul_le_mul_right this hAt
  linarith
set_option maxHeartbeats 2000000 in
lemma real_case3 (x lam V T0 g a p q u s G A t k : ℝ) (hk : 1 ≤ k) (hk0 : 0 < k) (hx : 0 ≤ x)
    (hV : 0 < V) (hA : A = lam * V) (hA0 : 0 < A) (hAt : 0 < A + t) (hT0 : 0 ≤ T0) (hg : 0 ≤ g)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hu0 : 0 ≤ u) (hG0 : 0 ≤ G) (hus : u ≤ s) (huT : u ≤ T0)
    (hku : k * u = T0) (hks : k * s = t) (hGe : (A + t) * G = k * g ^ 2) (hT0t : T0 ≤ t)
    (H1 : lam * x ^ 2 + a ≤ (u + 2 * g) * x) (H2 : A * x ≤ (u + g) * x + p + q)
    (hp2 : p ^ 2 ≤ a * T0 * V) (hq2 : q ^ 2 ≤ g ^ 2 * x * V)
    (h1 : 2 * t < A) (h2 : 4 * g < A) (hlam : 0 < lam) : x * lam ≤ 96 * (s + G) := by
  rcases hx.lt_or_eq with hxp | hxe
  · have hTA : T0 < A / 2 := by linarith
    have hq1 : A / 4 * x ≤ p + q := by
      have : A / 4 * x ≤ (A - u - g) * x := mul_le_mul_of_nonneg_right (by linarith) hx
      linarith
    have hsq : (A / 4 * x) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
      have i1 : (A / 4 * x) ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ (by positivity) hq1 2
      have i2 := sq_nonneg (p - q)
      nlinarith
    have hax : a ≤ (u + 2 * g) * x := by
      have := mul_nonneg hlam.le (sq_nonneg x)
      linarith
    have haux : a * (T0 * V) ≤ (u + 2 * g) * x * (T0 * V) :=
      mul_le_mul_of_nonneg_right hax (by positivity)
    have h3 : A ^ 2 * x ^ 2 ≤ 32 * x * V * ((u + 2 * g) * T0 + g ^ 2) := by
      have e1 : (A / 4 * x) ^ 2 = A ^ 2 * x ^ 2 / 16 := by ring
      have e2 : a * T0 * V = a * (T0 * V) := by ring
      nlinarith
    have h4 : A ^ 2 * x ≤ 32 * V * ((u + 2 * g) * T0 + g ^ 2) := by
      have : A ^ 2 * x * x ≤ 32 * V * ((u + 2 * g) * T0 + g ^ 2) * x := by
        have e1 : A ^ 2 * x * x = A ^ 2 * x ^ 2 := by ring
        have e2 : 32 * V * ((u + 2 * g) * T0 + g ^ 2) * x = 32 * x * V * ((u + 2 * g) * T0 + g ^ 2) := by ring
        linarith
      exact le_of_mul_le_mul_right this hxp
    have h5 : A * (x * lam) ≤ 32 * ((u + 2 * g) * T0 + g ^ 2) := by
      have : A * (x * lam) * V ≤ 32 * ((u + 2 * g) * T0 + g ^ 2) * V := by
        have e1 : A * (x * lam) * V = A ^ 2 * x := by rw [hA]; ring
        linarith
      exact le_of_mul_le_mul_right this hV
    have hb1 : u * T0 ≤ s * (A / 2) := mul_le_mul hus hTA.le hT0 (by linarith)
    have hb2 : 2 * g * T0 ≤ u * T0 + k * g ^ 2 := by
      rw [← hku]
      have := mul_nonneg hk0.le (sq_nonneg (u - g))
      nlinarith
    have hb3 : g ^ 2 ≤ k * g ^ 2 := by
      have := mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg g)
      nlinarith
    have hb4 : 64 * (k * g ^ 2) ≤ 96 * A * G := by
      rw [← hGe]
      have := mul_nonneg (by linarith : (0:ℝ) ≤ 32 * A - 64 * t) hG0
      nlinarith
    have hsA : 0 ≤ s * A := mul_nonneg (le_trans hu0 hus) hA0.le
    have h6 : 32 * ((u + 2 * g) * T0 + g ^ 2) ≤ A * (96 * (s + G)) := by
      linarith only [hb1, hb2, hb3, hb4, hsA]
    have : A * (x * lam) ≤ A * (96 * (s + G)) := le_trans h5 h6
    exact le_of_mul_le_mul_left this hA0
  · rw [← hxe]; simp; linarith [le_trans hu0 hus]
lemma real_final (x V lam T0 t g a p q k : ℝ) (hk : 1 ≤ k) (hx : 0 ≤ x) (hV : 0 < V)
    (hlam : 0 < lam) (hT0 : 0 ≤ T0) (hT0t : T0 ≤ t) (hg : 0 ≤ g) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hq : 0 ≤ q)
    (H1 : lam * x ^ 2 + a ≤ (T0 / k + 2 * g) * x) (H2 : lam * V * x ≤ (T0 / k + g) * x + p + q)
    (hp2 : p ^ 2 ≤ a * T0 * V) (hq2 : q ^ 2 ≤ g ^ 2 * x * V) (H3 : x ≤ V) :
    x ≤ 96 * (t / (lam * k) + k * g ^ 2 / (lam * (lam * V + t))) := by
  have hk0 : 0 < k := by linarith
  have hA0 : 0 < lam * V := by positivity
  have ht : 0 ≤ t := le_trans hT0 hT0t
  have hAt : 0 < lam * V + t := by linarith
  have hku : k * (T0 / k) = T0 := by field_simp
  have hks : k * (t / k) = t := by field_simp
  have hGe : (lam * V + t) * (k * g ^ 2 / (lam * V + t)) = k * g ^ 2 := by field_simp
  have hu0 : 0 ≤ T0 / k := by positivity
  have hs0 : 0 ≤ t / k := by positivity
  have hG0 : 0 ≤ k * g ^ 2 / (lam * V + t) := by positivity
  have hus : T0 / k ≤ t / k := by gcongr
  have huT : T0 / k ≤ T0 := by
    rw [div_le_iff₀ hk0]; nlinarith
  have hR : 96 * (t / (lam * k) + k * g ^ 2 / (lam * (lam * V + t)))
      = 96 * (t / k + k * g ^ 2 / (lam * V + t)) / lam := by
    field_simp
  rw [hR, le_div_iff₀ hlam]
  generalize T0 / k = u at *
  generalize t / k = s at *
  generalize k * g ^ 2 / (lam * V + t) = G at *
  rcases le_or_gt (lam * V) (2 * t) with h1 | h1
  · exact real_case1 x lam u g s G (lam * V) t k hk0 hAt hx hu0 hg hus hG0 (by linarith) hks hGe h1
  · rcases le_or_gt (lam * V) (4 * g) with h2 | h2
    · exact real_case2 x lam V g G (lam * V) t k hk rfl hA0 hAt hlam hg hGe H3 h1 h2 s hs0
    · exact real_case3 x lam V T0 g a p q u s G (lam * V) t k hk hk0 hx hV rfl hA0 hAt hT0 hg hp hq
        ha hu0 hG0 hus huT hku hks hGe hT0t H1 H2 hp2 hq2 h1 h2 hlam
end QuantumOnePCA369.PauliPCA.SPECaux
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma pruning_core (v : ι → ℂ) (lam t : ℝ) (ν ξ P : Matrix ι ι ℂ) (k : ℕ)
    (hv : v ≠ 0) (hlam : 0 < lam) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian) (hk : 1 ≤ k)
    (hP : IsTopKProj ((lam : ℂ) • vecMulVec v (star v) + ν + ξ) P k) (ht : ν.trace.re ≤ t) :
    normSq2 ((1 - P) *ᵥ v) ≤ 96 * (t / (lam * k) + k * ‖ξ‖ ^ 2 / (lam * (lam * normSq2 v + t))) := by
  set S := (lam : ℂ) • vecMulVec v (star v) + ν + ξ with hS
  have hP' := hP
  obtain ⟨⟨hPP, hPH⟩, -, hcomm, -⟩ := hP'
  set Q := 1 - P with hQ
  have hQQ : Q * Q = Q := IsIdempotentElem.one_sub hPP
  have hQH : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPH]
  set w := Q *ᵥ v with hw
  have hPw : P *ᵥ w = 0 := by
    rw [hw, mulVec_mulVec, hQ, mul_sub, mul_one, hPP, sub_self, zero_mulVec]
  set x := normSq2 w with hx
  set V := normSq2 v with hV
  set T0 := ν.trace.re with hT0
  set g := ‖ξ‖ with hg
  have hvw : star v ⬝ᵥ w = (x : ℂ) := by rw [hw, proj_norm hQQ hQH]
  have hwv : star w ⬝ᵥ v = (x : ℂ) := by
    rw [← star_ip, hvw]; simp
  have hF := topk_ker hS hν hξ hk hP w hPw
  have hSw : star w ⬝ᵥ (S *ᵥ w) = (lam : ℂ) * ((x : ℂ) * (x : ℂ)) + star w ⬝ᵥ (ν *ᵥ w) + star w ⬝ᵥ (ξ *ᵥ w) := by
    rw [hS, add_mulVec, add_mulVec, smul_mulVec, vmv_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvw, hwv]
  have hSv' : star w ⬝ᵥ (S *ᵥ v) = star w ⬝ᵥ (S *ᵥ w) := by
    have hv' : v = w + P *ᵥ v := by
      rw [hw, hQ, sub_mulVec, one_mulVec]; abel
    conv_lhs => rw [hv']
    rw [mulVec_add, dotProduct_add, ← mulVec_eq_of_mul_comm hcomm, ip_herm hPH, hPw]
    simp
  have hSv : star w ⬝ᵥ (S *ᵥ v) = (lam : ℂ) * ((V : ℂ) * (x : ℂ)) + star w ⬝ᵥ (ν *ᵥ v) + star w ⬝ᵥ (ξ *ᵥ v) := by
    rw [hS, add_mulVec, add_mulVec, smul_mulVec, vmv_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hwv, ip_self]
  set a := (star w ⬝ᵥ (ν *ᵥ w)).re with ha
  set p := ‖star w ⬝ᵥ (ν *ᵥ v)‖ with hp
  set q := ‖star w ⬝ᵥ (ξ *ᵥ v)‖ with hq
  have ha0 : 0 ≤ a := (Complex.nonneg_iff.mp (hν.dotProduct_mulVec_nonneg w)).1
  have hx0 : 0 ≤ x := normSq2_nonneg w
  have hVpos : 0 < V := normSq2_pos hv
  have hT00 : 0 ≤ T0 := trace_re_nonneg_of_psd hν
  have hg0 : 0 ≤ g := norm_nonneg _
  have H1 : lam * x ^ 2 + a ≤ (T0 / k + 2 * g) * x := by
    have e := congrArg Complex.re hSw
    simp only [Complex.add_re] at e
    have e2 : ((lam : ℂ) * ((x : ℂ) * (x : ℂ))).re = lam * x ^ 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [e2] at e
    have hξw := re_ip_mulVec_le ξ w
    have := neg_abs_le (star w ⬝ᵥ (ξ *ᵥ w)).re
    nlinarith
  have H2 : lam * V * x ≤ (T0 / k + g) * x + p + q := by
    have e := congrArg Complex.re (hSv.symm.trans hSv')
    rw [hSw] at e
    simp only [Complex.add_re] at e
    have e2 : ((lam : ℂ) * ((V : ℂ) * (x : ℂ))).re = lam * V * x := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    have e3 : ((lam : ℂ) * ((x : ℂ) * (x : ℂ))).re = lam * x ^ 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [e2, e3] at e
    have i1 := neg_le_of_abs_le (Complex.abs_re_le_norm (star w ⬝ᵥ (ν *ᵥ v)))
    have i2 := neg_le_of_abs_le (Complex.abs_re_le_norm (star w ⬝ᵥ (ξ *ᵥ v)))
    have hFS : (star w ⬝ᵥ (S *ᵥ w)).re = lam * x ^ 2 + a + (star w ⬝ᵥ (ξ *ᵥ w)).re := by
      have := congrArg Complex.re hSw
      simp only [Complex.add_re] at this
      rw [this, e3]
    linarith
  have hp2 : p ^ 2 ≤ a * T0 * V := by
    have h1 := psd_cs hν w v
    have h2 := psd_rayleigh_le_trace hν v
    have hb0 : 0 ≤ (star v ⬝ᵥ (ν *ᵥ v)).re := (Complex.nonneg_iff.mp (hν.dotProduct_mulVec_nonneg v)).1
    calc p ^ 2 ≤ a * (star v ⬝ᵥ (ν *ᵥ v)).re := h1
      _ ≤ a * (T0 * V) := mul_le_mul_of_nonneg_left h2 ha0
      _ = a * T0 * V := by ring
  have hq2 : q ^ 2 ≤ g ^ 2 * x * V := by
    have h1 := norm_ip_mulVec_le ξ w v
    have hq0 : 0 ≤ q := norm_nonneg _
    calc q ^ 2 ≤ (g * (‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖)) ^ 2 :=
          pow_le_pow_left₀ hq0 h1 2
      _ = g ^ 2 * x * V := by rw [hx, hV, normSq2_eq_norm, normSq2_eq_norm]; ring
  have H3 : x ≤ V := by
    have e : (V : ℂ) = (x : ℂ) + (normSq2 (P *ᵥ v) : ℂ) := by
      rw [hV, ← ip_self, ← hvw, ← proj_norm hPP hPH, ← dotProduct_add, hw, ← add_mulVec, hQ,
        sub_add_cancel, one_mulVec]
    have e' : V = x + normSq2 (P *ᵥ v) := by exact_mod_cast e
    have := normSq2_nonneg (P *ᵥ v)
    linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact real_final x V lam T0 t g a p q k hk' hx0 hVpos hlam hT00 ht hg0 ha0 (norm_nonneg _)
    (norm_nonneg _) H1 H2 hp2 hq2 H3
end QuantumOnePCA369.PauliPCA.SPECaux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∃ C : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (lam t : ℝ)
      (ν ξ Pj : Matrix ι ι ℂ) (k : ℕ),
      v ≠ 0 → 0 < lam → ν.PosSemidef → ξ.IsHermitian → 1 ≤ k → k ≤ Fintype.card ι →
      IsTopKProj ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν + ξ) Pj k →
      (Matrix.trace ν).re ≤ t →
      normSq2 ((1 - Pj).mulVec v) ≤
        C * (t / (lam * k) + k * opNorm ξ ^ 2 / (lam * (lam * normSq2 v + t))) := by
  refine ⟨96, ?_⟩
  intro ι _ _ v lam t ν ξ Pj k hv hlam hν hξ hk _ hP ht
  exact SPECaux.pruning_core v lam t ν ξ Pj k hv hlam hν hξ hk hP ht
