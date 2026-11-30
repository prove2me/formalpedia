-- Prove2me | solution 1 for LefebvreVariations.mub_exists_eight
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T14:52:06.850999+00:00
-- url     : https://prove2.me/submissions/3e80d230-81aa-4aff-b3b0-fa4411c65a33

import Mathlib
import Definitions.hex_a7.hex_2f.Def_DesignTest_IsMUBFamily

/-! A complete set of mutually unbiased bases of `ℂ^D`, from Gaussian-integer data.
Basis `r` is `{(√k r)⁻¹ • W r i}`; `k 0 = 1` (standard basis), `k r = D` otherwise.
The integer identities are checked by `decide +kernel`. -/

open GaussianInt

namespace MUBCert8

/-- Gaussian-integer Hermitian product `Σ conj(u j) * v j`. -/
def gip {d : ℕ} (u v : Fin d → GaussianInt) : GaussianInt := ∑ j, star (u j) * v j

noncomputable def mkVec {d : ℕ} (k : ℕ) (u : Fin d → GaussianInt) : EuclideanSpace ℂ (Fin d) :=
  (((Real.sqrt k)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (fun j => (u j : ℂ))

lemma inner_mkVec {d : ℕ} (k k' : ℕ) (u v : Fin d → GaussianInt) :
    inner ℂ (mkVec k u) (mkVec k' v) =
      (((Real.sqrt k)⁻¹ * (Real.sqrt k')⁻¹ : ℝ) : ℂ) * ((gip u v : GaussianInt) : ℂ) := by
  rw [mkVec, mkVec, inner_smul_left, inner_smul_right, EuclideanSpace.inner_toLp_toLp, gip,
    map_sum]
  simp only [dotProduct, Pi.star_apply, map_mul, toComplex_star, Complex.conj_ofReal,
    Complex.ofReal_mul, RCLike.star_def]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  funext j
  ring

lemma norm_mkVec {d : ℕ} (k : ℕ) (hk : 0 < k) (u : Fin d → GaussianInt) (h : gip u u = (k : GaussianInt)) :
    ‖mkVec k u‖ = 1 := by
  have h1 := inner_mkVec k k u u
  rw [h, map_natCast] at h1
  have hs : (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ * (k : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg k), inv_mul_cancel₀]
    exact_mod_cast hk.ne'
  have h3 : ‖mkVec k u‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h1, ← hs, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  have h4 := norm_nonneg (mkVec k u)
  nlinarith

lemma normsq_inner_mkVec {d : ℕ} (k k' : ℕ) (u v : Fin d → GaussianInt) :
    ‖inner ℂ (mkVec k u) (mkVec k' v)‖ ^ 2 = ((gip u v).norm : ℝ) / ((k : ℝ) * k') := by
  rw [inner_mkVec, norm_mul, mul_pow, Complex.norm_real, ← Complex.normSq_eq_norm_sq,
    ← intCast_real_norm, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

/-- From the integer identities to `IsMUBFamily`. -/
theorem isMUB_of {d n : ℕ} (W : Fin n → Fin d → Fin d → GaussianInt) (k : Fin n → ℕ)
    (hk : ∀ r, 0 < k r)
    (horth : ∀ r i j, gip (W r i) (W r j) = if i = j then ((k r : ℕ) : GaussianInt) else 0)
    (hunb : ∀ r s, r ≠ s → ∀ i j, (gip (W r i) (W s j)).norm * d = (k r : ℤ) * k s) :
    ∃ B : Fin n → Fin d → DesignTest.PureVec d, DesignTest.IsMUBFamily B := by
  refine ⟨fun r i => ⟨mkVec (k r) (W r i), ?_⟩, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    exact norm_mkVec _ (hk r) _ (by simpa using horth r i i)
  · intro r
    rw [orthonormal_iff_ite]
    intro i j
    simp only
    rw [inner_mkVec, horth]
    split_ifs with hij
    · have hs : (Real.sqrt (k r))⁻¹ * (Real.sqrt (k r))⁻¹ * (k r : ℝ) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀]
        exact_mod_cast (hk r).ne'
      rw [map_natCast]
      exact_mod_cast hs
    · simp
  · intro r s hrs i j
    simp only
    rw [normsq_inner_mkVec]
    have h := hunb r s hrs i j
    have hd : (d : ℝ) ≠ 0 := by
      rintro h0
      have := hk r
      have h' : ((gip (W r i) (W s j)).norm : ℝ) * d = (k r : ℝ) * k s := by exact_mod_cast h
      rw [h0, mul_zero] at h'
      have : (0 : ℝ) < (k r : ℝ) * k s := by
        have := hk s; positivity
      linarith
    have h' : ((gip (W r i) (W s j)).norm : ℝ) * d = (k r : ℝ) * k s := by exact_mod_cast h
    have hkr : (k r : ℝ) * k s ≠ 0 := by have := hk r; have := hk s; positivity
    rw [div_eq_div_iff hkr hd]
    linarith

end MUBCert8

namespace MUBCert8

/-- Basis `r`, vector `i`, coordinate `j` (Gaussian integers, before scaling). -/
def W : Fin 9 → Fin 8 → Fin 8 → GaussianInt :=
  ![![![(⟨1, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt)], ![(⟨0, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt)], ![(⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt)], ![(⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt)], ![(⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt)], ![(⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt)], ![(⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt)], ![(⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]],
  ![![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)]],
  ![![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)]],
  ![![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)]],
  ![![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)]],
  ![![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)]],
  ![![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)]],
  ![![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]],
  ![![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)], ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)]]]

def k (r : Fin 9) : ℕ := if r = 0 then 1 else 8

theorem hk : ∀ r, 0 < k r := by decide

theorem horth : ∀ r i j, gip (W r i) (W r j) = if i = j then ((k r : ℕ) : GaussianInt) else 0 := by
  decide +kernel

theorem hunb : ∀ r s, r ≠ s → ∀ i j, (gip (W r i) (W s j)).norm * 8 = (k r : ℤ) * k s := by
  decide +kernel

end MUBCert8

theorem solution :
    ∃ B : Fin 9 → Fin 8 → DesignTest.PureVec 8, DesignTest.IsMUBFamily B :=
  MUBCert8.isMUB_of MUBCert8.W MUBCert8.k MUBCert8.hk MUBCert8.horth MUBCert8.hunb
