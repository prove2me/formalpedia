-- Prove2me | solution 1 for QNonlinSingle.lemma_S16
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:19:32.616746+00:00
-- url     : https://prove2.me/submissions/4e189fed-a7f5-4d84-a395-50afb873de80

import Mathlib
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_8c.hex_9c.Def_QNonlinSingle_PCE
open Matrix QNonlinSingle
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MomentEst
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B O ρ : Matrix ι ι ℂ}

lemma positive_pair (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hn : 0 ≤ B := nonneg_iff_posSemidef.mpr hb
  have hs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have h := (ha.conjTranspose_mul_mul_same (CFC.sqrt B)).trace_nonneg
  rw [hs.eq, trace_mul_cycle, CFC.sqrt_mul_sqrt_self B hn, trace_mul_comm] at h
  exact h

lemma pos_norm {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hz
  have h : (z.re : ℂ) = z := Complex.ext rfl hi
  exact (congrArg norm h.symm).trans (Complex.norm_of_nonneg hr)

lemma bound_pair (ha : A.PosSemidef) (hb : B.PosSemidef) (h1 : B ≤ 1) :
    ‖(A * B).trace‖ ≤ A.trace.re := by
  have h := (Complex.nonneg_iff.mp (positive_pair ha (Matrix.le_iff.mp h1))).1
  rw [mul_sub, mul_one, trace_sub, Complex.sub_re] at h
  rw [pos_norm (positive_pair ha hb)]
  exact sub_nonneg.mp h

omit [DecidableEq ι] in
lemma square (ho : O.IsHermitian) : (O * O).PosSemidef := by
  simpa only [ho.eq] using posSemidef_conjTranspose_mul_self O

lemma density_le (h : IsDensity ρ) : ρ ≤ 1 := by
  have hh := h.1.isHermitian
  have hsum := hh.trace_eq_sum_eigenvalues.symm.trans h.2
  have hdiag : (1 - diagonal (RCLike.ofReal ∘ hh.eigenvalues) : Matrix ι ι ℂ).PosSemidef := by
    rw [← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    apply sub_nonneg.mpr
    rw [← hsum]
    apply Finset.single_le_sum (f := fun i => (↑(hh.eigenvalues i) : ℂ)) _ (Finset.mem_univ i)
    intro j _
    exact Complex.nonneg_iff.mpr ⟨h.1.eigenvalues_nonneg j, rfl⟩
  have hc := hdiag.mul_mul_conjTranspose_same (hh.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [mul_sub, mul_one, sub_mul, ← star_eq_conjTranspose, hh.eigenvectorUnitary.property.2,
      ← Unitary.conjStarAlgAut_apply (S := ℂ), ← hh.spectral_theorem] at hc
  exact Matrix.le_iff.mpr hc

end MomentEst

namespace MomentEst
variable {d : ℕ} {ρ O : Matrix (Fin d) (Fin d) ℂ} {lam mu : ℝ} {ψ : Fin d → ℂ}

lemma principal (h : IsGappedState ρ lam ψ mu) (h1 : mu ≤ 1) : mu ≤ lam := by
  obtain ⟨hd, hu, hv, hg⟩ := h
  by_contra! hlt
  have trivial_orth (x : Fin d → ℂ) (hx : star ψ ⬝ᵥ x = 0) : x = 0 := by
    by_contra hx0
    have hn := (Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx0)).1
    have ha := (Complex.nonneg_iff.mp (hd.1.dotProduct_mulVec_nonneg x)).1
    exact (not_lt.mpr (ha.trans (hg x hx))) (mul_neg_of_neg_of_pos (by linarith) hn)
  have allv (x : Fin d → ℂ) : x = (star ψ ⬝ᵥ x) • ψ := by
    apply sub_eq_zero.mp
    apply trivial_orth
    rw [dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one, sub_self]
  have he : ρ = (lam : ℂ) • vecMulVec ψ (star ψ) := by
    apply Matrix.mulVec_injective
    funext x
    rw [smul_mulVec, vecMulVec_mulVec]
    calc
      ρ *ᵥ x = ρ *ᵥ ((star ψ ⬝ᵥ x) • ψ) := congrArg (ρ *ᵥ ·) (allv x)
      _ = _ := by
        rw [mulVec_smul, hv, smul_comm]
        simp
  have ht := hd.2
  rw [he, trace_smul, trace_vecMulVec, dotProduct_comm, hu, smul_eq_mul, mul_one] at ht
  have : lam = 1 := by exact_mod_cast ht
  linarith

lemma principal_power (h : IsGappedState ρ lam ψ mu) (t : ℕ) :
    ρ ^ t *ᵥ ψ = (lam : ℂ) ^ t • ψ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h.2.2.1, smul_smul, pow_succ]

lemma moment_lb (h : IsGappedState ρ lam ψ mu) (h0 : 0 < mu) (h1 : mu ≤ 1) (t : ℕ) :
    mu ^ t ≤ moment ρ t := by
  have hr : IsDensity (vecMulVec ψ (star ψ)) :=
    ⟨posSemidef_vecMulVec_self_star _, by rw [trace_vecMulVec, dotProduct_comm, h.2.1]⟩
  have hb := bound_pair (h.1.1.pow t) hr.1 (density_le hr)
  rw [mul_vecMulVec, trace_vecMulVec, principal_power h, dotProduct_comm,
      dotProduct_smul, h.2.1, smul_eq_mul, mul_one, ← Complex.ofReal_pow,
      Complex.norm_of_nonneg (pow_nonneg (h0.le.trans (principal h h1)) t)] at hb
  exact (pow_le_pow_left₀ h0.le (principal h h1) t).trans hb

lemma contract (hO : O.IsHermitian) (hn : opNorm O ≤ 1) : O * O ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (Matrix.nonneg_iff_posSemidef.mpr (square hO))).mp
  exact (norm_mul_le _ _).trans (mul_le_one₀ hn (norm_nonneg _) hn)

lemma obs_le (hd : IsDensity ρ) (hO : O.IsHermitian) (hn : opNorm O ≤ 1) (t : ℕ) :
    |obsMoment O ρ t| ≤ moment ρ t := by
  have hh := hd.1.pow t
  have hle := (Complex.nonneg_iff.mp
    (positive_pair (Matrix.le_iff.mp (contract hO hn)) hh)).1
  have hi : (1 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := by rw [IsHermitian, conjTranspose_one]
  have hplus := (Complex.nonneg_iff.mp (positive_pair (square (hi.add hO)) hh)).1
  have hminus := (Complex.nonneg_iff.mp (positive_pair (square (hi.sub hO)) hh)).1
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    trace_sub, trace_add, Complex.add_re, Complex.sub_re] at hplus hminus hle
  unfold obsMoment moment
  rw [abs_le]
  constructor <;> linarith only [hplus, hminus, hle]

lemma ratio {o p oh ph a η : ℝ} (ha : 0 < a) (hp : a ≤ p) (ho : |o| ≤ p)
    (hη : 0 < η) (hη' : η < 1) (hu : |oh - o| ≤ a * η / 3) (hv : |ph - p| ≤ a * η / 3) :
    |oh / ph - o / p| ≤ η := by
  have hp0 : 0 < p := ha.trans_le hp
  have hph : 2 * a / 3 ≤ ph := by
    nlinarith [abs_le.mp hv, mul_lt_mul_of_pos_left hη' ha]
  have hph0 : 0 < ph := by linarith
  rw [div_sub_div _ _ hph0.ne' hp0.ne', abs_div, abs_of_pos (mul_pos hph0 hp0),
    div_le_iff₀ (mul_pos hph0 hp0), show oh * p - ph * o = (oh - o) * p - (ph - p) * o by ring]
  calc
    _ ≤ |(oh - o) * p| + |(ph - p) * o| := abs_sub _ _
    _ ≤ a * η / 3 * p + a * η / 3 * p := by
      rw [abs_mul, abs_mul, abs_of_pos hp0]
      exact add_le_add (mul_le_mul_of_nonneg_right hu hp0.le) (mul_le_mul hv ho (abs_nonneg _) (by positivity))
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right hph (mul_pos hη hp0).le]

end MomentEst

open MomentEst

theorem solution (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (lam : ℝ) (ψ : Fin (2 ^ n) → ℂ) (mu η : ℝ) (t : ℕ)
    (O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (oh ph : ℝ) (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (hρ : IsGappedState ρ lam ψ mu)
    (hη0 : 0 < η) (hη1 : η < 1) (ht : 1 ≤ t) (hO : O.IsHermitian) (hOn : opNorm O ≤ 1)
    (hoh : |oh - obsMoment O ρ t| ≤ mu ^ t * η / 3)
    (hph : |ph - moment ρ t| ≤ mu ^ t * η / 3) :
    |oh / ph - obsMoment O ρ t / moment ρ t| ≤ η := by
  have _tpos : 0 < t := ht
  exact ratio (pow_pos hmu0 t) (moment_lb hρ hmu0 hmu1 t) (obs_le hρ.1 hO hOn t)
    hη0 hη1 hoh hph
