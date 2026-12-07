-- Prove2me | solution 1 for WildeQIT.Compression.Supplement.theorem_13_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:21:29.145594+00:00
-- url     : https://prove2.me/submissions/96f7992d-0638-4231-a9c4-503f4ec22032

import Mathlib
import Definitions.hex_56.hex_a3.Def_WildeQIT_Degradable_IsDegradable
import Definitions.hex_ca.hex_f6.Def_WildeQIT_Degradable_complementaryApply
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble

open WildeQIT

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 13.5.2, p. 415.
-/


open Classical in
/-- **Theorem 13.5.2** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 415, (13.170)): "Suppose that a quantum channel `N` is
degradable. Then the coherent information `I_c(ρ, N)` is concave in the input density operator:
`∑_x p_X(x) I_c(ρ_x, N) ≤ I_c(∑_x p_X(x) ρ_x, N)`, where `p_X(x)` is a probability density function
and each `ρ_x` is a density operator", with `I_c(ρ, N) ≡ H(N(ρ)) − H(N^c(ρ))` (13.148).

Formalization Note: the ensemble has any finite alphabet `X` with the published `FinDist`
distribution ("probability density function" of a discrete variable). Degradability is the
published `WildeQIT.Degradable.IsDegradable`; `N^c` is the published complementary channel of the
canonical isometric extension (any other complementary channel gives the same entropy); `H` is
the published `QAlgorithms.vnEntropy` (bits). Decidable equality on the environment is
classical. -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N : QChannel a b) (hN : WildeQIT.Degradable.IsDegradable N) {X : Type} [Fintype X]
    (p : FinDist X) (ρ : X → Matrix a a ℂ) (hρ : ∀ x, IsDensityOperator (ρ x)) :
    ∑ x, p.prob x * (QAlgorithms.vnEntropy (N.apply (ρ x)) -
        QAlgorithms.vnEntropy (WildeQIT.Degradable.complementaryApply N (ρ x))) ≤
      QAlgorithms.vnEntropy (N.apply (∑ x, ((p.prob x : ℝ) : ℂ) • ρ x)) -
        QAlgorithms.vnEntropy
          (WildeQIT.Degradable.complementaryApply N (∑ x, ((p.prob x : ℝ) : ℂ) • ρ x)) := by
            open Matrix in
            open scoped Kronecker ComplexOrder in
            classical
            have L_scalar (lam : ℝ) (z x : ℂ) (hl : 0 ≤ lam) (hz : lam = 0 → z = 0) :
                2 * (z * x).re - lam * ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 / lam := by
              rcases hl.lt_or_eq with hl | hl
              · rw [le_div_iff₀ hl]
                have h : 0 ≤ ‖(starRingEnd ℂ) z - (lam:ℂ) * x‖ ^ 2 := by positivity
                rw [← Complex.normSq_eq_norm_sq] at h
                rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
                simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
                  Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] at h ⊢
                nlinarith [h]
              · subst hl
                simp [hz rfl]
            have L_Jbound {n : Type} [Fintype n] [DecidableEq n] (W U : Matrix n n ℂ) (r s : n → ℝ)
                (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
                (hr : ∀ b, 0 ≤ r b) (hs : ∀ a, 0 ≤ s a) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
                (X : Matrix n n ℂ) :
                2 * ((W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * X).trace.re
                  - (1 - u) * (Xᴴ * X * (W * diagonal (fun b => (r b : ℂ)) * Wᴴ)).trace.re
                  - u * (Xᴴ * (U * diagonal (fun a => (s a : ℂ)) * Uᴴ) * X).trace.re
                ≤ ∑ a, ∑ b, ‖(Wᴴ * U) b a‖ ^ 2 * r b ^ 2 / ((1 - u) * r b + u * s a) := by
              have Lsc : ∀ (lam : ℝ) (z x : ℂ) (hl : 0 ≤ lam) (hz : lam = 0 → z = 0),
                  2 * (z * x).re - lam * ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 / lam := by
                intro lam z x hl hz
                rcases hl.lt_or_eq with hl | hl
                · rw [le_div_iff₀ hl]
                  have h : 0 ≤ ‖(starRingEnd ℂ) z - (lam:ℂ) * x‖ ^ 2 := by positivity
                  rw [← Complex.normSq_eq_norm_sq] at h
                  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
                  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
                    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] at h ⊢
                  nlinarith [h]
                · subst hl
                  simp [hz rfl]
              have hlam : ∀ a b, (1 - u) * r b + u * s a = 0 → r b = 0 := by
                intro a b h
                have h1 : (1 - u) * r b = 0 := by
                  nlinarith [mul_nonneg hu0.le (hs a), mul_nonneg (sub_nonneg.2 hu1.le) (hr b)]
                rcases mul_eq_zero.1 h1 with h2 | h2
                · linarith
                · exact h2
              have hnz : ∀ a b, ‖(r b : ℂ) * (Wᴴ * U) b a‖ ^ 2 = ‖(Wᴴ * U) b a‖ ^ 2 * r b ^ 2 := by
                intro a b
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
              have key : ∀ Xt : Matrix n n ℂ,
                  2 * ((W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * (U * Xt * Wᴴ)).trace.re
                  - (1 - u) * ((U * Xt * Wᴴ)ᴴ * (U * Xt * Wᴴ) * (W * diagonal (fun b => (r b : ℂ)) * Wᴴ)).trace.re
                  - u * ((U * Xt * Wᴴ)ᴴ * (U * diagonal (fun a => (s a : ℂ)) * Uᴴ) * (U * Xt * Wᴴ)).trace.re
                  = ∑ a, ∑ b, (2 * (((r b : ℂ) * (Wᴴ * U) b a) * Xt a b).re
                      - ((1 - u) * r b + u * s a) * ‖Xt a b‖ ^ 2) := by
                intro Xt
                have t1 : ((W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * (U * Xt * Wᴴ)).trace
                    = ∑ b, ∑ a, (r b : ℂ) * (Wᴴ * U) b a * Xt a b := by
                  have : W * diagonal (fun b => (r b : ℂ)) * Wᴴ * (U * Xt * Wᴴ)
                      = W * (diagonal (fun b => (r b : ℂ)) * (Wᴴ * U) * Xt * Wᴴ) := by simp only [mul_assoc]
                  rw [this, trace_mul_comm, ← mul_assoc, mul_assoc _ Wᴴ W, hW2, mul_one]
                  rw [Matrix.trace]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [diag_apply, mul_apply]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [show (diagonal (fun b => (r b:ℂ)) * Wᴴ * U) = diagonal (fun b => (r b:ℂ)) * (Wᴴ * U)
                    from Matrix.mul_assoc _ _ _, diagonal_mul]
                have t2 : ((U * Xt * Wᴴ)ᴴ * (U * Xt * Wᴴ) * (W * diagonal (fun b => (r b : ℂ)) * Wᴴ)).trace
                    = ∑ b, ∑ a, (r b : ℂ) * (starRingEnd ℂ (Xt a b) * Xt a b) := by
                  have : (U * Xt * Wᴴ)ᴴ * (U * Xt * Wᴴ) * (W * diagonal (fun b => (r b : ℂ)) * Wᴴ)
                      = W * (Xtᴴ * (Uᴴ * U) * Xt * (Wᴴ * W) * diagonal (fun b => (r b : ℂ)) * Wᴴ) := by
                    simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
                  rw [this, trace_mul_comm, hU2, hW2, mul_one, mul_one, mul_assoc, mul_assoc, hW2, mul_one]
                  rw [Matrix.trace]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [diag_apply, mul_diagonal, mul_apply]
                  simp only [Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [conjTranspose_apply]; simp; ring
                have t3 : ((U * Xt * Wᴴ)ᴴ * (U * diagonal (fun a => (s a : ℂ)) * Uᴴ) * (U * Xt * Wᴴ)).trace
                    = ∑ b, ∑ a, (s a : ℂ) * (starRingEnd ℂ (Xt a b) * Xt a b) := by
                  have : (U * Xt * Wᴴ)ᴴ * (U * diagonal (fun a => (s a : ℂ)) * Uᴴ) * (U * Xt * Wᴴ)
                      = W * (Xtᴴ * (Uᴴ * U) * diagonal (fun a => (s a : ℂ)) * (Uᴴ * U) * Xt * Wᴴ) := by
                    simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
                  rw [this, trace_mul_comm, hU2, mul_one, mul_one, mul_assoc, mul_assoc, hW2, mul_one]
                  rw [Matrix.trace]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [diag_apply, mul_apply]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [mul_diagonal, conjTranspose_apply]; simp; ring

                rw [t1, t2, t3]
                simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
                rw [Complex.conj_mul', Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← Complex.ofReal_pow,
                  Complex.ofReal_re]
                ring
              obtain ⟨Xt, hX⟩ : ∃ Xt, X = U * Xt * Wᴴ := ⟨Uᴴ * X * W, by
                simp only [← mul_assoc, hU1, one_mul]; rw [mul_assoc, hW1, mul_one]⟩
              subst hX
              rw [key]
              refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
              rw [← hnz]
              refine Lsc _ _ _ (by nlinarith [mul_nonneg hu0.le (hs a), mul_nonneg (sub_nonneg.2 hu1.le) (hr b)]) ?_
              intro h
              rw [hlam a b h]; simp
            have L_Jattain {n : Type} [Fintype n] [DecidableEq n] (W U : Matrix n n ℂ) (r s : n → ℝ)
                (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
                (hr : ∀ b, 0 ≤ r b) (hs : ∀ a, 0 ≤ s a) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
                ∃ X : Matrix n n ℂ,
                2 * ((W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * X).trace.re
                  - (1 - u) * (Xᴴ * X * (W * diagonal (fun b => (r b : ℂ)) * Wᴴ)).trace.re
                  - u * (Xᴴ * (U * diagonal (fun a => (s a : ℂ)) * Uᴴ) * X).trace.re
                = ∑ a, ∑ b, ‖(Wᴴ * U) b a‖ ^ 2 * r b ^ 2 / ((1 - u) * r b + u * s a) := by
              have hlam : ∀ a b, (1 - u) * r b + u * s a = 0 → r b = 0 := by
                intro a b h
                have h1 : (1 - u) * r b = 0 := by
                  nlinarith [mul_nonneg hu0.le (hs a), mul_nonneg (sub_nonneg.2 hu1.le) (hr b)]
                rcases mul_eq_zero.1 h1 with h2 | h2
                · linarith
                · exact h2
              have hnz : ∀ a b, ‖(r b : ℂ) * (Wᴴ * U) b a‖ ^ 2 = ‖(Wᴴ * U) b a‖ ^ 2 * r b ^ 2 := by
                intro a b
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
              have key : ∀ Xt : Matrix n n ℂ,
                  2 * ((W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * (U * Xt * Wᴴ)).trace.re
                  - (1 - u) * ((U * Xt * Wᴴ)ᴴ * (U * Xt * Wᴴ) * (W * diagonal (fun b => (r b : ℂ)) * Wᴴ)).trace.re
                  - u * ((U * Xt * Wᴴ)ᴴ * (U * diagonal (fun a => (s a : ℂ)) * Uᴴ) * (U * Xt * Wᴴ)).trace.re
                  = ∑ a, ∑ b, (2 * (((r b : ℂ) * (Wᴴ * U) b a) * Xt a b).re
                      - ((1 - u) * r b + u * s a) * ‖Xt a b‖ ^ 2) := by
                intro Xt
                have t1 : ((W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * (U * Xt * Wᴴ)).trace
                    = ∑ b, ∑ a, (r b : ℂ) * (Wᴴ * U) b a * Xt a b := by
                  have : W * diagonal (fun b => (r b : ℂ)) * Wᴴ * (U * Xt * Wᴴ)
                      = W * (diagonal (fun b => (r b : ℂ)) * (Wᴴ * U) * Xt * Wᴴ) := by simp only [mul_assoc]
                  rw [this, trace_mul_comm, ← mul_assoc, mul_assoc _ Wᴴ W, hW2, mul_one]
                  rw [Matrix.trace]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [diag_apply, mul_apply]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [show (diagonal (fun b => (r b:ℂ)) * Wᴴ * U) = diagonal (fun b => (r b:ℂ)) * (Wᴴ * U)
                    from Matrix.mul_assoc _ _ _, diagonal_mul]
                have t2 : ((U * Xt * Wᴴ)ᴴ * (U * Xt * Wᴴ) * (W * diagonal (fun b => (r b : ℂ)) * Wᴴ)).trace
                    = ∑ b, ∑ a, (r b : ℂ) * (starRingEnd ℂ (Xt a b) * Xt a b) := by
                  have : (U * Xt * Wᴴ)ᴴ * (U * Xt * Wᴴ) * (W * diagonal (fun b => (r b : ℂ)) * Wᴴ)
                      = W * (Xtᴴ * (Uᴴ * U) * Xt * (Wᴴ * W) * diagonal (fun b => (r b : ℂ)) * Wᴴ) := by
                    simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
                  rw [this, trace_mul_comm, hU2, hW2, mul_one, mul_one, mul_assoc, mul_assoc, hW2, mul_one]
                  rw [Matrix.trace]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [diag_apply, mul_diagonal, mul_apply]
                  simp only [Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [conjTranspose_apply]; simp; ring
                have t3 : ((U * Xt * Wᴴ)ᴴ * (U * diagonal (fun a => (s a : ℂ)) * Uᴴ) * (U * Xt * Wᴴ)).trace
                    = ∑ b, ∑ a, (s a : ℂ) * (starRingEnd ℂ (Xt a b) * Xt a b) := by
                  have : (U * Xt * Wᴴ)ᴴ * (U * diagonal (fun a => (s a : ℂ)) * Uᴴ) * (U * Xt * Wᴴ)
                      = W * (Xtᴴ * (Uᴴ * U) * diagonal (fun a => (s a : ℂ)) * (Uᴴ * U) * Xt * Wᴴ) := by
                    simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
                  rw [this, trace_mul_comm, hU2, mul_one, mul_one, mul_assoc, mul_assoc, hW2, mul_one]
                  rw [Matrix.trace]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [diag_apply, mul_apply]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [mul_diagonal, conjTranspose_apply]; simp; ring

                rw [t1, t2, t3]
                simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
                rw [Complex.conj_mul', Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← Complex.ofReal_pow,
                  Complex.ofReal_re]
                ring
              refine ⟨U * (Matrix.of fun a b => starRingEnd ℂ ((r b : ℂ) * (Wᴴ * U) b a)
                  / (((1 - u) * r b + u * s a : ℝ) : ℂ)) * Wᴴ, ?_⟩
              rw [key]
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              rw [← hnz, Matrix.of_apply]
              set z : ℂ := (r b : ℂ) * (Wᴴ * U) b a
              set lam : ℝ := (1 - u) * r b + u * s a with hlamdef
              have hl0 : 0 ≤ lam := by
                nlinarith [mul_nonneg hu0.le (hs a), mul_nonneg (sub_nonneg.2 hu1.le) (hr b)]
              rcases hl0.lt_or_eq with hl | hl
              · rw [mul_div_assoc', Complex.mul_conj', norm_div, Complex.norm_conj, Complex.norm_real,
                  Real.norm_of_nonneg hl0, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
                field_simp
                ring
              · have hz : z = 0 := by
                  have := hlam a b hl.symm
                  simp [z, this]
                rw [hz]; simp
            have L_KS {n m ι : Type} [Fintype n] [Fintype m] [Fintype ι] [DecidableEq n]
                (K : ι → Matrix m n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
                (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
                (Y : Matrix m m ℂ) :
                2 * ((∑ i, K i * ρ * (K i)ᴴ) * Y).trace.re
                  - (1 - u) * (Yᴴ * Y * (∑ i, K i * ρ * (K i)ᴴ)).trace.re
                  - u * (Yᴴ * (∑ i, K i * σ * (K i)ᴴ) * Y).trace.re
                ≤ 2 * (ρ * (∑ i, (K i)ᴴ * Y * K i)).trace.re
                  - (1 - u) * ((∑ i, (K i)ᴴ * Y * K i)ᴴ * (∑ i, (K i)ᴴ * Y * K i) * ρ).trace.re
                  - u * ((∑ i, (K i)ᴴ * Y * K i)ᴴ * σ * (∑ i, (K i)ᴴ * Y * K i)).trace.re := by
              set X := ∑ i, (K i)ᴴ * Y * K i with hX
              have hXH : Xᴴ = ∑ i, (K i)ᴴ * Yᴴ * K i := by
                rw [hX, conjTranspose_sum]
                simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
              -- trace nonneg of A ρ Aᴴ sums
              have trnn : ∀ (τ : Matrix n n ℂ), τ.PosSemidef → ∀ A : ι → Matrix m n ℂ,
                  0 ≤ (∑ i, (A i)ᴴ * A i * τ).trace.re := by
                intro τ hτ A
                rw [trace_sum, Complex.re_sum]
                refine Finset.sum_nonneg fun i _ => ?_
                rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
                have := (hτ.mul_mul_conjTranspose_same (A i)).trace_nonneg
                rw [← Matrix.mul_assoc]
                exact (Complex.nonneg_iff.mp this).1
              have e1 : ((∑ i, K i * ρ * (K i)ᴴ) * Y).trace = (ρ * X).trace := by
                rw [hX, Finset.sum_mul, Finset.mul_sum, trace_sum, trace_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
              have id1 : ∑ i, (Y * K i - K i * X)ᴴ * (Y * K i - K i * X)
                  = (∑ i, (K i)ᴴ * (Yᴴ * Y) * K i) - Xᴴ * X := by
                have : ∀ i, (Y * K i - K i * X)ᴴ * (Y * K i - K i * X)
                    = (K i)ᴴ * (Yᴴ * Y) * K i - ((K i)ᴴ * Yᴴ * K i) * X - Xᴴ * ((K i)ᴴ * Y * K i)
                      + Xᴴ * ((K i)ᴴ * K i) * X := by
                  intro i
                  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
                  simp only [Matrix.mul_assoc]
                  abel
                simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                simp only [← Finset.sum_mul, ← Finset.mul_sum, hK, Matrix.mul_one, ← hXH, ← hX]
                abel
              have id2 : ∑ i, (Yᴴ * K i - K i * Xᴴ)ᴴ * (Yᴴ * K i - K i * Xᴴ)
                  = (∑ i, (K i)ᴴ * (Y * Yᴴ) * K i) - X * Xᴴ := by
                have : ∀ i, (Yᴴ * K i - K i * Xᴴ)ᴴ * (Yᴴ * K i - K i * Xᴴ)
                    = (K i)ᴴ * (Y * Yᴴ) * K i - ((K i)ᴴ * Y * K i) * Xᴴ - X * ((K i)ᴴ * Yᴴ * K i)
                      + X * ((K i)ᴴ * K i) * Xᴴ := by
                  intro i
                  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
                    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
                  simp only [Matrix.mul_assoc, conjTranspose_conjTranspose]
                  abel
                simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                simp only [← Finset.sum_mul, ← Finset.mul_sum, hK, Matrix.mul_one, ← hXH, ← hX]
                abel
              have e2 : (Yᴴ * Y * (∑ i, K i * ρ * (K i)ᴴ)).trace
                  = ((∑ i, (K i)ᴴ * (Yᴴ * Y) * K i) * ρ).trace := by
                rw [Finset.mul_sum, Finset.sum_mul, trace_sum, trace_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
              have e3 : (Yᴴ * (∑ i, K i * σ * (K i)ᴴ) * Y).trace
                  = ((∑ i, (K i)ᴴ * (Y * Yᴴ) * K i) * σ).trace := by
                rw [Finset.mul_sum, Finset.sum_mul, trace_sum, Finset.sum_mul, trace_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm,
                  ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Y]
              have e4 : (Xᴴ * σ * X).trace = (X * Xᴴ * σ).trace := by
                rw [trace_mul_comm, ← Matrix.mul_assoc]
              have i1 : (Xᴴ * X * ρ).trace.re ≤ ((∑ i, (K i)ᴴ * (Yᴴ * Y) * K i) * ρ).trace.re := by
                have := trnn ρ hρ (fun i => Y * K i - K i * X)
                rw [← Finset.sum_mul, id1, sub_mul, trace_sub, Complex.sub_re] at this
                linarith
              have i2 : (X * Xᴴ * σ).trace.re ≤ ((∑ i, (K i)ᴴ * (Y * Yᴴ) * K i) * σ).trace.re := by
                have := trnn σ hσ (fun i => Yᴴ * K i - K i * Xᴴ)
                rw [← Finset.sum_mul, id2, sub_mul, trace_sub, Complex.sub_re] at this
                linarith
              rw [e1, e2, e3, e4]
              have h1u : 0 ≤ 1 - u := by linarith
              nlinarith [mul_le_mul_of_nonneg_left i1 h1u, mul_le_mul_of_nonneg_left i2 hu0]
            have L_rowsum {n : Type} [Fintype n] [DecidableEq n] (W U : Matrix n n ℂ) (r : n → ℝ)
                (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
                ∑ a, ∑ b, ‖(Wᴴ * U) b a‖ ^ 2 * r b = (W * diagonal (fun b => (r b : ℂ)) * Wᴴ).trace.re := by
              have hM : (Wᴴ * U) * (Wᴴ * U)ᴴ = 1 := by
                rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
                  hU1, Matrix.one_mul, hW2]
              have hrow : ∀ b, ∑ a, ‖(Wᴴ * U) b a‖ ^ 2 = 1 := by
                intro b
                have := congrFun (congrFun hM b) b
                rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
                have h2 : ((∑ a, ‖(Wᴴ * U) b a‖ ^ 2 : ℝ) : ℂ) = 1 := by
                  rw [← this]; push_cast
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                  push_cast; ring
                exact_mod_cast h2
              rw [Finset.sum_comm]
              simp_rw [← Finset.sum_mul, hrow, one_mul]
              rw [trace_mul_comm, ← Matrix.mul_assoc, hW2, Matrix.one_mul, trace_diagonal, Complex.re_sum]
              simp
            have L_integral {n : Type} [Fintype n] (c : n → n → ℝ) (r s : n → ℝ)
                (hc : ∀ a b, 0 ≤ c a b) (hr : ∀ b, 0 ≤ r b) (hs : ∀ a, 0 ≤ s a)
                (hsupp : ∀ a b, c a b ≠ 0 → 0 < r b → 0 < s a) :
                IntervalIntegrable (fun u => ∑ a, ∑ b, c a b * (r b * (r b - s a) / ((1 - u) * r b + u * s a)))
                  MeasureTheory.volume 0 1 ∧
                ∫ u in (0:ℝ)..1, ∑ a, ∑ b, c a b * (r b * (r b - s a) / ((1 - u) * r b + u * s a))
                  = ∑ a, ∑ b, c a b * (r b * (Real.log (r b) - Real.log (s a))) := by
              have term : ∀ (C R S : ℝ), 0 ≤ R → 0 ≤ S → (C ≠ 0 → 0 < R → 0 < S) →
                  IntervalIntegrable (fun u : ℝ => C * (R * (R - S) / ((1 - u) * R + u * S)))
                    MeasureTheory.volume 0 1 ∧
                  ∫ u in (0:ℝ)..1, C * (R * (R - S) / ((1 - u) * R + u * S))
                    = C * (R * (Real.log R - Real.log S)) := by
                intro C R S hR hS hCS
                by_cases hC : C = 0
                · subst hC; simp
                rcases hR.lt_or_eq with hR' | hR'
                swap
                · subst hR'; simp
                have hS' := hCS hC hR'
                have hD : ∀ u ∈ Set.uIcc (0:ℝ) 1, 0 < (1 - u) * R + u * S := by
                  intro u hu
                  rw [Set.uIcc_of_le zero_le_one] at hu
                  rcases hu with ⟨h0, h1⟩
                  rcases h0.lt_or_eq with h0' | h0'
                  · have : 0 ≤ (1 - u) * R := mul_nonneg (by linarith) hR
                    have : 0 < u * S := mul_pos h0' hS'
                    linarith
                  · subst h0'; simp [hR']
                have hcont : ContinuousOn (fun u : ℝ => C * (R * (R - S) / ((1 - u) * R + u * S)))
                    (Set.uIcc 0 1) := by
                  apply ContinuousOn.mul continuousOn_const
                  apply ContinuousOn.div continuousOn_const (by fun_prop)
                  intro u hu; exact (hD u hu).ne'
                have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume)
                refine ⟨hint, ?_⟩
                rw [intervalIntegral.integral_const_mul]
                have hderiv : ∀ u ∈ Set.uIcc (0:ℝ) 1,
                    HasDerivAt (fun u : ℝ => -R * Real.log ((1 - u) * R + u * S))
                      (R * (R - S) / ((1 - u) * R + u * S)) u := by
                  intro u hu
                  have h1 : HasDerivAt (fun u : ℝ => (1 - u) * R + u * S) (S - R) u := by
                    have := ((hasDerivAt_id u).const_sub 1).mul_const R |>.add ((hasDerivAt_id u).mul_const S)
                    exact this.congr_deriv (by ring)
                  have h2 := (h1.log (hD u hu).ne').const_mul (-R)
                  exact h2.congr_deriv (by ring)
                have hint2 : IntervalIntegrable (fun u : ℝ => R * (R - S) / ((1 - u) * R + u * S))
                    MeasureTheory.volume 0 1 := by
                  apply ContinuousOn.intervalIntegrable
                  apply ContinuousOn.div continuousOn_const (by fun_prop)
                  intro u hu; exact (hD u hu).ne'
                rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
                simp only [sub_self, zero_mul, one_mul, sub_zero, zero_add, add_zero]
                ring
              have hterm : ∀ a b, IntervalIntegrable
                  (fun u : ℝ => c a b * (r b * (r b - s a) / ((1 - u) * r b + u * s a)))
                    MeasureTheory.volume 0 1 ∧
                  ∫ u in (0:ℝ)..1, c a b * (r b * (r b - s a) / ((1 - u) * r b + u * s a))
                    = c a b * (r b * (Real.log (r b) - Real.log (s a))) :=
                fun a b => term (c a b) (r b) (s a) (hr b) (hs a) (hsupp a b)
              have hrow : ∀ a, IntervalIntegrable
                  (fun u : ℝ => ∑ b, c a b * (r b * (r b - s a) / ((1 - u) * r b + u * s a)))
                    MeasureTheory.volume 0 1 := by
                intro a
                have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := 0) (b := 1)
                  (s := Finset.univ) (f := fun b u => c a b * (r b * (r b - s a) / ((1 - u) * r b + u * s a)))
                  (fun b _ => (hterm a b).1)
                rw [Finset.sum_fn] at this; exact this
              refine ⟨?_, ?_⟩
              · have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := 0) (b := 1)
                  (s := Finset.univ)
                  (f := fun a u => ∑ b, c a b * (r b * (r b - s a) / ((1 - u) * r b + u * s a)))
                  (fun a _ => hrow a)
                rw [Finset.sum_fn] at this; exact this
              · rw [intervalIntegral.integral_finsetSum (fun a _ => hrow a)]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [intervalIntegral.integral_finsetSum (fun b _ => (hterm a b).1)]
                exact Finset.sum_congr rfl fun b _ => (hterm a b).2
            have L_supp {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
                (ω : Matrix (X × Y) (X × Y) ℂ) (hω : ω.PosSemidef)
                (W : Matrix (X × Y) (X × Y) ℂ) (r : X × Y → ℝ) (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1)
                (hωW : ω = W * diagonal (fun b => (r b : ℂ)) * Wᴴ)
                (UA : Matrix X X ℂ) (α : X → ℝ) (hUA1 : UA * UAᴴ = 1) (hUA2 : UAᴴ * UA = 1)
                (hA : WildeQIT.partialTraceRight ω = UA * diagonal (fun i => (α i : ℂ)) * UAᴴ)
                (UB : Matrix Y Y ℂ) (β : Y → ℝ) (hUB1 : UB * UBᴴ = 1) (hUB2 : UBᴴ * UB = 1)
                (hB : WildeQIT.partialTraceLeft ω = UB * diagonal (fun j => (β j : ℂ)) * UBᴴ)
                (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) :
                ∀ a b, ‖(Wᴴ * (UA ⊗ₖ UB)) b a‖ ^ 2 ≠ 0 → 0 < r b → 0 < α a.1 * β a.2 := by
              intro a b hab hrb
              set U := UA ⊗ₖ UB with hU
              set M := Wᴴ * U with hM
              have hP : (Uᴴ * ω * U).PosSemidef := hω.conjTranspose_mul_mul_same U
              have hPeq : Uᴴ * ω * U = Mᴴ * diagonal (fun b => (r b : ℂ)) * M := by
                rw [hωW, hM, conjTranspose_mul, conjTranspose_conjTranspose]
                simp only [Matrix.mul_assoc]
              -- r nonneg
              have hr : ∀ c, 0 ≤ r c := by
                intro c
                have h1 : (Wᴴ * ω * W).PosSemidef := hω.conjTranspose_mul_mul_same W
                have h2 : Wᴴ * ω * W = diagonal (fun b => (r b : ℂ)) := by
                  rw [hωW]
                  calc Wᴴ * (W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * W
                      = (Wᴴ * W) * diagonal (fun b => (r b : ℂ)) * (Wᴴ * W) := by
                        simp only [Matrix.mul_assoc]
                    _ = _ := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
                have := h1.diag_nonneg (i := c)
                rw [h2, diagonal_apply_eq] at this
                exact_mod_cast this
              -- diagonal entry formula
              have hdiag : ∀ c, ((Uᴴ * ω * U) c c).re = ∑ b, r b * ‖M b c‖ ^ 2 := by
                intro c
                rw [hPeq]
                simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, mul_ite, mul_zero,
                  Finset.sum_ite_eq', Finset.mem_univ, if_true, Complex.re_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Complex.star_def, mul_comm ((starRingEnd ℂ) (M x c)), mul_assoc, Complex.conj_mul',
                  ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
              have hPA : WildeQIT.partialTraceRight (Uᴴ * ω * U) = UAᴴ * WildeQIT.partialTraceRight ω * UA := by
                have hd : ∀ y y', ∑ k, UB y' k * star (UB y k) = if y' = y then 1 else 0 := by
                  intro y y'
                  have := congrFun (congrFun hUB1 y') y
                  simp only [mul_apply, conjTranspose_apply, one_apply] at this
                  exact this
                ext i i'
                simp only [hU, WildeQIT.partialTraceRight, of_apply, mul_apply, conjTranspose_apply,
                  kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, star_mul']
                conv_lhs =>
                  rw [Finset.sum_comm]
                  enter [2, x']
                  rw [Finset.sum_comm]
                  enter [2, y']
                  rw [Finset.sum_comm]
                  enter [2, x]
                  rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x' _ => ?_
                have e1 : ∀ y' x y, ∑ k, star (UA x i) * star (UB y k) * ω (x, y) (x', y') * (UA x' i' * UB y' k)
                    = star (UA x i) * ω (x, y) (x', y') * UA x' i' * (if y' = y then 1 else 0) := by
                  intro y' x y
                  rw [← hd y y', Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  ring
                simp only [e1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
                rw [Finset.sum_comm]
              have hPB : WildeQIT.partialTraceLeft (Uᴴ * ω * U) = UBᴴ * WildeQIT.partialTraceLeft ω * UB := by
                have hd : ∀ x x', ∑ k, UA x' k * star (UA x k) = if x' = x then 1 else 0 := by
                  intro x x'
                  have := congrFun (congrFun hUA1 x') x
                  simp only [mul_apply, conjTranspose_apply, one_apply] at this
                  exact this
                ext j j'
                simp only [hU, WildeQIT.partialTraceLeft, of_apply, mul_apply, conjTranspose_apply,
                  kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, star_mul']
                conv_lhs =>
                  rw [Finset.sum_comm]
                  enter [2, x']
                  rw [Finset.sum_comm]
                  enter [2, y']
                  rw [Finset.sum_comm]
                  enter [2, x]
                  rw [Finset.sum_comm]
                conv_lhs =>
                  enter [2, x', 2, y']
                  rw [Finset.sum_comm]
                have e1 : ∀ x' y' y x, ∑ k, star (UA x k) * star (UB y j) * ω (x, y) (x', y') * (UA x' k * UB y' j')
                    = star (UB y j) * ω (x, y) (x', y') * UB y' j' * (if x' = x then 1 else 0) := by
                  intro x' y' y x
                  rw [← hd x x', Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  ring
                simp only [e1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y' _ => ?_
                rw [Finset.sum_comm]
              have hdA : ∀ i, (WildeQIT.partialTraceRight (Uᴴ * ω * U)) i i = α i := by
                intro i
                rw [hPA, hA]
                have : UAᴴ * (UA * diagonal (fun i => (α i : ℂ)) * UAᴴ) * UA
                    = diagonal (fun i => (α i : ℂ)) := by
                  calc UAᴴ * (UA * diagonal (fun i => (α i : ℂ)) * UAᴴ) * UA
                      = (UAᴴ * UA) * diagonal (fun i => (α i : ℂ)) * (UAᴴ * UA) := by
                        simp only [Matrix.mul_assoc]
                    _ = _ := by rw [hUA2, Matrix.one_mul, Matrix.mul_one]
                rw [this, diagonal_apply_eq]
              have hdB : ∀ j, (WildeQIT.partialTraceLeft (Uᴴ * ω * U)) j j = β j := by
                intro j
                rw [hPB, hB]
                have : UBᴴ * (UB * diagonal (fun j => (β j : ℂ)) * UBᴴ) * UB
                    = diagonal (fun j => (β j : ℂ)) := by
                  calc UBᴴ * (UB * diagonal (fun j => (β j : ℂ)) * UBᴴ) * UB
                      = (UBᴴ * UB) * diagonal (fun j => (β j : ℂ)) * (UBᴴ * UB) := by
                        simp only [Matrix.mul_assoc]
                    _ = _ := by rw [hUB2, Matrix.one_mul, Matrix.mul_one]
                rw [this, diagonal_apply_eq]
              have hPre : ∀ c, 0 ≤ ((Uᴴ * ω * U) c c).re := fun c => (Complex.le_def.mp (hP.diag_nonneg (i := c))).1
              -- if P a a = 0 then contradiction
              have hPa : ((Uᴴ * ω * U) a a).re ≠ 0 := by
                intro h0
                rw [hdiag a] at h0
                have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_nonneg (hr c) (sq_nonneg ‖M c a‖))).mp
                  h0 b (Finset.mem_univ _)
                rcases mul_eq_zero.mp this with h | h
                · exact (ne_of_gt hrb) h
                · exact hab h
              have hα0 : α a.1 ≠ 0 := by
                intro h0
                apply hPa
                have h1 := hdA a.1
                rw [h0] at h1
                simp only [WildeQIT.partialTraceRight, of_apply] at h1
                have h2 := congrArg Complex.re h1
                rw [Complex.re_sum] at h2
                have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hPre (a.1, c))).mp (by simpa using h2)
                  a.2 (Finset.mem_univ _)
                simpa using this
              have hβ0 : β a.2 ≠ 0 := by
                intro h0
                apply hPa
                have h1 := hdB a.2
                rw [h0] at h1
                simp only [WildeQIT.partialTraceLeft, of_apply] at h1
                have h2 := congrArg Complex.re h1
                rw [Complex.re_sum] at h2
                have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hPre (c, a.2))).mp (by simpa using h2)
                  a.1 (Finset.mem_univ _)
                simpa using this
              exact mul_pos (lt_of_le_of_ne (hα _) (Ne.symm hα0)) (lt_of_le_of_ne (hβ _) (Ne.symm hβ0))
            have L_ent {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
                QAlgorithms.vnEntropy A * Real.log 2
                  = - ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
              unfold QAlgorithms.vnEntropy
              rw [hA.cfc_eq]
              unfold Matrix.IsHermitian.cfc
              rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
                Matrix.trace_diagonal]
              have h2 : Real.log 2 ≠ 0 := by positivity
              simp only [Function.comp_apply, Complex.re_sum, RCLike.ofReal_re, Real.logb]
              rw [neg_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← RCLike.re_to_complex, RCLike.ofReal_re]
              field_simp
            have L_trlog {n : Type} [Fintype n] [DecidableEq n] (W U : Matrix n n ℂ) (r f : n → ℝ)
                (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
                ∑ a, ∑ b, ‖(Wᴴ * U) b a‖ ^ 2 * (r b * f a)
                  = ((W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * (U * diagonal (fun a => (f a : ℂ)) * Uᴴ)).trace.re := by
              have e : ((W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * (U * diagonal (fun a => (f a : ℂ)) * Uᴴ)).trace
                  = (diagonal (fun b => (r b : ℂ)) * (Wᴴ * U) * diagonal (fun a => (f a : ℂ)) * (Wᴴ * U)ᴴ).trace := by
                rw [conjTranspose_mul, conjTranspose_conjTranspose]
                have : (W * diagonal (fun b => (r b : ℂ)) * Wᴴ) * (U * diagonal (fun a => (f a : ℂ)) * Uᴴ)
                    = W * (diagonal (fun b => (r b : ℂ)) * (Wᴴ * U) * diagonal (fun a => (f a : ℂ)) * Uᴴ) := by
                  simp only [Matrix.mul_assoc]
                rw [this, Matrix.trace_mul_comm]
                simp only [Matrix.mul_assoc]
              rw [e]
              generalize Wᴴ * U = M
              have hD : (diagonal (fun b => (r b : ℂ)) * M * diagonal (fun a => (f a : ℂ)))
                  = Matrix.of (fun i j => (r i : ℂ) * M i j * (f j : ℂ)) := by
                ext i j; simp [diagonal_mul, mul_diagonal]
              rw [hD]
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
                conjTranspose_apply, Complex.re_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
              have hn : ((‖M b a‖ ^ 2 : ℝ) : ℂ) = M b a * star (M b a) := by
                rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              have : (r b : ℂ) * M b a * (f a : ℂ) * star (M b a)
                  = ((‖M b a‖ ^ 2 * (r b * f a) : ℝ) : ℂ) := by
                rw [Complex.ofReal_mul, hn]; push_cast; ring
              rw [this, Complex.ofReal_re]
            have L_ptr_trace {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
                (ω : Matrix (X × Y) (X × Y) ℂ) (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
                (ω * (A ⊗ₖ (1 : Matrix Y Y ℂ))).trace = (WildeQIT.partialTraceRight ω * A).trace ∧
                (ω * ((1 : Matrix X X ℂ) ⊗ₖ B)).trace = (WildeQIT.partialTraceLeft ω * B).trace := by
              constructor
              · simp only [Matrix.trace, Matrix.mul_apply, kronecker_apply, one_apply, Fintype.sum_prod_type,
                  WildeQIT.partialTraceRight, Matrix.of_apply, diag_apply, mul_ite, mul_one, mul_zero,
                  Finset.sum_mul]
                simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
              · simp only [Matrix.trace, Matrix.mul_apply, kronecker_apply, one_apply, Fintype.sum_prod_type,
                  WildeQIT.partialTraceLeft, Matrix.of_apply, diag_apply, ite_mul, one_mul, zero_mul,
                  mul_ite, mul_zero, Finset.sum_mul]
                have h1 : ∀ (x : X) (x_1 : Y), (∑ x_2 : X, ∑ x_3 : Y,
                    (if x_2 = x then ω (x, x_1) (x_2, x_3) * B x_3 x_1 else 0))
                    = ∑ x_3 : Y, ω (x, x_1) (x, x_3) * B x_3 x_1 := by
                  intro x x_1
                  rw [Finset.sum_comm]
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
                simp only [h1]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
            have L_ptrPSD {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
                (ω : Matrix (X × Y) (X × Y) ℂ) (hω : ω.PosSemidef) :
                (WildeQIT.partialTraceRight ω).PosSemidef ∧ (WildeQIT.partialTraceLeft ω).PosSemidef := by
              have h1 : WildeQIT.partialTraceRight ω = ∑ k, ω.submatrix (fun i => (i, k)) (fun i => (i, k)) := by
                ext i j; simp [WildeQIT.partialTraceRight, Matrix.sum_apply]
              have h2 : WildeQIT.partialTraceLeft ω = ∑ i, ω.submatrix (fun k => (i, k)) (fun k => (i, k)) := by
                ext i j; simp [WildeQIT.partialTraceLeft, Matrix.sum_apply]
              rw [h1, h2]
              exact ⟨posSemidef_sum _ fun k _ => hω.submatrix _, posSemidef_sum _ fun k _ => hω.submatrix _⟩
            have L_MI {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
                (ω : Matrix (X × Y) (X × Y) ℂ) (hω : ω.PosSemidef) :
                ∃ (W U : Matrix (X × Y) (X × Y) ℂ) (r s : X × Y → ℝ),
                  W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ b, 0 ≤ r b) ∧ (∀ a, 0 ≤ s a) ∧
                  ω = W * diagonal (fun b => (r b : ℂ)) * Wᴴ ∧
                  WildeQIT.partialTraceRight ω ⊗ₖ WildeQIT.partialTraceLeft ω
                    = U * diagonal (fun a => (s a : ℂ)) * Uᴴ ∧
                  (∀ a b, ‖(Wᴴ * U) b a‖ ^ 2 ≠ 0 → 0 < r b → 0 < s a) ∧
                  (QAlgorithms.vnEntropy (WildeQIT.partialTraceRight ω) + QAlgorithms.vnEntropy (WildeQIT.partialTraceLeft ω) - QAlgorithms.vnEntropy ω) * Real.log 2
                    = ∑ a, ∑ b, ‖(Wᴴ * U) b a‖ ^ 2 * (r b * (Real.log (r b) - Real.log (s a))) := by
              have hH := hω.1
              obtain ⟨hωA, hωB⟩ := L_ptrPSD ω hω
              have uni : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian),
                  (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 ∧
                  (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 ∧
                  A = (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun b => (hA.eigenvalues b : ℂ)) *
                    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
                intro n _ _ A hA
                refine ⟨?_, ?_, ?_⟩
                · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
                · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
                · conv_lhs => rw [hA.spectral_theorem]
                  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
                  rfl
              obtain ⟨hW1, hW2, hωW⟩ := uni ω hH
              obtain ⟨hUA1, hUA2, hAeq⟩ := uni _ hωA.1
              obtain ⟨hUB1, hUB2, hBeq⟩ := uni _ hωB.1
              set W : Matrix (X × Y) (X × Y) ℂ := (hH.eigenvectorUnitary : Matrix (X × Y) (X × Y) ℂ) with hWdef
              set r := hH.eigenvalues with hrdef
              set UA : Matrix X X ℂ := (hωA.1.eigenvectorUnitary : Matrix X X ℂ) with hUAdef
              set α := hωA.1.eigenvalues with hαdef
              set UB : Matrix Y Y ℂ := (hωB.1.eigenvectorUnitary : Matrix Y Y ℂ) with hUBdef
              set β := hωB.1.eigenvalues with hβdef
              have hr : ∀ b, 0 ≤ r b := fun b => hω.eigenvalues_nonneg b
              have hα : ∀ i, 0 ≤ α i := fun i => hωA.eigenvalues_nonneg i
              have hβ : ∀ j, 0 ≤ β j := fun j => hωB.eigenvalues_nonneg j
              have hU1 : (UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ = 1 := by
                rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA1, hUB1, one_kronecker_one]
              have hU2 : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 := by
                rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA2, hUB2, one_kronecker_one]
              have hsupp := L_supp ω hω W r hW1 hW2 hωW UA α hUA1 hUA2 hAeq UB β hUB1 hUB2 hBeq hα hβ
              have hkron : ∀ (f : X → ℂ) (g : Y → ℂ), (UA * diagonal f * UAᴴ) ⊗ₖ (UB * diagonal g * UBᴴ)
                  = (UA ⊗ₖ UB) * diagonal (fun a => f a.1 * g a.2) * (UA ⊗ₖ UB)ᴴ := by
                intro f g
                rw [conjTranspose_kronecker, mul_kronecker_mul, mul_kronecker_mul,
                  diagonal_kronecker_diagonal]
              refine ⟨W, UA ⊗ₖ UB, r, fun a => α a.1 * β a.2, hW1, hW2, hU1, hU2, hr,
                fun a => mul_nonneg (hα _) (hβ _), hωW, ?_, hsupp, ?_⟩
              · conv_lhs => rw [hAeq, hBeq]
                rw [hkron]
                congr 2
                ext a
                simp
              · -- entropy identity
                have trD : ∀ {n : Type} [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) (f : n → ℝ),
                    Vᴴ * V = 1 → (V * diagonal (fun b => (f b : ℂ)) * Vᴴ).trace.re = ∑ b, f b := by
                  intro n _ _ V f hV
                  rw [Matrix.trace_mul_cycle, hV, one_mul, trace_diagonal, Complex.re_sum]
                  simp
                have e1 : ∑ a, ∑ b, ‖(Wᴴ * (UA ⊗ₖ UB)) b a‖ ^ 2 * (r b * Real.log (r b))
                    = ∑ b, r b * Real.log (r b) := by
                  rw [L_rowsum W (UA ⊗ₖ UB) (fun b => r b * Real.log (r b)) hW1 hW2 hU1 hU2]
                  exact trD W _ hW2
                have e2 : ∑ a, ∑ b, ‖(Wᴴ * (UA ⊗ₖ UB)) b a‖ ^ 2 * (r b * Real.log (α a.1 * β a.2))
                    = ∑ a, ∑ b, ‖(Wᴴ * (UA ⊗ₖ UB)) b a‖ ^ 2 * (r b * (Real.log (α a.1) + Real.log (β a.2))) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                  by_cases hc : ‖(Wᴴ * (UA ⊗ₖ UB)) b a‖ ^ 2 = 0
                  · rw [hc]; simp
                  by_cases hrb : r b = 0
                  · rw [hrb]; simp
                  have hpos := hsupp a b hc (lt_of_le_of_ne (hr b) (Ne.symm hrb))
                  have ha1 : α a.1 ≠ 0 := by
                    intro h; rw [h, zero_mul] at hpos; exact lt_irrefl _ hpos
                  have hb1 : β a.2 ≠ 0 := by
                    intro h; rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
                  rw [Real.log_mul ha1 hb1]
                have e3 : ∑ a, ∑ b, ‖(Wᴴ * (UA ⊗ₖ UB)) b a‖ ^ 2 * (r b * (Real.log (α a.1) + Real.log (β a.2)))
                    = ∑ i, α i * Real.log (α i) + ∑ j, β j * Real.log (β j) := by
                  rw [L_trlog W (UA ⊗ₖ UB) r (fun a => Real.log (α a.1) + Real.log (β a.2)) hW1 hW2 hU1 hU2]
                  rw [← hωW]
                  have hsplit : (UA ⊗ₖ UB) * diagonal (fun a : X × Y => ((Real.log (α a.1) + Real.log (β a.2) : ℝ) : ℂ))
                      * (UA ⊗ₖ UB)ᴴ
                      = (UA * diagonal (fun i => (Real.log (α i) : ℂ)) * UAᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)
                        + (1 : Matrix X X ℂ) ⊗ₖ (UB * diagonal (fun j => (Real.log (β j) : ℂ)) * UBᴴ) := by
                    have h1 : (1 : Matrix Y Y ℂ) = UB * diagonal (fun _ => (1:ℂ)) * UBᴴ := by
                      rw [diagonal_one, mul_one, hUB1]
                    have h2 : (1 : Matrix X X ℂ) = UA * diagonal (fun _ => (1:ℂ)) * UAᴴ := by
                      rw [diagonal_one, mul_one, hUA1]
                    conv_rhs => rw [h1, h2, hkron, hkron]
                    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
                    congr 3
                    ext a
                    push_cast
                    ring
                  rw [hsplit, Matrix.mul_add, trace_add, Complex.add_re, (L_ptr_trace ω _ (1 : Matrix Y Y ℂ)).1,
                    (L_ptr_trace ω (1 : Matrix X X ℂ) _).2, hAeq, hBeq]
                  congr 1
                  · rw [show UA * diagonal (fun i => (α i : ℂ)) * UAᴴ * (UA * diagonal (fun i => (Real.log (α i) : ℂ)) * UAᴴ)
                        = UA * diagonal (fun i => ((α i * Real.log (α i) : ℝ) : ℂ)) * UAᴴ by
                      rw [show UA * diagonal (fun i => (α i : ℂ)) * UAᴴ * (UA * diagonal (fun i => (Real.log (α i) : ℂ)) * UAᴴ)
                        = UA * (diagonal (fun i => (α i : ℂ)) * (UAᴴ * UA) * diagonal (fun i => (Real.log (α i) : ℂ))) * UAᴴ by
                          simp only [Matrix.mul_assoc]]
                      rw [hUA2, Matrix.mul_one, diagonal_mul_diagonal]
                      push_cast; rfl]
                    exact trD UA _ hUA2
                  · rw [show UB * diagonal (fun i => (β i : ℂ)) * UBᴴ * (UB * diagonal (fun i => (Real.log (β i) : ℂ)) * UBᴴ)
                        = UB * diagonal (fun i => ((β i * Real.log (β i) : ℝ) : ℂ)) * UBᴴ by
                      rw [show UB * diagonal (fun i => (β i : ℂ)) * UBᴴ * (UB * diagonal (fun i => (Real.log (β i) : ℂ)) * UBᴴ)
                        = UB * (diagonal (fun i => (β i : ℂ)) * (UBᴴ * UB) * diagonal (fun i => (Real.log (β i) : ℂ))) * UBᴴ by
                          simp only [Matrix.mul_assoc]]
                      rw [hUB2, Matrix.mul_one, diagonal_mul_diagonal]
                      push_cast; rfl]
                    exact trD UB _ hUB2
                have hsum : ∑ a, ∑ b, ‖(Wᴴ * (UA ⊗ₖ UB)) b a‖ ^ 2 * (r b * (Real.log (r b) - Real.log (α a.1 * β a.2)))
                    = ∑ a, ∑ b, ‖(Wᴴ * (UA ⊗ₖ UB)) b a‖ ^ 2 * (r b * Real.log (r b))
                      - ∑ a, ∑ b, ‖(Wᴴ * (UA ⊗ₖ UB)) b a‖ ^ 2 * (r b * Real.log (α a.1 * β a.2)) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  ring
                rw [hsum, e1, e2, e3]
                rw [sub_mul, add_mul, L_ent _ hωA.1, L_ent _ hωB.1, L_ent _ hH]
                ring

            have L_psd {n m ι : Type} [Fintype n] [Fintype m] [Fintype ι] [DecidableEq n]
                (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
                (∑ i, K i * ρ * (K i)ᴴ).PosSemidef := by
              classical
              exact posSemidef_sum _ fun i _ => hρ.mul_mul_conjTranspose_same (K i)
            have L_psd_ptr {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
                (ω : Matrix (X × Y) (X × Y) ℂ) (hω : ω.PosSemidef) :
                (WildeQIT.partialTraceRight ω ⊗ₖ WildeQIT.partialTraceLeft ω).PosSemidef := by
              have h1 : WildeQIT.partialTraceRight ω = ∑ k, ω.submatrix (fun i => (i, k)) (fun i => (i, k)) := by
                ext i j; simp [WildeQIT.partialTraceRight, Matrix.sum_apply]
              have h2 : WildeQIT.partialTraceLeft ω = ∑ i, ω.submatrix (fun k => (i, k)) (fun k => (i, k)) := by
                ext i j; simp [WildeQIT.partialTraceLeft, Matrix.sum_apply]
              rw [h1, h2]
              exact PosSemidef.kronecker (posSemidef_sum _ fun k _ => hω.submatrix _)
                (posSemidef_sum _ fun k _ => hω.submatrix _)
            have DPI : ∀ {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
                [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
                (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.PosSemidef) (Φ : WildeQIT.QChannel (a × b) (a' × b')),
                Φ.apply (WildeQIT.partialTraceRight ρ ⊗ₖ WildeQIT.partialTraceLeft ρ)
                  = WildeQIT.partialTraceRight (Φ.apply ρ) ⊗ₖ WildeQIT.partialTraceLeft (Φ.apply ρ) →
                QAlgorithms.vnEntropy (WildeQIT.partialTraceRight (Φ.apply ρ)) +
                  QAlgorithms.vnEntropy (WildeQIT.partialTraceLeft (Φ.apply ρ)) - QAlgorithms.vnEntropy (Φ.apply ρ) ≤
                QAlgorithms.vnEntropy (WildeQIT.partialTraceRight ρ) +
                  QAlgorithms.vnEntropy (WildeQIT.partialTraceLeft ρ) - QAlgorithms.vnEntropy ρ := by
              intro a b a' b' _ _ _ _ _ _ _ _ ρ hρ Φ hcond
              have hρ' : ((Φ.apply ρ)).PosSemidef := L_psd Φ.K ρ hρ
              obtain ⟨W, U, r, s, hW1, hW2, hU1, hU2, hr, hs, hρW, hσU, hsupp, hI⟩ := L_MI ρ hρ
              obtain ⟨W', U', r', s', hW1', hW2', hU1', hU2', hr', hs', hρW', hσU', hsupp', hI'⟩ :=
                L_MI (Φ.apply ρ) hρ'
              set σ := WildeQIT.partialTraceRight ρ ⊗ₖ WildeQIT.partialTraceLeft ρ with hσ
              have hσpsd : σ.PosSemidef := L_psd_ptr ρ hρ
              have htr : (W' * diagonal (fun b => (r' b : ℂ)) * W'ᴴ).trace.re
                  = (W * diagonal (fun b => (r b : ℂ)) * Wᴴ).trace.re := by
                rw [← hρW, ← hρW']
                show (∑ i, Φ.K i * ρ * (Φ.K i)ᴴ).trace.re = _
                rw [Matrix.trace_sum]
                simp_rw [Matrix.trace_mul_cycle (Φ.K _) ρ, ← Matrix.trace_sum, ← Finset.sum_mul, Φ.complete,
                  one_mul]
              have key : ∀ u ∈ Set.Ioo (0:ℝ) 1,
                  (∑ a, ∑ b, ‖(W'ᴴ * U') b a‖ ^ 2 * (r' b * (r' b - s' a) / ((1 - u) * r' b + u * s' a)))
                  ≤ ∑ a, ∑ b, ‖(Wᴴ * U) b a‖ ^ 2 * (r b * (r b - s a) / ((1 - u) * r b + u * s a)) := by
                intro u hu
                obtain ⟨Y, hY⟩ := L_Jattain W' U' r' s' hW1' hW2' hU1' hU2' hr' hs' u hu.1 hu.2
                have h1 := L_KS Φ.K Φ.complete ρ σ hρ hσpsd u hu.1.le hu.2.le Y
                have h2 := L_Jbound W U r s hW1 hW2 hU1 hU2 hr hs u hu.1 hu.2 (∑ i, (Φ.K i)ᴴ * Y * Φ.K i)
                have hΦρ : (∑ i, Φ.K i * ρ * (Φ.K i)ᴴ) = W' * diagonal (fun b => (r' b : ℂ)) * W'ᴴ := hρW'
                have hΦσ : (∑ i, Φ.K i * σ * (Φ.K i)ᴴ) = U' * diagonal (fun a => (s' a : ℂ)) * U'ᴴ := by
                  rw [← hσU', ← hcond]; rfl
                rw [hΦρ, hΦσ, hY] at h1
                rw [← hρW, ← hσU] at h2
                have hQ : ∑ a, ∑ b, ‖(W'ᴴ * U') b a‖ ^ 2 * r' b ^ 2 / ((1 - u) * r' b + u * s' a)
                    ≤ ∑ a, ∑ b, ‖(Wᴴ * U) b a‖ ^ 2 * r b ^ 2 / ((1 - u) * r b + u * s a) := h1.trans h2
                have e : ∀ {n : Type} [Fintype n] (c : n → n → ℝ) (r s : n → ℝ), (∀ b, 0 ≤ r b) → (∀ a, 0 ≤ s a) →
                    ∑ a, ∑ b, c a b * (r b * (r b - s a) / ((1 - u) * r b + u * s a))
                    = (∑ a, ∑ b, c a b * r b ^ 2 / ((1 - u) * r b + u * s a)
                        - ∑ a, ∑ b, c a b * r b) / u := by
                  intro n _ c r s hr hs
                  rw [← Finset.sum_sub_distrib, Finset.sum_div]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← Finset.sum_sub_distrib, Finset.sum_div]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  have hu0 := hu.1
                  have hu1 := hu.2
                  by_cases hl : (1 - u) * r b + u * s a = 0
                  · have h1 : 0 ≤ (1 - u) * r b := mul_nonneg (by linarith) (hr b)
                    have h2 : 0 ≤ u * s a := mul_nonneg hu0.le (hs a)
                    have hr0 : (1 - u) * r b = 0 := by linarith
                    have hrb : r b = 0 := by
                      rcases mul_eq_zero.mp hr0 with h | h
                      · linarith
                      · exact h
                    rw [hrb]; simp
                  · have hinv : ((1 - u) * r b + u * s a) * ((1 - u) * r b + u * s a)⁻¹ = 1 :=
                      mul_inv_cancel₀ hl
                    rw [eq_div_iff hu0.ne', div_eq_mul_inv, div_eq_mul_inv]
                    linear_combination (-(c a b * r b)) * hinv
                rw [e _ r' s' hr' hs', e _ r s hr hs]
                apply div_le_div_of_nonneg_right _ hu.1.le
                rw [L_rowsum W' U' r' hW1' hW2' hU1' hU2', L_rowsum W U r hW1 hW2 hU1 hU2, htr]
                linarith
              have hI1 := L_integral (fun a b => ‖(Wᴴ * U) b a‖ ^ 2) r s (fun _ _ => sq_nonneg _) hr hs hsupp
              have hI2 := L_integral (fun a b => ‖(W'ᴴ * U') b a‖ ^ 2) r' s' (fun _ _ => sq_nonneg _) hr' hs'
                hsupp'
              have hle := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hI2.1 hI1.1 key
              rw [hI1.2, hI2.2, ← hI, ← hI'] at hle
              exact le_of_mul_le_mul_right hle (Real.log_pos one_lt_two)

            have E0 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y Y ℂ) (hA : A.IsHermitian)
                (f : ℝ → ℝ), (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
              intro Y _ _ A hA f
              rw [hA.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc]
              rw [Unitary.star_mul_self_of_mem (SetLike.coe_mem _), one_mul, trace_diagonal]
              rfl
            have R : ∀ {Y Z : Type} [Fintype Y] [Fintype Z] (l : Y → ℝ) (u : Z → ℝ) (g : ℝ → ℝ),
                g 0 = 0 → (∀ n : ℕ, 1 ≤ n → ∑ i, l i ^ n = ∑ z, u z ^ n) →
                ∑ i, g (l i) = ∑ z, g (u z) := by
              intro Y Z _ _ l u g hg h
              classical
              set S : Finset ℝ := Finset.univ.image l ∪ Finset.univ.image u ∪ {0}
              set q := Lagrange.interpolate S id g
              have hq : ∀ s ∈ S, g s = q.eval s := fun s hs =>
                (Lagrange.eval_interpolate_at_node (v := id) (r := g) (Set.injOn_id _) hs).symm
              have hl : ∀ i, g (l i) = q.eval (l i) := fun i => hq _ (by simp [S])
              have hu : ∀ z, g (u z) = q.eval (u z) := fun z => hq _ (by simp [S])
              have h0 : q.coeff 0 = 0 := by
                rw [Polynomial.coeff_zero_eq_eval_zero, ← hq 0 (by simp [S]), hg]
              simp_rw [hl, hu, Polynomial.eval_eq_sum_range]
              rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Z))]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              rcases Nat.eq_zero_or_pos n with hn | hn
              · subst hn; simp [h0]
              · rw [h n hn]
            have Lpow : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y Y ℂ) (hA : A.IsHermitian)
                (n : ℕ), (A ^ n).trace = ∑ i, (((hA.eigenvalues i) ^ n : ℝ) : ℂ) := by
              intro Y _ _ A hA n
              rw [← E0 A hA (fun x => x ^ n), cfc_pow_id (R := ℝ) A n (isHermitian_iff_isSelfAdjoint.mp hA)]
            have Lsum1 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y Y ℂ) (hA : A.IsHermitian),
                ∑ i, hA.eigenvalues i = A.trace.re := by
              intro Y _ _ A hA
              have := E0 A hA id
              rw [cfc_id ℝ A (isHermitian_iff_isSelfAdjoint.mp hA)] at this
              rw [this]; simp
            have Lvn : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y Y ℂ) (hA : A.IsHermitian),
                QAlgorithms.vnEntropy A = -∑ i, hA.eigenvalues i * Real.logb 2 (hA.eigenvalues i) := by
              intro Y _ _ A hA
              unfold QAlgorithms.vnEntropy
              rw [E0 A hA]; simp
            have G : ∀ s t : ℝ, s * t * Real.logb 2 (s * t)
                = s * (t * Real.logb 2 t) + t * (s * Real.logb 2 s) := by
              intro s t
              rcases eq_or_ne s 0 with hs | hs
              · simp [hs]
              rcases eq_or_ne t 0 with ht | ht
              · simp [ht]
              rw [Real.logb_mul hs ht]; ring
            -- entropy of a block diagonal state
            have ENT : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : X → Matrix n n ℂ)
                (hM : ∀ x, (M x).IsHermitian) (hM1 : ∀ x, (M x).trace = 1),
                QAlgorithms.vnEntropy (blockDiagonal (fun x => ((p.prob x : ℝ) : ℂ) • M x))
                  = ∑ x, p.prob x * QAlgorithms.vnEntropy (M x)
                    - ∑ x, p.prob x * Real.logb 2 (p.prob x) := by
              intro n _ _ M hM hM1
              set A := blockDiagonal (fun x => ((p.prob x : ℝ) : ℂ) • M x) with hAdef
              have hA : A.IsHermitian := by
                rw [hAdef]; unfold Matrix.IsHermitian; rw [blockDiagonal_conjTranspose]; congr 1; funext x
                rw [conjTranspose_smul, (hM x).eq]; simp
              rw [Lvn A hA]
              have hR := R hA.eigenvalues (fun ix : n × X => p.prob ix.2 * (hM ix.2).eigenvalues ix.1)
                (fun x => x * Real.logb 2 x) (by simp) (by
                  intro k hk
                  have h1 := Lpow A hA k
                  have h2 : (A ^ k).trace = ∑ x, ((p.prob x : ℂ) ^ k) * ∑ i, (((hM x).eigenvalues i ^ k : ℝ) : ℂ) := by
                    rw [hAdef, ← blockDiagonal_pow, trace_blockDiagonal]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Pi.pow_apply, smul_pow, trace_smul, Lpow (M x) (hM x) k, smul_eq_mul]
                  have : ((∑ i, hA.eigenvalues i ^ k : ℝ) : ℂ)
                      = ((∑ z : n × X, (p.prob z.2 * (hM z.2).eigenvalues z.1) ^ k : ℝ) : ℂ) := by
                    rw [Complex.ofReal_sum, ← h1, h2, Complex.ofReal_sum, Fintype.sum_prod_type, Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    push_cast; ring
                  exact_mod_cast this)
              rw [hR, Fintype.sum_prod_type, Finset.sum_comm]
              simp only [G]
              have hv : ∀ x, QAlgorithms.vnEntropy (M x)
                  = -∑ i, (hM x).eigenvalues i * Real.logb 2 ((hM x).eigenvalues i) := fun x => Lvn (M x) (hM x)
              have hs : ∀ x, ∑ i, (hM x).eigenvalues i = 1 := fun x => by rw [Lsum1 _ (hM x), hM1]; simp
              simp only [hv, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs]
              simp only [mul_neg, Finset.sum_neg_distrib, one_mul]
              ring
            obtain ⟨D, hD⟩ := hN
            have Lin : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (C : QChannel m n)
                {ι : Type} [Fintype ι] (c : ι → ℂ) (M : ι → Matrix m m ℂ),
                C.apply (∑ x, c x • M x) = ∑ x, c x • C.apply (M x) := by
              intro m n _ _ _ C ι _ c M
              simp only [QChannel.apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
                Finset.smul_sum]
              exact Finset.sum_comm
            have Lsmul : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (C : QChannel m n)
                (c : ℂ) (M : Matrix m m ℂ), C.apply (c • M) = c • C.apply M := by
              intro m n _ _ _ C c M
              simp only [QChannel.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
            have Ltr : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (C : QChannel m n)
                (M : Matrix m m ℂ), (C.apply M).trace = M.trace := by
              intro m n _ _ _ C M
              simp only [QChannel.apply]
              rw [Matrix.trace_sum]
              simp_rw [Matrix.trace_mul_cycle (C.K _) M, ← Matrix.trace_sum, ← Finset.sum_mul, C.complete,
                one_mul]
            obtain ⟨σ, hσ⟩ : ∃ σ : X → Matrix b b ℂ, σ = fun x => N.apply (ρ x) := ⟨_, rfl⟩
            have hσx : ∀ x, N.apply (ρ x) = σ x := fun x => by rw [hσ]
            have hσpsd : ∀ x, (σ x).PosSemidef := fun x => by rw [← hσx]; exact L_psd N.K (ρ x) (hρ x).1
            have hσtr : ∀ x, (σ x).trace = 1 := fun x => by rw [← hσx, Ltr, (hρ x).2]
            have hτpsd : ∀ x, (D.apply (σ x)).PosSemidef := fun x => L_psd D.K (σ x) (hσpsd x)
            have hτtr : ∀ x, (D.apply (σ x)).trace = 1 := fun x => by rw [Ltr, hσtr]
            have hρbar : IsDensityOperator (∑ x, ((p.prob x : ℝ) : ℂ) • ρ x) := by
              constructor
              · exact posSemidef_sum _ fun x _ => (hρ x).1.smul (Complex.zero_le_real.mpr (p.nonneg x))
              · rw [trace_sum]
                simp only [trace_smul, (hρ _).2, smul_eq_mul, mul_one]
                rw [← Complex.ofReal_sum, p.sum_eq_one]; simp
            have hτ : ∀ x, WildeQIT.Degradable.complementaryApply N (ρ x) = D.apply (σ x) := fun x => by
              rw [hD _ (hρ x), hσx]
            rw [hD _ hρbar, Lin N]
            simp only [hτ, hσx]
            -- block diagonal machinery
            have BDsum : ∀ {m n : Type} {ι : Type} [Fintype ι] (F : ι → X → Matrix m n ℂ),
                blockDiagonal (fun x => ∑ j, F j x) = ∑ j, blockDiagonal (F j) := by
              intro m n ι _ F
              ext ⟨i, x⟩ ⟨k, y⟩
              simp only [blockDiagonal_apply, Matrix.sum_apply]
              split_ifs <;> simp
            have Φcomplete : ∑ j, (blockDiagonal (fun _ : X => D.K j))ᴴ * blockDiagonal (fun _ : X => D.K j)
                = (1 : Matrix (b × X) (b × X) ℂ) := by
              simp only [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
              rw [← BDsum (fun j (_ : X) => (D.K j)ᴴ * D.K j), D.complete]
              exact blockDiagonal_one
            let Φ : QChannel (b × X) (N.ι × X) :=
              { ι := D.ι, K := fun j => blockDiagonal (fun _ : X => D.K j), complete := Φcomplete }
            have PhiBD : ∀ M : X → Matrix b b ℂ,
                Φ.apply (blockDiagonal M) = blockDiagonal (fun x => D.apply (M x)) := by
              intro M
              show ∑ j, blockDiagonal (fun _ : X => D.K j) * blockDiagonal M
                * (blockDiagonal (fun _ : X => D.K j))ᴴ = _
              simp only [blockDiagonal_conjTranspose, ← blockDiagonal_mul, QChannel.apply]
              rw [BDsum (fun j x => D.K j * M x * (D.K j)ᴴ)]
            have PT : ∀ {m : Type} [Fintype m] (c : X → ℂ) (M : X → Matrix m m ℂ),
                WildeQIT.partialTraceRight (blockDiagonal (fun x => c x • M x)) = ∑ x, c x • M x ∧
                WildeQIT.partialTraceLeft (blockDiagonal (fun x => c x • M x))
                  = diagonal (fun x => c x * (M x).trace) := by
              intro m _ c M
              constructor
              · ext i j
                simp [WildeQIT.partialTraceRight, blockDiagonal_apply, Matrix.sum_apply]
              · ext x y
                simp only [WildeQIT.partialTraceLeft, blockDiagonal_apply, Matrix.of_apply, diagonal_apply,
                  Matrix.trace, Matrix.diag, Finset.mul_sum]
                split_ifs with h
                · subst h; simp
                · simp
            have KD : ∀ {m : Type} (A : Matrix m m ℂ) (d : X → ℂ),
                A ⊗ₖ diagonal d = blockDiagonal (fun x => d x • A) := by
              intro m A d
              ext ⟨i, x⟩ ⟨j, y⟩
              simp only [kronecker_apply, diagonal_apply, blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul]
              split_ifs with h
              · subst h; ring
              · simp
            obtain ⟨ω, hω⟩ : ∃ ω : Matrix (b × X) (b × X) ℂ,
                ω = blockDiagonal (fun x => ((p.prob x : ℝ) : ℂ) • σ x) := ⟨_, rfl⟩
            have hωpsd : ω.PosSemidef := by
              have e : ω = ∑ y, (((p.prob y : ℝ) : ℂ) • σ y) ⊗ₖ diagonal (Pi.single y (1 : ℂ)) := by
                simp only [KD]
                rw [← BDsum, hω]
                congr 1; funext x
                simp [Pi.single_apply]
              rw [e]
              refine posSemidef_sum _ fun y _ => PosSemidef.kronecker
                ((hσpsd y).smul (Complex.zero_le_real.mpr (p.nonneg y))) ?_
              rw [posSemidef_diagonal_iff]
              intro x; by_cases h : x = y
              · subst h; simp
              · simp [Pi.single_apply, h]
            have hΦω : Φ.apply ω = blockDiagonal (fun x => ((p.prob x : ℝ) : ℂ) • D.apply (σ x)) := by
              rw [hω, PhiBD]; congr 1; funext x; rw [Lsmul]
            obtain ⟨h1, h2⟩ := PT (fun x => ((p.prob x : ℝ) : ℂ)) σ
            obtain ⟨h3, h4⟩ := PT (fun x => ((p.prob x : ℝ) : ℂ)) (fun x => D.apply (σ x))
            have hcond : Φ.apply (WildeQIT.partialTraceRight ω ⊗ₖ WildeQIT.partialTraceLeft ω)
                = WildeQIT.partialTraceRight (Φ.apply ω) ⊗ₖ WildeQIT.partialTraceLeft (Φ.apply ω) := by
              rw [hΦω, hω, h1, h2, h3, h4]
              simp only [hσtr, hτtr, mul_one]
              rw [KD, KD, PhiBD]
              congr 1; funext x; rw [Lsmul, Lin]
            have key := DPI ω hωpsd Φ hcond
            rw [hΦω, hω, h1, h2, h3, h4] at key
            simp only [hσtr, hτtr, mul_one] at key
            rw [ENT σ (fun x => (hσpsd x).1) hσtr, ENT _ (fun x => (hτpsd x).1) hτtr, ← Lin D] at key
            simp only [mul_sub, Finset.sum_sub_distrib]
            linarith
