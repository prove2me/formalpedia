-- Prove2me | Definitions.hex_49.hex_bc.Def_QED_M054
-- name    : QED_M054
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:47:36.426501+00:00
-- url     : https://prove2.me/theorems/49bc3c00-465d-599a-a079-c63e26bfc7a5
-- title:
--   QED-M054 statement definitions
-- statement:
--   Definitions for the QED problem QED-M054, ending with the proposition `Claim`.
--
--   Let f_k(x,y)=(x+y+k sin(2 pi x), y+k sin(2 pi x)) on T^2=R^2/Z^2 (Slijepcevic's normalization; Chirikov's K equals 2 pi k), and h_m(f_k) the metric entropy w.r.t. area. Known: log(2 pi k+4)-2^{430} <= h_m(f_k) <= log(2 pi k+4) for k>=exp(2^{50000}) (Slijepcevic 2026). Claim: for every real k>=10^6, h_m(f_k)>0; formally (equivalent by Pesin's formula and Oseledets), the set of p in [0,1]^2 with lambda^+(p)=limsup (1/n) log ||Df_k^n(p)|| > 0 has positive Lebesgue measure. Prove or disprove (a disproof gives some k>=10^6 with zero entropy, refuting Sinai's conjecture). Further questions (not part of the formal claim): prove h_m(f_k)>0 for at least one explicit k<=100.
-- source:
--   QED open problem QED-M054, https://floration.github.io/QED/#QED-M054

import Mathlib
/-! QED-M054: Positive metric entropy of the Chirikov standard map at an explicit moderate parameter
Sinai conjectured that the standard map has positive metric entropy for every parameter k > 0.
Slijepčević (2026) proved it for k ≥ exp(2^50000). The target is a physically meaningful range:
positive entropy for every k ≥ 10^6.
Informal statement: Let f_k(x,y) = (x + y + k sin(2πx), y + k sin(2πx)) on T² = ℝ²/ℤ² (Chirikov's K
equals 2πk) and h_m(f_k) its metric entropy with respect to area. Prove h_m(f_k) > 0 for all k ≥ 10^6.
(The original "or for at least one explicit k ≤ 100" fallback is not formalized; "explicit" is not a
mathematical property.)
Formalization notes: By Pesin's entropy formula (f_k is a real-analytic area-preserving
diffeomorphism), h_m(f_k) = ∫ λ⁺ dm, so h_m(f_k) > 0 iff the top Lyapunov exponent
λ⁺(p) = limsup (1/n) log ‖D f_k^n(p)‖ is positive on a set of positive area. Claim states exactly this
equivalent form. We work with the lift F_k on ℝ² (its derivative depends only on x mod 1), the
Jacobian cocycle `jac k n p = DF(F^{n-1} p) ⋯ DF(p)`, and the entrywise ℓ¹ matrix norm (all norms
give the same exponent). "λ⁺(p) > 0" is encoded as: ∃ λ > 0 with ‖jac k n p‖ ≥ e^{λn} for
infinitely many n. Area is Lebesgue measure on [0,1]².
Proving `Claim` = positive entropy for all k ≥ 10^6. Proving `¬Claim` = some k ≥ 10^6 has zero
metric entropy (a.e. zero Lyapunov exponent), which would refute Sinai's conjecture.
-/
namespace OpenProblems.QEDM054

/-- The lifted standard map on ℝ² (Slijepčević's normalization). -/
noncomputable def F (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2 + k * Real.sin (2 * Real.pi * p.1), p.2 + k * Real.sin (2 * Real.pi * p.1))

/-- Derivative matrix of `F k` at `p`. -/
noncomputable def DF (k : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + 2 * Real.pi * k * Real.cos (2 * Real.pi * p.1), 1;
     2 * Real.pi * k * Real.cos (2 * Real.pi * p.1), 1]

/-- Jacobian of the n-th iterate: `DF(F^{n-1} p) * ... * DF(p)`. -/
noncomputable def jac (k : ℝ) : ℕ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | n + 1, p => DF k ((F k)^[n] p) * jac k n p

/-- Entrywise ℓ¹ norm of a 2×2 matrix. -/
def entryNorm (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, |M i j|

def Claim : Prop :=
  ∀ k : ℝ, (10 : ℝ) ^ 6 ≤ k →
    0 < MeasureTheory.volume
      {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
        ∃ lam : ℝ, 0 < lam ∧
          ∃ᶠ n : ℕ in Filter.atTop, Real.exp (lam * (n : ℝ)) ≤ entryNorm (jac k n p)}

end OpenProblems.QEDM054


