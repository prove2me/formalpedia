-- Prove2me | Definitions.hex_93.hex_f3.Def_RNotesQseries_Pending_Chapter17_Hirschhorn_Combination
-- name    : RNotesQseries_Pending_Chapter17_Hirschhorn_Combination
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:56:49.779608+00:00
-- url     : https://prove2.me/theorems/93f31ced-beb6-52c3-8109-9aa5fd20a809
-- title:
--   q-series library module Pending.Chapter17_Hirschhorn_Combination (rnote support copy)
-- statement:
--   Support module `Pending.Chapter17_Hirschhorn_Combination` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 1 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter17_Hirschhorn_Combination of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Hirschhorn §3.5 mod-11 — the polynomial identity (algebraic core)

The verified certificate (see `scripts/hirschhorn_mod11_solve.py`):
over `ℤ/11`, with `a,b,c,d,e := J₀,J₁,J₃,J₆,J₁₀`,

  `P = M₃·R₃ + M₆·R₆ + M₈·R₈ + M₉·R₉ + M₁₀·R₁₀`

where `P` is the residue-6 part of `(J₀+J₁+J₃+J₆+J₁₀)⁷` (Hirschhorn eq 3.5.3),
`R_r` is the residue-`r` part of `(…)⁴` (eqs 3.5.6–3.5.10), and `M_r` are the
degree-3 multipliers.  This is Hirschhorn's "left as an exercise" (3.5.11–13);
`a = 7, b = 5, c = 7` exist, here realised by explicit multipliers `M_r`.

Since `ring` does not reduce coefficients modulo 11, we prove the identity by
the exact **integer** factorisation `(Σ M_r R_r) − P = 11·Q` (which `ring`
discharges over `ℤ`), then kill `11·Q` using `CharP R 11`.  `Q` is computed by
`scripts/hirschhorn_mod11_solve.py` / `_compute`. -/

namespace RNotesQseries
namespace Pending
namespace HirschhornComb

/-! Elaboration note.  A literal exponent `x ^ 5` gets its type `ℕ` only from the
`Monoid.Pow` default instance, which Lean applies one pending problem at a time, re-trying every
other pending instance problem after each step.  On a statement with ~150 literal powers this is
quadratic and costs seconds of typeclass inference before the proof starts.  The local rule below
ascribes `ℕ` to literal exponents up front; it produces exactly the same terms (`ℕ` exponents,
`Monoid.Pow`), only faster. -/

/-- **Hirschhorn's combination identity**, over any commutative ring of
characteristic 11.  `P = Σ_r M_r · R_r`, with `a,b,c,d,e = J₀,J₁,J₃,J₆,J₁₀`. -/
theorem hirschhorn_P_eq_combination
    {R : Type*} [CommRing R] [CharP R 11] (a b c d e : R) :
    (7*a^ (6 : ℕ)*d + 10*a^ (5 : ℕ)*c^ (2 : ℕ) + a^ (4 : ℕ)*b*d*e + 8*a^ (3 : ℕ)*d^ (3 : ℕ)*e + 2*a^ (3 : ℕ)*b*c^ (2 : ℕ)*e + 8*a^ (3 : ℕ)*b^ (3 : ℕ)*c
      + 10*a^ (2 : ℕ)*e^ (5 : ℕ) + 2*a^ (2 : ℕ)*c*d*e^ (3 : ℕ) + 3*a^ (2 : ℕ)*c^ (2 : ℕ)*d^ (2 : ℕ)*e + 3*a^ (2 : ℕ)*b^ (2 : ℕ)*d*e^ (2 : ℕ) + 3*a^ (2 : ℕ)*b^ (2 : ℕ)*c*d^ (2 : ℕ)
      + 8*a*c^ (3 : ℕ)*e^ (3 : ℕ) + a*c^ (4 : ℕ)*d*e + 2*a*b*d^ (3 : ℕ)*e^ (2 : ℕ) + a*b*c*d^ (4 : ℕ) + 3*a*b^ (2 : ℕ)*c^ (2 : ℕ)*e^ (2 : ℕ)
      + 2*a*b^ (2 : ℕ)*c^ (3 : ℕ)*d + a*b^ (4 : ℕ)*c*e + 7*a*b^ (6 : ℕ) + 10*d^ (5 : ℕ)*e^ (2 : ℕ) + 7*c*d^ (6 : ℕ) + 7*c^ (6 : ℕ)*e + 7*b*e^ (6 : ℕ)
      + b*c*d*e^ (4 : ℕ) + 3*b*c^ (2 : ℕ)*d^ (2 : ℕ)*e^ (2 : ℕ) + 8*b*c^ (3 : ℕ)*d^ (3 : ℕ) + 10*b^ (2 : ℕ)*c^ (5 : ℕ) + 8*b^ (3 : ℕ)*d*e^ (3 : ℕ)
      + 2*b^ (3 : ℕ)*c*d^ (2 : ℕ)*e + 10*b^ (5 : ℕ)*d^ (2 : ℕ))
    =
    (10*b*c*e + 10*b^ (3 : ℕ) + 4*a^ (2 : ℕ)*c) * (4*a^ (3 : ℕ)*c + 2*a*b*c*e + 4*a*b^ (3 : ℕ) + 4*d*e^ (3 : ℕ) + c*d^ (2 : ℕ)*e + 6*b^ (2 : ℕ)*d^ (2 : ℕ))
    + (4*d^ (2 : ℕ)*e + 10*a*b*e + 10*a^ (3 : ℕ)) * (4*a^ (3 : ℕ)*d + 6*a^ (2 : ℕ)*c^ (2 : ℕ) + 2*a*b*d*e + 4*d^ (3 : ℕ)*e + b*c^ (2 : ℕ)*e + 4*b^ (3 : ℕ)*c)
    + (10*c^ (3 : ℕ) + 4*a*e^ (2 : ℕ) + 10*a*c*d) * (4*a*e^ (3 : ℕ) + 2*a*c*d*e + a*b^ (2 : ℕ)*d + 4*c^ (3 : ℕ)*e + 4*b*d^ (3 : ℕ) + 6*b^ (2 : ℕ)*c^ (2 : ℕ))
    + (10*e^ (3 : ℕ) + 10*c*d*e + 4*b^ (2 : ℕ)*d) * (6*a^ (2 : ℕ)*e^ (2 : ℕ) + a^ (2 : ℕ)*c*d + 4*a*c^ (3 : ℕ) + 4*b*e^ (3 : ℕ) + 2*b*c*d*e + 4*b^ (3 : ℕ)*d)
    + (10*d^ (3 : ℕ) + 4*b*c^ (2 : ℕ) + 10*a*b*d) * (4*a^ (3 : ℕ)*e + a*b*e^ (2 : ℕ) + 2*a*b*c*d + 6*d^ (2 : ℕ)*e^ (2 : ℕ) + 4*c*d^ (3 : ℕ) + 4*b*c^ (3 : ℕ)) := by
  have h11 : (11 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 11
  -- Certificate: `(Σ M_r R_r) − P = 11 · Q` exactly over `ℤ`, and `11 = 0` in `R`.
  linear_combination (-(6*d^ (5 : ℕ)*e^ (2 : ℕ) + 3*c*d^ (6 : ℕ) + 3*c^ (6 : ℕ)*e + 3*b*e^ (6 : ℕ) + 9*b*c*d*e^ (4 : ℕ) + 5*b*c^ (2 : ℕ)*d^ (2 : ℕ)*e^ (2 : ℕ)
          + 8*b*c^ (3 : ℕ)*d^ (3 : ℕ) + 6*b^ (2 : ℕ)*c^ (5 : ℕ) + 8*b^ (3 : ℕ)*d*e^ (3 : ℕ) + 12*b^ (3 : ℕ)*c*d^ (2 : ℕ)*e + 6*b^ (5 : ℕ)*d^ (2 : ℕ) + 8*a*c^ (3 : ℕ)*e^ (3 : ℕ)
          + 9*a*c^ (4 : ℕ)*d*e + 12*a*b*d^ (3 : ℕ)*e^ (2 : ℕ) + 9*a*b*c*d^ (4 : ℕ) + 5*a*b^ (2 : ℕ)*c^ (2 : ℕ)*e^ (2 : ℕ) + 12*a*b^ (2 : ℕ)*c^ (3 : ℕ)*d
          + 9*a*b^ (4 : ℕ)*c*e + 3*a*b^ (6 : ℕ) + 6*a^ (2 : ℕ)*e^ (5 : ℕ) + 12*a^ (2 : ℕ)*c*d*e^ (3 : ℕ) + 5*a^ (2 : ℕ)*c^ (2 : ℕ)*d^ (2 : ℕ)*e
          + 5*a^ (2 : ℕ)*b^ (2 : ℕ)*d*e^ (2 : ℕ) + 5*a^ (2 : ℕ)*b^ (2 : ℕ)*c*d^ (2 : ℕ) + 8*a^ (3 : ℕ)*d^ (3 : ℕ)*e + 12*a^ (3 : ℕ)*b*c^ (2 : ℕ)*e + 8*a^ (3 : ℕ)*b^ (3 : ℕ)*c
          + 9*a^ (4 : ℕ)*b*d*e + 6*a^ (5 : ℕ)*c^ (2 : ℕ) + 3*a^ (6 : ℕ)*d)) * h11

end HirschhornComb
end Pending
end RNotesQseries


