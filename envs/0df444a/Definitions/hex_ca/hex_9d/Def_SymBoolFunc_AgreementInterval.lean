-- Prove2me | Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
-- name    : SymBoolFunc_AgreementInterval
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:25:52.740111+00:00
-- url     : https://prove2.me/theorems/ca9d67a0-e49f-5eed-87f3-7d7822932a35
-- title:
--   Working blocks (W) and defect (D): $t$, $u=n-2t$, defect $\mathfrak e$, and parameters $w$, $S$, $\kappa$
-- statement:
--   Notions of Section 4.7 (*The agreement interval*), for a standing datum with central data $(y,P)$.
--
--   - **`WorkingBlock C`**: an integer $t$ with $2t<n$ satisfying hypothesis (W):
--   $$y_k=Z_k\quad\text{for all }t<k<n-t,\qquad\text{and}\qquad u-1\ge u_0,\quad u=n-2t .$$
--   So $y=Z$ on $I=\{t+1,\ldots,n-t-1\}$.
--   - **`WorkingBlock.u`** $=u=n-2t$ (eq. (4.14)).
--   - **`HasDefect`**: hypothesis (D), $y_t\ne Z_t$.
--   - **`e`** $=\mathfrak e=Z_t-y_t$, the defect.
--   - **`w`** $=u/u_0$, **`bigS`** $=S=u^2/n$, **`kappa`** $=\kappa=u/n$ (eq. (4.15)).
--
--   The first defect $t$ always satisfies (W), and also (D) when $y\neq Z$ somewhere. Sections 5–8 are stated for a general working block, and the long-agreement case of Section 10.2 uses a shorter one. The parameters $w,S,\kappa$ measure the agreement length and set the filter scale, the defect angle range $\alpha_t\approx2\kappa$ and the gains of the endpoint comparison.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.7, hypotheses (W), (D) and eqs. (4.14)–(4.15). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AgreementInterval.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

/-- A working block: an integer `0 ≤ t < n/2` such that `y = Z` on
`I = {t+1, …, n-t-1}` and `u - 1 ≥ u₀`, where `u = n - 2t` (hypothesis (W)). -/
structure WorkingBlock (C : CentralData S) where
  t : ℕ
  two_t_lt : 2 * t < n
  agree : ∀ k : ℤ, (t : ℤ) < k → k < (n : ℤ) - t → C.yc k = S.Z k
  long : uZero Λs n ≤ ((n - 2 * t : ℕ) : ℝ) - 1

namespace WorkingBlock

variable {C : CentralData S}

/-- `u = n - 2t` (`eq:first-defect`). -/
def u (W : WorkingBlock C) : ℕ := n - 2 * W.t

/-- The defect hypothesis (D): `y_t ≠ Z_t`. -/
def HasDefect (W : WorkingBlock C) : Prop := C.yc W.t ≠ S.Z W.t

/-- The defect `𝔢 = Z_t - y_t`. -/
noncomputable def e (W : WorkingBlock C) : ℂ := S.Z W.t - C.yc W.t

/-- `w = u/u₀` (`eq:agreement-parameters`). -/
noncomputable def w (W : WorkingBlock C) : ℝ := W.u / uZero Λs n

/-- `S = u²/n` (`eq:agreement-parameters`). -/
noncomputable def bigS (W : WorkingBlock C) : ℝ := (W.u : ℝ) ^ 2 / n

/-- `κ = u/n` (`eq:agreement-parameters`). -/
noncomputable def kappa (W : WorkingBlock C) : ℝ := (W.u : ℝ) / n

end WorkingBlock

end SymBoolFunc


