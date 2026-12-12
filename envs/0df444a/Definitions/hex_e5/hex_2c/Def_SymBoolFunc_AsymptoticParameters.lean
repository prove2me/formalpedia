-- Prove2me | Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
-- name    : SymBoolFunc_AsymptoticParameters
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:24:13.561972+00:00
-- url     : https://prove2.me/theorems/e52c5279-6bcb-5238-9079-97eedb4fcde5
-- title:
--   The Hankel size $D$ for the central polynomial: $W=4(n+1)$, $\varepsilon=\varepsilon_0$
-- statement:
--   - **`centralDeterminantSize n r`**: the determinant size (4.13) specialized to the central polynomial $\mathcal A$, i.e. $D=4+\lceil32\varepsilon_0^{-2}\log(32(n+1))\rceil$ with $W=4(n+1)$ and $\varepsilon=\varepsilon_0=e^{-3/2}\sqrt{r/n}$.
--
--   In the proof of Theorem 4.1 (Section 4.6), Lemma 4.3 is applied to $\mathcal A$ with this $D$. For large $\Lambda$ one has $D\le5+640M^2\ell/c_0^2$, which yields the order bound $d<D\le C_dM^2\ell$ of the central recurrence.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.6 (Proof of the central recurrence), eq. (4.13). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AsymptoticParameters.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize

namespace SymBoolFunc

open Filter Asymptotics Polynomial
open scoped Topology

/-- The actual ceiling size for the polynomial constructed from a Boolean profile. -/
noncomputable def centralDeterminantSize (n r : ℕ) : ℕ :=
  arcDeterminantSize (4 * (n + 1 : ℝ)) (smallArcRadius n r)

end SymBoolFunc


