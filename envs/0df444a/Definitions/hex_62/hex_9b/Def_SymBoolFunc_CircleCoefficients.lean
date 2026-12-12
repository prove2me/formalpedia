-- Prove2me | Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
-- name    : SymBoolFunc_CircleCoefficients
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:22:25.109459+00:00
-- url     : https://prove2.me/theorems/629bf0dc-0006-5839-8383-8d380dd7d263
-- title:
--   Unit-circle parametrization $t\mapsto e^{2\pi i t}$ on $\mathbb R/\mathbb Z$
-- statement:
--   - **`unitCircleParam t`** $=e^{2\pi i t}$ for $t\in\mathbb R/\mathbb Z$, a parametrization of the unit circle $\mathbb T$ with period one. The accompanying lemmas state that it is continuous and that $|e^{2\pi it}|=1$.
--
--   The paper often integrates over $\mathbb T$ with normalized measure $d\theta/(2\pi)$: Parseval in Lemma 6.3(a), the norms $\|f\|_2$ in Lemmas 6.4–6.5, Jensen's formula in Lemma 5.7, and the Gram matrices of Lemma 4.3. In the formalization these integrals are taken over $\mathbb R/\mathbb Z$ with its Haar probability measure through this map.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.1 (notation $\mathbb T$); auxiliary to integrals over $\mathbb T$ in Lemmas 4.3, 5.7, 6.3–6.5. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CircleCoefficients.lean

import Mathlib

namespace SymBoolFunc

open MeasureTheory Polynomial
open scoped ComplexConjugate

/-- Unit-circle parametrization with period one. -/
noncomputable def unitCircleParam (t : AddCircle (1 : ℝ)) : ℂ := fourier 1 t

theorem continuous_unitCircleParam : Continuous unitCircleParam := (fourier 1).continuous

@[simp] theorem norm_unitCircleParam (t : AddCircle (1 : ℝ)) : ‖unitCircleParam t‖ = 1 :=
  Circle.norm_coe _

end SymBoolFunc


