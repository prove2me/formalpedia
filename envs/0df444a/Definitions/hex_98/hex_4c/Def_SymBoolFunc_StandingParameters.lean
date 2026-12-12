-- Prove2me | Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
-- name    : SymBoolFunc_StandingParameters
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:20:30.074257+00:00
-- url     : https://prove2.me/theorems/984c0592-d4f4-5ecd-9e69-5794148f0c74
-- title:
--   Scales $\ell$, $r$, $M$, $R$, $\Lambda$ and the standing assumptions: a nonconstant profile with deficit $\ge r$
-- statement:
--   The standing assumptions of Section 4.1. Here $\Lambda_*\in\mathbb R$ and $n\in\mathbb N$.
--
--   - **`ellOf n`** $=\ell=\log(n+3)$.
--   - **`deficitScale Λ_* n`** $=r=\bigl\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\bigr\rceil$ (eq. (4.1)).
--   - **`scaleM`** $M=\lfloor\sqrt{n/r}\rfloor$, **`scaleR`** $R=r/M$, **`scaleLam`** $\Lambda=R/\ell$ (eq. (4.2)); thus $r=\Lambda\ell M$.
--   - **`Standing Λ_* n`**: a structure bundling a profile $F$ on $\{0,\ldots,n\}$, a proof that $F$ is nonconstant, and a proof that its deficit is at least $r$:
--   $$F\ \text{nonconstant},\qquad \delta(F)\ge r=\bigl\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\bigr\rceil .$$
--   - **`Standing.Z`**: the sign word $Z_k$ of the standing profile (zero outside $0,\ldots,n$), viewed as a complex sequence.
--
--   Sections 4–10 work under these assumptions and derive a contradiction for large $\Lambda_*$ and large $n$. That contradiction proves Theorem 1.2.
--
--   **Formalization Note.** The structure does not itself require $\Lambda_*\ge1$ or $n\ge1$. Those conditions, and the regime "for large $\Lambda$", enter the later statements through the eventual quantifiers $\forall^{\mathrm f}\Lambda_*\to\infty,\ \forall^{\mathrm f}n\to\infty$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.1 (Standing assumptions), eqs. (4.1)–(4.2). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/StandingParameters.lean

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

namespace SymBoolFunc

open Filter

/-- `ℓ = log(n+3)`. -/
noncomputable def ellOf (n : ℕ) : ℝ := Real.log (n + 3)

/-- The deficit scale `r = ⌈Λ_*^{2/3} n^{1/3} ℓ^{2/3}⌉` (`eq:deficit-scale`). -/
noncomputable def deficitScale (Λs : ℝ) (n : ℕ) : ℕ :=
  ⌈Λs ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * ellOf n ^ (2 / 3 : ℝ)⌉₊

/-- `M = ⌊√(n/r)⌋` (`eq:scale-parameters`). -/
noncomputable def scaleM (Λs : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.sqrt ((n : ℝ) / deficitScale Λs n)⌋₊

/-- `R = r/M` (`eq:scale-parameters`). -/
noncomputable def scaleR (Λs : ℝ) (n : ℕ) : ℝ := deficitScale Λs n / scaleM Λs n

/-- `Λ = R/ℓ` (`eq:scale-parameters`). -/
noncomputable def scaleLam (Λs : ℝ) (n : ℕ) : ℝ := scaleR Λs n / ellOf n

/-- The standing assumptions of Section 4.1: a nonconstant profile on `0..n` with
deficit at least `r`. -/
structure Standing (Λs : ℝ) (n : ℕ) where
  F : Profile n
  nonconstant : Nonconstant F
  deficit_ge : deficitScale Λs n ≤ deficit F

/-- The sign word of the standing profile, as a complex sequence. -/
noncomputable def Standing.Z {Λs : ℝ} {n : ℕ} (S : Standing Λs n) (k : ℤ) : ℂ :=
  (signWord S.F k : ℂ)

end SymBoolFunc


