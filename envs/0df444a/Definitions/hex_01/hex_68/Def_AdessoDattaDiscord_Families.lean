-- Prove2me | Definitions.hex_01.hex_68.Def_AdessoDattaDiscord_Families
-- name    : AdessoDattaDiscord_Families
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:29.625851+00:00
-- url     : https://prove2.me/theorems/01684aa6-c9af-512e-ac86-87a82507f383
-- title:
--   The separable bounds, the squeezed thermal family (6), $f(1+2\sinh^{-2}r)$, and the four-mode state of Appendix C
-- statement:
--   1. $\mathrm{sepBound}(b)=\frac{b-1}{2}\log\frac{b+1}{b-1}$ and $\mathrm{sepTwoEntropyBound}(a,b)=f(b)-f(a+b-1)+f\!\left[\frac{2a+b-1}{1+b}\right]$.
--   2. $\sigma(r,s)$ of Eq. (6) is the standard form with $a=\cosh2s$, $b=\cosh^2r\cosh2s+\sinh^2r$, $c=-d=\cosh r\sinh2s$.
--   3. $\varphi(r)=f(1+2\sinh^{-2}r)$.
--   4. Four modes are ordered $(A,B,S,T)$. The two-mode squeezed vacuum with parameter $x$ is the standard form $a=b=x$, $c=-d=\sqrt{x^2-1}$. $\sigma^{in}_{AB}\oplus\sigma^{in}_{ST}$ is block diagonal on $(A,B)$ and $(S,T)$.
--   5. The beam splitter $\mathcal B_{AS}(t)$ acts on modes $A,S$ as the standard form of Eq. (2) with $a=-b=\sqrt t$, $c=d=\sqrt{1-t}$, and as the identity on $B,T$.
--   6. $\sigma_{ABST}=\mathcal B_{AS}(t)(\sigma^{in}_{AB}\oplus\sigma^{in}_{ST})\mathcal B_{AS}(t)$ with $\sigma^{in}_{AB}$ of parameter $n$ and $\sigma^{in}_{ST}$ of parameter $s$.
--
--   **Formalization Note** At $b=1$, Lean's $x/0=0$ and $\log0=0$ give $\mathrm{sepBound}(1)=0$, the limit value.
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Separable discord bound (p. 3), p. 3; Eq. (6), p. 3; Eq. (7), p. 3; Appendix B, p. 5; Appendix C, pp. 5-6

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord

/-!
# Bounds and explicit families of Gaussian CMs used in the paper

Adesso, Datta, arXiv:1003.4979v2, pp. 3-6.

* `sepBound b = [(b − 1)/2] log[(b + 1)/(b − 1)]` (p. 3; at `b = 1` Lean gives `0`, the limit).
* `sepTwoEntropyBound a b = f(b) − f(a + b − 1) + f[(2a + b − 1)/(1 + b)]` (App. B, p. 5).
* `sigma6 r s`: the squeezed thermal CM of Eq. (6), `a = cosh 2s`, `b = cosh²r cosh 2s + sinh²r`,
  `c = −d = cosh r sinh 2s`.
* `eofOfR r = f(1 + 2 sinh⁻² r)` (Eq. (7)).
* Four modes are ordered `(A, B, S, T) = (0, 1, 2, 3)`; `modesAST = (0, 2, 3)`, `modesAB = (0, 1)`.
* `tmsv x`: the two-mode squeezed vacuum `a = b = x`, `c = −d = √(x² − 1)`.
* `directSum2 σ τ = σ ⊕ τ` on `(A, B) ⊕ (S, T)`.
* `beamSplitterAS t`: the beam splitter `B_AS(t)`, in the standard form of Eq. (2) on modes `A, S`
  with `a = −b = √t`, `c = d = √(1 − t)`, identity on `B, T` (App. C, p. 6).
* `appCState s n t = B_AS(t)(σ^in_AB ⊕ σ^in_ST)B_AS(t)` with `σ^in_AB = tmsv n`, `σ^in_ST = tmsv s`.
-/

noncomputable section

namespace AdessoDattaDiscord

open Matrix

/-- `[(b − 1)/2] log[(b + 1)/(b − 1)]`. -/
def sepBound (b : ℝ) : ℝ := (b - 1) / 2 * Real.log ((b + 1) / (b - 1))

/-- `f(b) − f(a + b − 1) + f[(2a + b − 1)/(1 + b)]`. -/
def sepTwoEntropyBound (a b : ℝ) : ℝ :=
  entropyF b - entropyF (a + b - 1) + entropyF ((2 * a + b - 1) / (1 + b))

/-- The squeezed thermal CM of Eq. (6). -/
def sigma6 (r s : ℝ) : CM 2 :=
  std (Real.cosh (2 * s)) (Real.cosh r ^ 2 * Real.cosh (2 * s) + Real.sinh r ^ 2)
    (Real.cosh r * Real.sinh (2 * s)) (-(Real.cosh r * Real.sinh (2 * s)))

/-- `f(1 + 2 sinh⁻² r)`. -/
def eofOfR (r : ℝ) : ℝ := entropyF (1 + 2 * (Real.sinh r ^ 2)⁻¹)

/-- Modes `(A, S, T)` of `(A, B, S, T)`. -/
def modesAST : Fin 3 → Fin 4 := ![0, 2, 3]

/-- Modes `(A, B)` of `(A, B, S, T)`. -/
def modesAB : Fin 2 → Fin 4 := ![0, 1]

/-- Two-mode squeezed vacuum: standard form with `a = b = x`, `c = −d = √(x² − 1)`. -/
def tmsv (x : ℝ) : CM 2 := std x x (Real.sqrt (x ^ 2 - 1)) (-Real.sqrt (x ^ 2 - 1))

/-- Which pair a mode of `(A, B, S, T)` belongs to: `(A, B) ↦ 0`, `(S, T) ↦ 1`. -/
def pairOf : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- Position of a mode inside its pair: `A, S ↦ 0`, `B, T ↦ 1`. -/
def posOf : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- `σ ⊕ τ` with `σ` on modes `(A, B)` and `τ` on modes `(S, T)`. -/
def directSum2 (σ τ : CM 2) : CM 4 := fun p q =>
  if pairOf p.1 = pairOf q.1 then
    (if pairOf p.1 = 0 then σ else τ) (posOf p.1, p.2) (posOf q.1, q.2)
  else 0

/-- Mode coefficients of the beam splitter on `(A, B, S, T)`: `(√t, √(1−t); √(1−t), −√t)` on
`(A, S)`, identity on `B` and `T`. -/
def bsCoeff (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.sqrt t, 0, Real.sqrt (1 - t), 0;
     0, 1, 0, 0;
     Real.sqrt (1 - t), 0, -Real.sqrt t, 0;
     0, 0, 0, 1]

/-- The beam splitter `B_AS(t)` (each mode coefficient times `𝟙₂`). -/
def beamSplitterAS (t : ℝ) : CM 4 := fun p q => if p.2 = q.2 then bsCoeff t p.1 q.1 else 0

/-- `σ_ABST = B_AS(t)(σ^in_AB ⊕ σ^in_ST)B_AS(t)`, `σ^in_AB = tmsv n`, `σ^in_ST = tmsv s`. -/
def appCState (s n t : ℝ) : CM 4 :=
  beamSplitterAS t * directSum2 (tmsv n) (tmsv s) * beamSplitterAS t

end AdessoDattaDiscord


