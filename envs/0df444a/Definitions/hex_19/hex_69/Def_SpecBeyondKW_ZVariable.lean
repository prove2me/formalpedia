-- Prove2me | Definitions.hex_19.hex_69.Def_SpecBeyondKW_ZVariable
-- name    : SpecBeyondKW_ZVariable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:19.037252+00:00
-- url     : https://prove2.me/theorems/1969a0f2-19d5-550e-9091-f6ab95bafd59
-- title:
--   The random variables Y and Z of the proof of Proposition 4.1
-- statement:
--   $Y=\frac{n+D}{n}\mathrm{tr}(O|v\rangle\langle v|)$ with $|v\rangle$ Hayashi's outcome on $n$ copies of $|u\rangle\in\mathbb C^D$, and $Z=G\cdot Y$ with $G\sim\mathrm{Gamma}(n+D,\ \text{scale }1/(n+D))$ independent of $Y$ (Lemma 4.2's construction). Laws on $\mathbb R$.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, proof of Proposition 4.1 and Lemma 4.2, p. 24 (PDF 24)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **The random variable `Y`** of the proof of Proposition 4.1 (p. 22): with `|v⟩` the outcome of
Hayashi's measurement on `n` copies of the pure state `|u⟩ ∈ ℂ^D`,
`Y = ((n + D)/n) · tr(O |v⟩⟨v|)`. Its law on `ℝ`. -/
def yLaw (D n : ℕ) (O : Matrix (Fin D) (Fin D) ℂ) (u : Fin D → ℂ) : Measure ℝ :=
  (hayashiLaw n u).map fun v => ((n + D : ℝ) / n) * rtr (O * pure v)

/-- **The random variable `Z = G · Y`** of Lemma 4.2's proof (p. 24), used in Lemmas 4.3 and 4.6:
`G ∼ Gamma(shape n + D, scale 1/(n + D))` independent of `Y` (Mathlib's
`ProbabilityTheory.gammaMeasure a r` has shape `a` and rate `r = 1/scale`). Its law on `ℝ`. -/
def zLaw (D n : ℕ) (O : Matrix (Fin D) (Fin D) ℂ) (u : Fin D → ℂ) : Measure ℝ :=
  ((ProbabilityTheory.gammaMeasure (n + D) (n + D)).prod (yLaw D n O u)).map
    fun p => p.1 * p.2

end SpecBeyondKW


