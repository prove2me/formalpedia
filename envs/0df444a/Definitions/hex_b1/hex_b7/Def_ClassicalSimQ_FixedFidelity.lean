-- Prove2me | Definitions.hex_b1.hex_b7.Def_ClassicalSimQ_FixedFidelity
-- name    : ClassicalSimQ_FixedFidelity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:26.376592+00:00
-- url     : https://prove2.me/theorems/b1b78e98-5bd9-5543-b152-682f60fdbac6
-- title:
--   Fixed-fidelity measure $\eta_t$ and average $a_{A,B}(t)$
-- statement:
--   Fix orthonormal $|0\rangle,|1\rangle\in\mathbb C^4$ and let $W\in U(4)$ be Haar distributed. For $0\le t<1$ put
--   $$
--   X(W)=[W|0\rangle],\qquad Y_t(W)=\big[W(\sqrt t\,|0\rangle+\sqrt{1-t}\,|1\rangle)\big],
--   $$
--   and let $\eta_t$ be the law of $(X,Y_t)$ on $\mathbb{CP}^3\times\mathbb{CP}^3$; it is supported on pairs with $f(x,y)=t$ and both marginals are the unitarily invariant probability measure $\sigma$. For measurable $A,B:\mathbb{CP}^3\to[0,1]$ the **fixed-fidelity average** is
--   $$
--   a_{A,B}(t)=\int_{\mathbb{CP}^3\times\mathbb{CP}^3}A(x)B(y)\,d\eta_t(x,y).
--   $$
--   On $\mathbb{CP}^d$ the invariant probability measure $dh$ is the law of $[W|0\rangle]$ for Haar $W\in U(d+1)$.
--
--   The average $a_{A,B}$ is the object of the zero-slope Lemma B.2, which drives the impossibility proofs.
--
--   **Formalization Note** Haar measure is the published `QAdvFew.PoQOracle.Supplement.haarU`. Integrals against $\eta_t$ and $dh$ are written as integrals over the unitary group of the composed integrand (change of variables for the push-forward), which avoids `Measure.map`. $Y_t$ is defined for all real $t$ but used only for $0\le t<1$.
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, App. B.3, pp. 17-18, Eqs. (76)-(80); App. B.5, p. 20, Eq. (103)

import Mathlib
import Definitions.hex_b2.hex_60.Def_ClassicalSimQ_Ray
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open MeasureTheory Matrix

namespace ClassicalSimQ

/-!
# Fixed-fidelity pairs and averages (App. B.3, Eqs. (76)–(80))

de Gois, Santos and Vieira, arXiv:2609.04182v1, App. B.3.1–B.3.2, pp. 17–18.

Fix the orthonormal vectors `|0⟩, |1⟩ ∈ ℂ⁴` and sample a Haar-random `W ∈ U(4)`. Put
`X(W) = [W|0⟩]` and `Y_t(W) = [W(√t |0⟩ + √(1−t) |1⟩)]` (Eq. (76)); `η_t` is the law of
`(X, Y_t)` (Eq. (77)), supported on `{f(x, y) = t}`. For measurable `A, B : ℂP³ → [0, 1]` the
**fixed-fidelity average** is `a_{A,B}(t) = ∫ A(x) B(y) dη_t(x, y)` (Eq. (80)).

The **unitarily invariant probability measure** `σ` on `ℂP^d` is the law of `[W|0⟩]` for Haar
`W ∈ U(d+1)`; `haarVecInt d g = ∫ g(W|0⟩) dW` integrates a function of the Haar-random unit vector
`h = W|0⟩` (so a function of the ray `[h]` is integrated against `σ`).

**Formalization Note.** Haar measure is the published normalised Haar probability measure
`QAdvFew.PoQOracle.Supplement.haarU` on `Matrix.unitaryGroup`. Integrals against `η_t` and `σ`
are written as integrals over `U(4)` (resp. `U(d+1)`) of the composed function; this is the
change-of-variables formula for the push-forward (77), and it avoids `Measure.map` (which is `0`
for a non-measurable map). `Y_t` is defined for every real `t`; the source, and every statement,
uses `0 ≤ t < 1`, where the vector is a unit vector.
-/

/-- `|1⟩ ∈ ℂ⁴`. -/
def ket1 : Fin 4 → ℂ := Pi.single 1 1

/-- `X(W) = [W|0⟩]` (Eq. (76)). -/
noncomputable def Xray (W : Matrix.unitaryGroup (Fin 4) ℂ) : Ray 4 :=
  rayOf ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ket0 3)

/-- `Y_t(W) = [W(√t |0⟩ + √(1−t) |1⟩)]` (Eq. (76)). -/
noncomputable def Yray (t : ℝ) (W : Matrix.unitaryGroup (Fin 4) ℂ) : Ray 4 :=
  rayOf ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ
    (((Real.sqrt t : ℝ) : ℂ) • ket0 3 + ((Real.sqrt (1 - t) : ℝ) : ℂ) • ket1))

/-- Integral against the fixed-fidelity measure `η_t` (Eq. (77)):
`∫ g dη_t = ∫_{U(4)} g(X(W), Y_t(W)) dW`. -/
noncomputable def etaInt (t : ℝ) (g : Ray 4 × Ray 4 → ℝ) : ℝ :=
  ∫ W, g (Xray W, Yray t W) ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4))

/-- The fixed-fidelity average `a_{A,B}(t) = ∫ A(x) B(y) dη_t(x, y)` (Eq. (80)). -/
noncomputable def fidAvg (A B : Ray 4 → ℝ) (t : ℝ) : ℝ :=
  etaInt t (fun p => A p.1 * B p.2)

/-- Integral of a function of the Haar-random unit vector `h = W|0⟩ ∈ ℂ^{d+1}`,
`W ∈ U(d+1)` Haar distributed; for a function of the ray `[h]` this is the integral against the
unitarily invariant probability measure `σ` (`dh`) on `ℂP^d`. -/
noncomputable def haarVecInt (d : ℕ) (g : (Fin (d + 1) → ℂ) → ℝ) : ℝ :=
  ∫ W, g ((W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ ket0 d)
    ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin (d + 1)))

end ClassicalSimQ


