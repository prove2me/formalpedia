-- Prove2me | Definitions.hex_12.hex_98.Def_DenserPlanarSC_MultiplexedRotation
-- name    : DenserPlanarSC_MultiplexedRotation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:56.941585+00:00
-- url     : https://prove2.me/theorems/1298d4fe-37c5-5517-87af-601d7e6fecb9
-- title:
--   Multiplexed $Z$ rotation $MR_Z(\vec\theta)$ and multiplexed controlled-$Z$ rotation $MCR_Z(\vec\theta)$ (Definitions 4, 6)
-- statement:
--   For rotation angles $\theta_x$ indexed by the address values $x$:
--
--   - **Definition 4** (eq. (5.6)): $MR_Z(\vec\theta)\,|x\rangle|\psi\rangle=|x\rangle\,e^{i\theta_xZ}|\psi\rangle$.
--   - **Definition 6** (eq. (5.12)): $MCR_Z(\vec\theta)$ applies $e^{i\theta_xZ}$ to the target qubit when the control qubit is $1$ and the identity when it is $0$; on the two-qubit register (control, target) in the order $00,01,10,11$ this is $\mathrm{diag}(1,1,e^{i\theta_x},e^{-i\theta_x})$, the matrix of (E7).
--
--   **Formalization Note** The address register is indexed by an arbitrary finite type of address values (for Lemmas 5 and 6, $\{0,\dots,2^b-1\}$); the paper's $n_X=\lceil\log_2X\rceil$-qubit register with $X>1$ addresses is the case of $X$ address values.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Definition 4 (eq. (5.6), p. 40) and Definition 6 (eq. (5.12), p. 45)

import Mathlib
import Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates

set_option autoImplicit false

noncomputable section

open Matrix

namespace DenserPlanarSC

/-!
# Multiplexed `Z` rotations (Definitions 4 and 6)

arXiv:2605.30455v1, Definition 4 (eq. (5.6), p. 40) and Definition 6 (eq. (5.12), p. 45).

The address register's basis is an arbitrary finite type `ι` of address values (for an
`n_X`-qubit register holding `x ∈ [0, X)` this is the set of addresses; in Lemmas 5 and 6,
`ι = Fin (2^b)` and `X = 2^b`). A rotation angle `θ_x` is given for every address.

* `mrz θ |x⟩|ψ⟩ = |x⟩ e^{iθ_x Z} |ψ⟩` (Definition 4); basis `ι × Bool` (address, target).
* `mcrz θ |x⟩|y⟩|ψ⟩ = |x⟩|y⟩ |ψ⟩` if `y = 0` and `|x⟩|y⟩ e^{iθ_x Z}|ψ⟩` if `y = 1`
  (Definition 6); basis `ι × (Bool × Bool)` (address, (control, target)). On the two-qubit
  register `(control, target)` with ordering `00, 01, 10, 11` this is
  `diag(1, 1, e^{iθ_x}, e^{-iθ_x})`, the matrix of (E7).
-/

/-- Definition 4: the multiplexed `Z` rotation `MRZ(θ)`, `|x⟩|ψ⟩ ↦ |x⟩ e^{iθ_x Z}|ψ⟩`. -/
def mrz {ι : Type} [DecidableEq ι] (θ : ι → ℝ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.of fun xc xc' => if xc.1 = xc'.1 then rotZ (θ xc.1) xc.2 xc'.2 else 0

/-- Definition 6: the multiplexed controlled-`Z` rotation `MCRZ(θ)`,
`|x⟩|y⟩|ψ⟩ ↦ |x⟩|y⟩ (e^{iθ_x Z})^y |ψ⟩`. -/
def mcrz {ι : Type} [DecidableEq ι] (θ : ι → ℝ) :
    Matrix (ι × (Bool × Bool)) (ι × (Bool × Bool)) ℂ :=
  Matrix.of fun xyt xyt' =>
    if xyt.1 = xyt'.1 ∧ xyt.2.1 = xyt'.2.1 then
      (if xyt.2.1 then rotZ (θ xyt.1) xyt.2.2 xyt'.2.2
       else (if xyt.2.2 = xyt'.2.2 then 1 else 0))
    else 0

end DenserPlanarSC


