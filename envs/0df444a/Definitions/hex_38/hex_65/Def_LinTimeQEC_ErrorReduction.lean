-- Prove2me | Definitions.hex_38.hex_65.Def_LinTimeQEC_ErrorReduction
-- name    : LinTimeQEC_ErrorReduction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:13.295149+00:00
-- url     : https://prove2.me/theorems/3865a23e-d7d0-5699-89b0-8b790fced166
-- title:
--   Quantum error-reduction codes (Definition 4.1) and the max variant of Lemma 4.2
-- statement:
--   For an encoded code, a Pauli error $e$ after encoding is propagated through the full unencoder; the **syndrome bits** are the X-basis outcomes of the X-check qubits followed by the Z-basis outcomes of the Z-check qubits (Eqs. (25)-(26)). Let $v$ and $t$ be the numbers of message and check qubits on which $e$ acts nontrivially (before unencoding). A classical program's output (bits $0..K-1$: X-correction, $K..2K-1$: Z-correction) leaves a residual Pauli error on the message qubits.
--
--   - The program has **error reduction $\varepsilon$ and reducible distance $\delta$** if for every $e$ with $v\le\delta N$ and $t\le\delta N$ it succeeds and the residual message error has weight $\le\varepsilon t$.
--   - **Max variant** (Lemma 4.2, Remark 4.3): weight $\le\max(\varepsilon v,\varepsilon t)$.
--   - **Definition 4.1.** The code with its encoder and the program form a **quantum error-reduction code of rate $r$, error reduction $\varepsilon$ and reducible distance $\delta$** if the encoder encodes the code, $K=rN$, and the program has error reduction $\varepsilon$ with reducible distance $\delta$.
--
--   **Formalization Note** The residual error depends on the encoding circuit (Eqs. (60)-(61)), so the circuit is part of the code.
-- source:
--   arXiv:2603.04543v2, Definition 4.1, p. 16; Lemma 4.2 and Remark 4.3, p. 18

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_36.hex_f4.Def_LinTimeQEC_Code

set_option autoImplicit false

/-!
Quantum error-reduction codes (Wills, Lin, Zhang, Hsieh, arXiv:2603.04543v2, Definition 4.1,
p. 16; the `max` variant of Lemma 4.2 and Remark 4.3, p. 18).
-/

namespace LinTimeQEC

namespace EncodedCode

/-- The Pauli frame after the full unencoding circuit (the encoder run backwards, p. 14) of
an error `e` that occurred after encoding (Figure 6). -/
def unencoded (Q : EncodedCode) (e : Pauli Q.N) : Pauli Q.N := Circuit.act Q.enc.reverse e

/-- The stabiliser measurement outcomes after unencoding, as bits: the X-syndrome (X-basis
outcomes of the X-check qubits, i.e. their Z-bits) followed by the Z-syndrome (Z-basis
outcomes of the Z-check qubits, i.e. their X-bits), Eqs. (25)–(26). -/
def syndromeBits (Q : EncodedCode) (e : Pauli Q.N) : List Bool :=
  (List.ofFn fun i => decide ((Q.unencoded e).z (Q.xpos i) = 1)) ++
    (List.ofFn fun i => decide ((Q.unencoded e).x (Q.zpos i) = 1))

/-- Number of message qubits hit by `e` (before unencoding). -/
def msgHits (Q : EncodedCode) (e : Pauli Q.N) : ℕ :=
  (Finset.univ.filter fun j => e.x (Q.mpos j) ≠ 0 ∨ e.z (Q.mpos j) ≠ 0).card

/-- Number of check qubits hit by `e` (before unencoding). -/
def checkHits (Q : EncodedCode) (e : Pauli Q.N) : ℕ :=
  (Finset.univ.filter fun c => e.x (Q.checkPos c) ≠ 0 ∨ e.z (Q.checkPos c) ≠ 0).card

/-- Weight of the Pauli error left on the message qubits after unencoding and the Pauli
correction `out` (bits `0, …, K−1`: X-part; bits `K, …, 2K−1`: Z-part). -/
def residualAfter (Q : EncodedCode) (e : Pauli Q.N) (out : List Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin Q.K =>
    (Q.unencoded e).x (Q.mpos j) + bitOf (out.getD j false) ≠ 0 ∨
    (Q.unencoded e).z (Q.mpos j) + bitOf (out.getD (Q.K + j) false) ≠ 0).card

end EncodedCode

/-- Error reduction `ε` with reducible distance `δ` (Definition 4.1): for every Pauli error
hitting `v ≤ δN` message qubits and `t ≤ δN` check qubits, the classical algorithm `alg`,
run on the stabiliser measurement outcomes, outputs a Pauli correction for the message
qubits after which the message qubits carry a Pauli error of weight at most `ε t`. -/
def ReducesErrors (M : ClassicalModel) (Q : EncodedCode) (alg : M.Prog) (ε δ : ℝ) : Prop :=
  ∀ e : Pauli Q.N, (Q.msgHits e : ℝ) ≤ δ * Q.N → (Q.checkHits e : ℝ) ≤ δ * Q.N →
    ∃ out, M.eval alg (Q.syndromeBits e) = some out ∧
      (Q.residualAfter e out : ℝ) ≤ ε * Q.checkHits e

/-- The variant of Lemma 4.2 (Remark 4.3): the residual weight is at most
`max(ε v, ε t)`. -/
def ReducesErrorsMax (M : ClassicalModel) (Q : EncodedCode) (alg : M.Prog) (ε δ : ℝ) : Prop :=
  ∀ e : Pauli Q.N, (Q.msgHits e : ℝ) ≤ δ * Q.N → (Q.checkHits e : ℝ) ≤ δ * Q.N →
    ∃ out, M.eval alg (Q.syndromeBits e) = some out ∧
      (Q.residualAfter e out : ℝ) ≤ max (ε * Q.msgHits e) (ε * Q.checkHits e)

/-- **Definition 4.1 (Quantum error-reduction code).** `Q` (with its encoding circuit) and
the classical algorithm `alg` form a quantum error-reduction code of rate `r`, error
reduction `ε` and reducible distance `δ`: `Q` is a CSS code encoded by its circuit, it has
`rN` message qubits, and `alg` reduces errors as in `ReducesErrors`. -/
def IsQERC (M : ClassicalModel) (Q : EncodedCode) (alg : M.Prog) (r ε δ : ℝ) : Prop :=
  Q.Encodes ∧ (Q.K : ℝ) = r * Q.N ∧ ReducesErrors M Q alg ε δ

end LinTimeQEC


