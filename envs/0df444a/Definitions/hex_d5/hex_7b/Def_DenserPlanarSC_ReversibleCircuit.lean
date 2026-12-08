-- Prove2me | Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
-- name    : DenserPlanarSC_ReversibleCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:24.20274+00:00
-- url     : https://prove2.me/theorems/d57bbad0-9cb3-515d-a45b-a41540d78d2e
-- title:
--   Reversible circuits with Toffoli count, clean and dirty ancillae, and measurement-based AND uncomputation
-- statement:
--   A circuit on $w$ wires is a list of gates applied in order: NOT, CNOT, Toffoli (CCX, the only gate counted) and the **measurement-based uncomputation** of a logical AND used in the proof of Lemma 8 (measure the target in the $X$ basis, apply the classically controlled CZ fix-up on the two controls and reset the target to $|0\rangle$; Toffoli cost $0$). The uncomputation is only valid when the target equals the AND of its controls; the semantics on basis states returns "invalid" otherwise, and also when a gate uses one wire twice.
--
--   Wires are laid out as $d$ data wires, then $a$ **clean ancillae**, then $e$ **dirty ancillae**. A circuit **computes** $f$ on the inputs satisfying $P$ if for every such data input $x$ and every initial value $\delta$ of the dirty ancillae, starting from (data $x$, clean ancillae $0$, dirty ancillae $\delta$) it ends in (data $f(x)$, clean ancillae $0$, dirty ancillae $\delta$): clean ancillae start and end in $0$, dirty ancillae are restored and the computed map does not depend on them. On every branch of a superposition the validity condition of each AND uncomputation holds, so the CZ fix-up cancels the measurement phase and the circuit implements the permutation unitary $|x\rangle\mapsto|f(x)\rangle$ exactly.
--
--   Integers are stored little-endian ($v\mapsto\sum_iv_i2^i$; an $n$-bit register stores $k\bmod 2^n$). The iterated logarithm $\log_2^*n$ is the least number of applications of $\log_2$ that brings $n$ to at most $1$.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Section V B 1, p. 37; Appendix E 1, Lemmas 8-10 and the proof of Lemma 8, pp. 88-89

import Mathlib

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace DenserPlanarSC

/-!
# Reversible arithmetic circuits: Toffoli count, clean and dirty ancillae (Lemmas 8-10)

arXiv:2605.30455v1, Section V B 1 (p. 37) and Appendix E 1, Lemmas 8-10 and the proof of
Lemma 8 (pp. 88-89).

A circuit on `w` wires (qubits) is a list of gates applied in order (head first):

* `not t` (`X`), `cnot c t` (`CX`), `toffoli c₁ c₂ t` (`CCX`, the only counted gate);
* `andUncompute c₁ c₂ t`: the measurement-based uncomputation of a logical AND used in the
  proof of Lemma 8 — measure `t` in the `X` basis, apply the classically controlled `CZ(c₁, c₂)`
  fix-up and reset `t` to `|0⟩`. It is valid only if `t = c₁ ∧ c₂` on the branch; it then sets
  `t` to `0`. It costs no Toffoli gate.

Semantics on computational basis states (`Fin w → Bool`): `evalCircuit` returns `none` if a gate
uses a wire twice or an `andUncompute` is applied to a target that is not the AND of its
controls; this makes measurement-based uncomputation sound (on every branch of a superposition
the precondition holds, so the `CZ` fix-up cancels the measurement phase and the circuit acts as
the permutation unitary of its basis map).

Wire layout `Fin (d + a + e)`: the `d` data wires first, then `a` clean ancillae, then `e` dirty
ancillae. A circuit **computes** `f` on the inputs satisfying `P` with `a` clean and `e` dirty
ancillae if for every such input `x` and every initial value `δ` of the dirty ancillae, starting
from data `x`, clean ancillae `0` and dirty ancillae `δ`, it ends with data `f x`, clean ancillae
`0` and dirty ancillae `δ` (so the computed map does not depend on the dirty ancillae).

Integers are stored little-endian: `bitsToNat v = Σ_i v_i 2^i`, `natToBits n k` has bit `i` equal
to bit `i` of `k` (so it stores `k mod 2^n`).
-/

/-- A reversible gate on `w` wires. -/
inductive RGate (w : ℕ)
  | not (t : Fin w)
  | cnot (c t : Fin w)
  | toffoli (c₁ c₂ t : Fin w)
  /-- measurement-based uncomputation of `t = c₁ ∧ c₂` (zero Toffoli cost) -/
  | andUncompute (c₁ c₂ t : Fin w)

/-- Flip wire `t` of a basis state when `b` is true. -/
def xorWire {w : ℕ} (s : Fin w → Bool) (t : Fin w) (b : Bool) : Fin w → Bool :=
  Function.update s t (s t ^^ b)

/-- Action of one gate on a basis state; `none` marks an invalid application. -/
def RGate.apply {w : ℕ} : RGate w → (Fin w → Bool) → Option (Fin w → Bool)
  | .not t, s => some (xorWire s t true)
  | .cnot c t, s => if c ≠ t then some (xorWire s t (s c)) else none
  | .toffoli c₁ c₂ t, s =>
      if c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then some (xorWire s t (s c₁ && s c₂)) else none
  | .andUncompute c₁ c₂ t, s =>
      if c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t ∧ s t = (s c₁ && s c₂) then some (Function.update s t false)
      else none

/-- Run a circuit (head first) on a basis state. -/
def evalCircuit {w : ℕ} (C : List (RGate w)) (s : Fin w → Bool) : Option (Fin w → Bool) :=
  C.foldl (fun acc g => acc.bind g.apply) (some s)

/-- The number of Toffoli (`CCX`) gates of a circuit. -/
def toffoliCount {w : ℕ} (C : List (RGate w)) : ℕ :=
  (C.filter fun g => match g with | .toffoli _ _ _ => true | _ => false).length

/-- The wire assignment `(data, clean ancillae, dirty ancillae)`. -/
def layout {d a e : ℕ} (x : Fin d → Bool) (cl : Fin a → Bool) (dt : Fin e → Bool) :
    Fin (d + a + e) → Bool :=
  Fin.append (Fin.append x cl) dt

/-- `C` computes `f` on the data inputs satisfying `P`, using `a` clean and `e` dirty ancillae. -/
def Computes {d a e : ℕ} (C : List (RGate (d + a + e))) (P : (Fin d → Bool) → Prop)
    (f : (Fin d → Bool) → (Fin d → Bool)) : Prop :=
  ∀ x, P x → ∀ δ : Fin e → Bool,
    evalCircuit C (layout x (fun _ => false) δ) = some (layout (f x) (fun _ => false) δ)

/-- Little-endian value of a bit string. -/
def bitsToNat {n : ℕ} (v : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if v i then 2 ^ (i : ℕ) else 0

/-- The `n`-bit little-endian encoding of `k mod 2^n`. -/
def natToBits (n k : ℕ) : Fin n → Bool := fun i => k.testBit i

/-- The iterated logarithm `log*₂ n`: the least number of applications of `log₂` that brings `n`
to at most `1`. -/
def logStar (n : ℕ) : ℕ :=
  sInf {k : ℕ | (Real.logb 2)^[k] (n : ℝ) ≤ 1}

end DenserPlanarSC


