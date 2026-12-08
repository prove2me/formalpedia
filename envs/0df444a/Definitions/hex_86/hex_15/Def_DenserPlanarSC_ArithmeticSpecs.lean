-- Prove2me | Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs
-- name    : DenserPlanarSC_ArithmeticSpecs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:20.388167+00:00
-- url     : https://prove2.me/theorems/8615c46c-6704-5e87-9f1e-166456b9a64f
-- title:
--   The arithmetic maps of Lemmas 8-10 and realizability with given ancillae and Toffoli budget
-- statement:
--   With little-endian registers and classical constants $y,c,Y,Z$:
--
--   - $\mathrm{AddC}_n$: $|x\rangle\mapsto|(x+y)\bmod 2^n\rangle$ on $n$ qubits;
--   - $\mathrm{CAddC}_n$: $|x\rangle|\mathrm{ctrl}\rangle\mapsto|(x+y\cdot\mathrm{ctrl})\bmod2^n\rangle|\mathrm{ctrl}\rangle$ on $n+1$ qubits;
--   - the comparator $|x\rangle|z\rangle\mapsto|x\rangle|z\oplus(x<c)\rangle$ on $n+1$ qubits;
--   - the multiply-add $|y\rangle|z\rangle\mapsto|Zy+z\rangle$ on the $n_Z+n_Y$ qubits holding $2^{n_Z}y+z$ ($z$ on the low $n_Z$ qubits, $y$ on the high $n_Y$ qubits), the output on the same qubits.
--
--   A map $f$ is **realizable** with $a$ clean and $e$ dirty ancillae under a Toffoli budget if some reversible circuit with that layout computes $f$ on the admissible inputs and its Toffoli count satisfies the budget.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Appendix E 1, Lemmas 8-10, pp. 88-89

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

/-!
# The arithmetic maps of Lemmas 8-10 and their resource-bounded realizability

arXiv:2605.30455v1, Appendix E 1, Lemmas 8-10, pp. 88-89. Registers are little-endian
(`bitsToNat`, `natToBits`); `y`, `c`, `Y`, `Z` are classical constants.

* `addConstMap n y`: `AddC_n`, `|x⟩ ↦ |(x + y) mod 2^n⟩` on `n` data qubits.
* `ctrlAddConstMap n y`: `CAddC_n`, `|x⟩|ctrl⟩ ↦ |(x + y·ctrl) mod 2^n⟩|ctrl⟩` on `n + 1` data
  qubits (`x` on wires `0..n-1`, `ctrl` on wire `n`).
* `compareMap n c`: `|x⟩|z⟩ ↦ |x⟩|z ⊕ (x < c)⟩` on `n + 1` data qubits (`z` on wire `n`).
* `mulAddMap nY nZ Z`: on the `nZ + nY` data qubits holding `|y⟩|z⟩` as the integer
  `2^{nZ}·y + z` (`z` on the low `nZ` wires, `y` on the high `nY` wires), the map to
  `|Zy + z⟩` on the same `nZ + nY` qubits.
* `Realizable d a e P f bound`: some circuit on `d` data wires, `a` clean and `e` dirty ancillae
  computes `f` on the inputs satisfying `P` and its Toffoli count satisfies `bound`.
-/

/-- Some circuit with `a` clean and `e` dirty ancillae computes `f` on `P` with Toffoli count
satisfying `bound`. -/
def Realizable (d a e : ℕ) (P : (Fin d → Bool) → Prop) (f : (Fin d → Bool) → (Fin d → Bool))
    (bound : ℕ → Prop) : Prop :=
  ∃ C : List (RGate (d + a + e)), Computes C P f ∧ bound (toffoliCount C)

/-- `AddC_n`: `|x⟩ ↦ |(x + y) mod 2^n⟩`. -/
def addConstMap (n y : ℕ) (v : Fin n → Bool) : Fin n → Bool :=
  natToBits n (bitsToNat v + y)

/-- `CAddC_n`: `|x⟩|ctrl⟩ ↦ |(x + y·ctrl) mod 2^n⟩|ctrl⟩`. -/
def ctrlAddConstMap (n y : ℕ) (v : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool)
    (natToBits n (bitsToNat (Fin.init v) + (if v (Fin.last n) then y else 0))) (v (Fin.last n))

/-- Quantum-classical comparison: `|x⟩|z⟩ ↦ |x⟩|z ⊕ (x < c)⟩`. -/
def compareMap (n c : ℕ) (v : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) (Fin.init v)
    (v (Fin.last n) ^^ decide (bitsToNat (Fin.init v) < c))

/-- The `y` part of the `|y⟩|z⟩` register (`nY` high wires). -/
def mulAddY (nY nZ : ℕ) (v : Fin (nZ + nY) → Bool) : ℕ := bitsToNat v / 2 ^ nZ

/-- The `z` part of the `|y⟩|z⟩` register (`nZ` low wires). -/
def mulAddZ (nY nZ : ℕ) (v : Fin (nZ + nY) → Bool) : ℕ := bitsToNat v % 2 ^ nZ

/-- Integer multiply-add: `|y⟩|z⟩ ↦ |Zy + z⟩` on the `nZ + nY` qubits. -/
def mulAddMap (nY nZ Z : ℕ) (v : Fin (nZ + nY) → Bool) : Fin (nZ + nY) → Bool :=
  natToBits (nZ + nY) (Z * mulAddY nY nZ v + mulAddZ nY nZ v)

end DenserPlanarSC


