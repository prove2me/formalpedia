-- Prove2me | Definitions.hex_fb.hex_4b.Def_HKOT23_GateResources
-- name    : HKOT23_GateResources
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-27T11:21:04.336481+00:00
-- url     : https://prove2.me/theorems/fb4b61e6-81cb-4f7e-9c6c-f7a0c5471dbd
-- title:
--   HKOT23 — GateResources
-- statement:
--   Operational definitions for the HKOT23 GateResources interface. The accompanying independent read-back expands every declaration. These definitions assert no tomography existence theorem.
-- source:
--   Haah, Kothari, O’Donnell, Tang, arXiv:2302.14066v2, Definitions 1.3–1.7, Sections 2–3, Appendices B–C; explicit finite-register implementation conventions are recorded in the code.

import Definitions.hex_2d.hex_5b.Def_HKOT23_Experiments
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12

set_option autoImplicit false
noncomputable section
open QAlgorithms QuantumLTF.Membership
namespace HKOT23.Experiment

def encoding {d a : ℕ} (x : Register d a) : Qubits (Nat.clog 2 d+Nat.clog 2 a) :=
  Fin.append (natToBits (Nat.clog 2 d) x.1) (natToBits (Nat.clog 2 a) x.2)

/-- A one/two-qubit implementation on the padded physical register, without
additional ancillas. Equality of the restricted matrix to a unitary ensures
that no amplitude leaks from the logical subspace. -/
def Implements {d a : ℕ} (c : Circuit gates12 (Nat.clog 2 d+Nat.clog 2 a))
    (V : Matrix.unitaryGroup (Register d a) ℂ) : Prop :=
  ∀ x y : Register d a, c.unitary (encoding x) (encoding y)=V x y

/-- Worst-branch non-oracle quantum gate bound. Measurement and classical
randomness are explicit experiment operations, rather than counted as gates. -/
def GateCostAtMost {d a : ℕ} {Output : Type} : Experiment d a Output → ℕ → Prop
  | .halt _, _ => True
  | .evolve V next, budget => ∃ c : Circuit gates12 (Nat.clog 2 d+Nat.clog 2 a),
      Implements c V ∧ c.size ≤ budget ∧ GateCostAtMost next (budget-c.size)
  | .query _ _ next, budget => GateCostAtMost next budget
  | .measure next, budget => ∀ x, GateCostAtMost (next x) budget
  | .random _ _ _ _ next, budget => ∀ x, GateCostAtMost (next x) budget

end HKOT23.Experiment


