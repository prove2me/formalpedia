-- Prove2me | Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
-- name    : HKOT23_PureTomography
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-27T11:33:01.321119+00:00
-- url     : https://prove2.me/theorems/64934b0b-355b-4318-83e9-a5962e8fdd7c
-- title:
--   HKOT23 — PureTomography
-- statement:
--   Operational definitions for the HKOT23 PureTomography interface. The accompanying independent read-back expands every declaration. These definitions assert no tomography existence theorem.
-- source:
--   Haah, Kothari, O’Donnell, Tang, arXiv:2302.14066v2, Definitions 1.3–1.7, Sections 2–3, Appendices B–C; explicit finite-register implementation conventions are recorded in the code.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp

set_option autoImplicit false
noncomputable section
open QAlgorithms QuantumLTF.Membership Matrix

namespace HKOT23

/-- A nonadaptive, finite-randomness implementation of pure-state tomography.
Every basis circuit is fixed before the unknown state. Classical processing is
an actual reversible Boolean circuit, not an arbitrary free decoding map.
Source: arXiv:2302.14066v2, Appendix C; finite precision as in Footnote 4. -/
structure PureTomography (b m : ℕ) where
  seedBits : ℕ
  basisCircuit : Qubits seedBits → Fin m → Circuit gates12 b
  selectionAncillas : ℕ
  selection : Circuit gates12 (seedBits+m*b+selectionAncillas)
  workspace : ℕ
  post : Circuit gatesRev (seedBits+m*b+workspace)
  width : ℕ
  fractionalBits : ℕ
  realWires : Qubits b → Fin width ↪ Fin (seedBits+m*b+workspace)
  imagWires : Qubits b → Fin width ↪ Fin (seedBits+m*b+workspace)

namespace PureTomography

variable {b m : ℕ}

def flatSamples (x : Fin m → Qubits b) : Qubits (m*b) :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Exact coherent implementation of the classically selected product bases,
with the seed preserved and work bits returned to zero. This certificate is
required by the downstream finite-circuit interface. -/
def HasSelectionSemantics (P : PureTomography b m) : Prop :=
  ∀ (r r' : Qubits P.seedBits) (x y : Fin m → Qubits b)
    (a : Qubits P.selectionAncillas),
    P.selection.unitary (Fin.append (Fin.append r' (flatSamples y)) a)
      (Fin.append (Fin.append r (flatSamples x)) (fun _ => false)) =
      if r'=r ∧ a=(fun _ => false) then
        ∏ j, (P.basisCircuit r j).unitary (y j) (x j) else 0

def input (P : PureTomography b m) (r : Qubits P.seedBits)
    (x : Fin m → Qubits b) : Qubits (P.seedBits+m*b+P.workspace) :=
  Fin.append (Fin.append r (flatSamples x)) (fun _ => false)

def rawEstimate (P : PureTomography b m)
    (z : Qubits (P.seedBits+m*b+P.workspace)) : EuclideanSpace ℂ (Qubits b) :=
  WithLp.toLp 2 fun i => (readFp (P.realWires i) P.fractionalBits z : ℂ)+
    Complex.I*(readFp (P.imagWires i) P.fractionalBits z : ℂ)

def estimate (P : PureTomography b m)
    (z : Qubits (P.seedBits+m*b+P.workspace)) : EuclideanSpace ℂ (Qubits b) :=
  ((‖P.rawEstimate z‖⁻¹ : ℝ) : ℂ) • P.rawEstimate z

/-- Probability of an output event, computed from the actual Born laws of the
independent single-copy basis measurements and Boolean postprocessor. -/
def probability (P : PureTomography b m) (u : EuclideanSpace ℂ (Qubits b))
    (E : EuclideanSpace ℂ (Qubits b) → Prop) : ℝ :=
  open Classical in
  (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
    ∑ r : Qubits P.seedBits, ∑ x : Fin m → Qubits b,
      (∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j))) *
        ∑ z : Qubits (P.seedBits+m*b+P.workspace),
          if E (P.estimate z) then Complex.normSq (P.post.unitary z (P.input r x)) else 0

def success (P : PureTomography b m) (u : EuclideanSpace ℂ (Qubits b)) (τ : ℝ) : ℝ :=
  P.probability u (fun v => ‖v‖=1 ∧ 1-τ ≤ ‖inner ℂ u v‖)

end PureTomography

end HKOT23


