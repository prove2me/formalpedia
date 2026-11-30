-- Prove2me | Definitions.hex_db.hex_d5.Def_GL2QFT_Circuits_CyclicDyadic
-- name    : GL2QFT_Circuits_CyclicDyadic
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T06:48:45.125071+00:00
-- url     : https://prove2.me/theorems/dbd586ef-cafc-5068-b820-fa194fbe5844
-- title:
--   Physical encoding of Shor’s dyadic Fourier circuit
-- statement:
--   Embed bit strings into the clock by their little-endian binary values. Conjugate the logical amplitudes when forming the physical state, so Shor’s positive-angle circuit computes the inverse Fourier transform. The laid-out circuit appends an explicit bit reversal.
-- source:
--   P. Shor, SIAM Journal on Computing 26 (1997), Section 4, equations (4.1)–(4.4).

import Definitions.hex_26.hex_3c.Def_GL2QFT_Circuits_CyclicClock
import Definitions.hex_33.hex_18.Def_ShorAlgorithms_QFT_BitStrings
import Definitions.hex_5d.hex_07.Def_ShorAlgorithms_QFT_Circuit
noncomputable section
open Classical QAlgorithms QAlgorithms.Complexity ShorAlgorithms.QFT
open GL2QFT.Circuits.CyclicClock
namespace GL2QFT.Circuits.CyclicDyadic
abbrev Bits (t : ℕ) := Fin t → Fin 2
def label {t : ℕ} (b : Bits t) : ZMod (order t) := bitsVal b
def frame (w t N : ℕ) (a z : ZMod N) (b : Bits t) := word w t N a z (label b)
def plane (w t N : ℕ) (a z : ZMod N) (v : Bits t → ℂ) : EuclideanSpace ℂ (Qubits (host w t)) :=
  ∑ b : Bits t,star (v b) • ket (frame w t N a z b)
/-- Excess precision absorbs the number of gates, the clock dimension, and the spectator register. -/
def accuracy (w t : ℕ) := 16*(w+t+2)^2
def valid {t : ℕ} : Gate t → Prop | .R _ => True | .S i j => i<j
abbrev Cells := ∀ w t N : ℕ, Gate t → List (Instr (host w t))
def layout (c : Cells) (r : Layers) : Layers := fun w t N =>
  (qftGates t).flatMap (c w t N)++r w t N
end GL2QFT.Circuits.CyclicDyadic


