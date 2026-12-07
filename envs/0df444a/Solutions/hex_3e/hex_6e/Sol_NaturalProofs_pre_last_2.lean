-- Prove2me | solution 2 for NaturalProofs.pre_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:13.024089+00:00
-- url     : https://prove2.me/submissions/0c9b5cab-c6d3-44b7-bead-6cd172f4a8ca

module
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
public import Definitions.hex_ab.hex_51.Def_NaturalProofs_Prob
public import Definitions.hex_a6.hex_63.Def_NaturalProofs_GGM
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
open MCircuit
variable (G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool)
theorem solution {n : ℕ} (i : ℕ) (x : Fin n → Bool) :
    pre (i + 1) x (Fin.last i) = (List.ofFn x).getD i false := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
