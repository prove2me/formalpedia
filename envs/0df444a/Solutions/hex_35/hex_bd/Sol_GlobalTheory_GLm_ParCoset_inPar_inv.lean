-- Prove2me | solution 1 for GlobalTheory.GLm.ParCoset.inPar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:13:33.125168+00:00
-- url     : https://prove2.me/submissions/7b30001c-a124-4f4f-8bdb-5bcb75b4b14f

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_bf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShuffle
import Theorems.hex_b4.hex_d2.Thm_GlobalTheory_GLm_ParCoset_inPar_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ParCoset
open GlobalTheory.FinGL Formalism.L2.DIV Finset
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
namespace GlobalTheory.GLm.ParCoset
theorem _root_.solution {a : ℕ} {x : Gn g n} (hx : InPar a (x : Mt g n)) : InPar a ((x⁻¹ : Gn g n) : Mt g n) := by
  rw [inPar_iff] at *
  rw [Matrix.coe_units_inv]
  haveI := x.invertible
  exact Matrix.blockTriangular_inv_of_blockTriangular hx
end GlobalTheory.GLm.ParCoset
