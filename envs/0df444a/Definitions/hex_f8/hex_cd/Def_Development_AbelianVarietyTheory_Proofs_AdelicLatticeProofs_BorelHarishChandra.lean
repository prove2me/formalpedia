-- Prove2me | Definitions.hex_f8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandra
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:10.047987+00:00
-- url     : https://prove2.me/theorems/f8cd1f86-fef5-4f09-8c13-1d64fbd402e3
-- title:
--   Borel Harish Chandra
-- statement:
--   Definitions and structural lemmas for Borel Harish Chandra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/BorelHarishChandra.lean

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
namespace GlobalTheory.ClassFin.SiegelBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Type}
def Bdd (F : T → Matrix ι ι ℂ) : Prop := ∃ C : ℝ, ∀ t i j, ‖F t i j‖ ≤ C
end GlobalTheory.ClassFin.SiegelBound


