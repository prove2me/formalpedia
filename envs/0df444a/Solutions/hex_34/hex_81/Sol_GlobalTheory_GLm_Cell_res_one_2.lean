-- Prove2me | solution 2 for GlobalTheory.GLm.Cell.res_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:35:45.691291+00:00
-- url     : https://prove2.me/submissions/c92b7631-2de7-444c-8740-e2f7602aeff5

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Theorems.hex_5e.hex_d5.Thm_GlobalTheory_GLm_ParBasic_par_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Cell
theorem _root_.solution (a b : ℕ) (h₁ : Gn g a) (h₂ : Gn g b) : res a b (fun _ : Gn g (a + b) => (1 : ℂ)) h₁ h₂ = 1 := by
  have hg : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : g.Prime).ne_zero
  rw [res, Finset.sum_boole, (GlobalTheory.GLm.ParBasic.par_basic g a b _ rfl).2.2.2.2.1 h₁ h₂, Nat.cast_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hg)]
end GlobalTheory.GLm.Cell
