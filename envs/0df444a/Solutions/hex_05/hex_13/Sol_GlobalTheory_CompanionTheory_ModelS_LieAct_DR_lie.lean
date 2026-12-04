-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.LieAct.DR_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:29:01.355448+00:00
-- url     : https://prove2.me/submissions/02a6ee3b-5afa-4189-9f62-25028f24c6b1

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_46.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeRealLieHom
import Theorems.hex_a4.hex_71.Thm_GlobalTheory_CompanionTheory_ModelS_LieAct_DR_add
import Theorems.hex_35.hex_2e.Thm_GlobalTheory_CompanionTheory_ModelS_LieAct_DR_smul
import Theorems.hex_f2.hex_78.Thm_GlobalTheory_CompanionTheory_ModelS_LieAct_DR_bracket
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.LieAct
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS.LieAct
theorem _root_.solution (n : ℕ) : (∀ X Y : Mat n, DR (X + Y) = DR X + DR Y) ∧
    (∀ (r : ℝ) (X : Mat n), DR ((r : ℂ) • X) = (r : ℂ) • DR X) ∧
    (∀ X Y : Mat n, DR (X * Y - Y * X) = DR X * DR Y - DR Y * DR X) :=
  ⟨DR_add, DR_smul, DR_bracket⟩
end GlobalTheory.CompanionTheory.ModelS.LieAct
