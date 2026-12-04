-- Prove2me | solution 1 for PositivityTheory.RL.Up.linePos_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:31:27.740361+00:00
-- url     : https://prove2.me/submissions/1850733f-42e2-430d-9e1e-f636b575e1b6

import Mathlib
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_52.hex_55.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical Real
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Complex MvPolynomial
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {P Q R S : ℕ}
namespace PositivityTheory.RL.Up
theorem _root_.solution (a : Ix P Q) (b : Ix R S) :
    linePos (p := R) (q := S) (r := P) (s := Q) (b, a) = linePos (p := P) (q := Q) (r := R) (s := S) (a, b) := by
  rcases a with a | a <;> rcases b with b | b <;> rfl
end PositivityTheory.RL.Up
