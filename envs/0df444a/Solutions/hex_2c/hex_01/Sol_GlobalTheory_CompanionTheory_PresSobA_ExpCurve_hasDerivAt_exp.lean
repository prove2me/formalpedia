-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresSobA.ExpCurve.hasDerivAt_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:59:42.611105+00:00
-- url     : https://prove2.me/submissions/378d4cca-3488-4024-b2f0-b7f93697f9a0

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_5f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivative
import Theorems.hex_ad.hex_de.Thm_GlobalTheory_CompanionTheory_PresSobA_ExpCurve_hasDerivAt_exp_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.ExpCurve
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.PresSobA.ExpCurve
theorem _root_.solution {n : ℕ} (X : Mat n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (expC X s).val) ((expC X t).val * X) t := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  exact hasDerivAt_exp_entry X t i j
end GlobalTheory.CompanionTheory.PresSobA.ExpCurve
