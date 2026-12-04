-- Prove2me | solution 1 for UpperTheory.TP.RP.hasSum_exp_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:32.149782+00:00
-- url     : https://prove2.me/submissions/4b210202-77bc-469d-aaf8-833d0cdaa197

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b4.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_LinDer
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.RealLift
open UpperTheory UpperTheory.TP UpperTheory.TP.RP
variable {σ : Type} [Fintype σ] [DecidableEq σ]
open scoped Matrix.Norms.Operator
namespace UpperTheory.TP.RP
theorem _root_.solution (Y : Matrix σ σ ℂ) (a b : σ) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * (Y ^ n) a b) (NormedSpace.exp Y a b) := by
  have key := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Y
  exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)).hasSum key
end UpperTheory.TP.RP
