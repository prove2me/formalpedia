-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcGeoFirst_proof_0677421db121
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:39:26.81419+00:00
-- url     : https://prove2.me/submissions/c2390bc4-16ab-4f0d-8d87-075d47420b92

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Theorems.hex_c9.hex_39.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_geoNum_eq_zero_5dfafd3786fd
import Theorems.hex_aa.hex_05.Thm_P2M_GroundTheory_Heights__Heights_degFirst_inr_4b24d8fddd5f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open StackedExceptionalFirstGeometric
namespace GroundTheory.Heights₂.Heights
namespace DualStackedExcGeoFirst
theorem _root_.solution : DualStackedExcGeoFirst.Statement := by
  intro K _ _ i F F' T _ _ b b' a _ hlt hcov hab E hE d _ ⟨j, hj⟩
  exact geoNum_eq_zero hlt hcov hab hE.1.1.2 (i - 1) E d le_rfl ⟨j, by rw [hj, degFirst_inr]⟩
end DualStackedExcGeoFirst
end GroundTheory.Heights₂.Heights
