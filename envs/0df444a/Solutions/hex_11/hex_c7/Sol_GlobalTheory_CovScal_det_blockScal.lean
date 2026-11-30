-- Prove2me | solution 1 for GlobalTheory.CovScal.det_blockScal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:11:45.45314+00:00
-- url     : https://prove2.me/submissions/ec9858fa-8e9d-4b76-9983-e1b8dfe35930

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_31.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZlatticeCovolumeEqOfCoprimeScalars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.CovScal
namespace GlobalTheory.CovScal
theorem _root_.solution {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → ℝ) :
    LinearMap.det (blockScal κ d) = ∏ v, d v ^ Fintype.card κ := by
  unfold blockScal
  rw [LinearMap.det_pi]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fintype_fun_eq_card]
end GlobalTheory.CovScal
