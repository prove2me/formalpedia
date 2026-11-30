-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.chebPt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:39:42.142131+00:00
-- url     : https://prove2.me/submissions/ee33db2c-5995-46a4-8ef8-9ab19ccb4306

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_cb.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierGrids

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution (α β : ℝ) (h : α ≤ β) (n : ℕ) (j : Fin (n + 1)) :
    α ≤ Formalism.SA.C.chebPt α β n j ∧ Formalism.SA.C.chebPt α β n j ≤ β := by
  unfold Formalism.SA.C.chebPt
  have h1 := Real.neg_one_le_cos (Real.pi * (j : ℕ) / n)
  have h2 := Real.cos_le_one (Real.pi * (j : ℕ) / n)
  constructor <;> nlinarith
end Formalism.L2.SG.Pf.CarrierSz
