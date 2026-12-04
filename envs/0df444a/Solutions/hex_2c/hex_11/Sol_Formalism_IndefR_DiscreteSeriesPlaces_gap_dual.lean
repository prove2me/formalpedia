-- Prove2me | solution 1 for Formalism.IndefR.DiscreteSeriesPlaces.gap_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:33.117164+00:00
-- url     : https://prove2.me/submissions/cfad2f43-5aef-4848-b31f-34468abdfdae

import Definitions.hex_0f.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesPlaces
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Mathlib
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Matrix
open Formalism Formalism.IndefR Formalism.IndefR.DiscreteSeriesPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.DiscreteSeriesPlaces
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ} (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam h) :
    Formalism.QuantumDeterminants.GapAtLeast (fun a => ε (Fin.rev a)) (fun a => -lam (Fin.rev a)) h := by
  intro a b hab
  have := hg (Fin.rev a) (Fin.rev b) hab
  rw [show -lam (Fin.rev a) - -lam (Fin.rev b) = -(lam (Fin.rev a) - lam (Fin.rev b)) by ring, abs_neg]
  exact this
end Formalism.IndefR.DiscreteSeriesPlaces
