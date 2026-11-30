-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JSL.jnt_le_help
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:06:57.913096+00:00
-- url     : https://prove2.me/submissions/d5e65c0f-4a73-4616-8468-53836cfb07b8

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JSL
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JSL
theorem _root_.solution {c Cp Q R : ℝ} (hc : c ≤ Cp) (hCp : 0 ≤ Cp) (hQ0 : 0 ≤ Q) (hQR : Q ≤ R) :
    c * Q ≤ Cp * R :=
  (mul_le_mul_of_nonneg_right hc hQ0).trans (mul_le_mul_of_nonneg_left hQR hCp)
end Formalism.MainNotions.GlobalTheoryTheory.JSL
