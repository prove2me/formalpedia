-- Prove2me | solution 1 for PI.SchurPlaces.cplxNF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:19:29.111109+00:00
-- url     : https://prove2.me/submissions/20704c1a-e312-40c9-8f80-6718506af9b1

import Mathlib
import Definitions.hex_17.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SpanAtMono
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_06.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CplxNF
import Theorems.hex_56.hex_6b.Thm_PI_SchurPlaces_nfRat
import Theorems.hex_01.hex_68.Thm_PI_SchurPlaces_cplxNF_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.KappaEndpoints Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma
open PI PI.SchurPlaces
open Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SchurPlaces
theorem _root_.solution : CplxNF := cplxNF_of nfRat
end PI.SchurPlaces
