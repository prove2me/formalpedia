-- Prove2me | solution 1 for GlobalTheory.TriFrame.readsLieSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:44:10.40495+00:00
-- url     : https://prove2.me/submissions/e8fb4439-7c20-4387-9e49-1398548553cd

import Mathlib
import Definitions.hex_5b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistPullback
import Definitions.hex_8b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsReadLie
import Theorems.hex_d8.hex_40.Thm_GlobalTheory_TriFrame_readsLie
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.VB GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Pull GlobalTheory.FieldPtGlue GlobalTheory.ChainPts
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TriFrame
namespace GlobalTheory.TriFrame
theorem _root_.solution : ReadsLieSt := fun _ _ _ _ _ _ _ _ _ z => readsLie z
end GlobalTheory.TriFrame
