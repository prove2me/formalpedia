-- Prove2me | solution 1 for GlobalTheory.T.OmegaExtensionStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:55:00.968878+00:00
-- url     : https://prove2.me/submissions/8aa17923-0064-45f7-a675-48b674d1b3d2

import Mathlib
import Definitions.hex_39.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaExtensionStatement
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_fc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaExtensionStatementStatement
import Theorems.hex_24.hex_1e.Thm_GlobalTheory_OmegaHT_extSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.OmegaHT.ExtSt := by
  first | exact @GlobalTheory.OmegaHT.extSt | exact GlobalTheory.OmegaHT.extSt | (intros; apply GlobalTheory.OmegaHT.extSt <;> assumption)
end _root_.GlobalTheory.T
