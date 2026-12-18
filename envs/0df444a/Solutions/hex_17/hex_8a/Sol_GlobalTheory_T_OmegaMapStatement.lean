-- Prove2me | solution 1 for GlobalTheory.T.OmegaMapStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:42:12.648688+00:00
-- url     : https://prove2.me/submissions/3e24839a-c96d-4325-a711-7f64bded12c7

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_59.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatementStatement
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_JetMap_mapSt
import Theorems.hex_ad.hex_90.Thm_GlobalTheory_OmegaHT_Transpose_mapSt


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
theorem _root_.solution : GlobalTheory.OmegaHT.MapSt := by
  first | exact @GlobalTheory.OmegaHT.Transpose.mapSt | exact GlobalTheory.OmegaHT.Transpose.mapSt | (intros; apply GlobalTheory.OmegaHT.Transpose.mapSt <;> assumption)
end _root_.GlobalTheory.T
