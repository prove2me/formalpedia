-- Prove2me | Definitions.hex_ec.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueRootOfP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueRootOfP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:09:11.022704+00:00
-- url     : https://prove2.me/theorems/ecf11676-5947-5837-89e8-f53b29731ec1
-- title:
--   Local Chains Glue Root Of P
-- statement:
--   Definitions and structural lemmas for Local Chains Glue Root Of P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueRootOfP.lean

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_20.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinatesMatrixActionFreeModuleStatement
import Definitions.hex_e2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorThroughMonoLocalLiftsStatement
import Definitions.hex_1b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMatrixActionCoordinatesStatement
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
namespace GlobalTheory.ChainDesc
end GlobalTheory.ChainDesc


