-- Prove2me | Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelRootsOfUnity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelRootsOfUnity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:09:40.48442+00:00
-- url     : https://prove2.me/theorems/84df1c62-2471-5073-8933-5eb0fb7e0760
-- title:
--   Exists Normal Model Roots Of Unity
-- statement:
--   Definitions and structural lemmas for Exists Normal Model Roots Of Unity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelRootsOfUnity.lean

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_4e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatement
import Definitions.hex_e2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeNonzeroInFunctionField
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
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
open GlobalTheory.GroupBplus GlobalTheory.BplusDescent
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChainPts
end GlobalTheory.ChainPts
end


