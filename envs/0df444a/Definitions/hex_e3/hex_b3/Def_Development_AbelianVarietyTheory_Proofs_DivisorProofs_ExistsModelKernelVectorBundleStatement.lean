-- Prove2me | Definitions.hex_e3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelKernelVectorBundleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelKernelVectorBundleStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:33:06.420706+00:00
-- url     : https://prove2.me/theorems/e3b36171-c261-50d5-ab2e-2259d526e3aa
-- title:
--   Exists Model Kernel Vector Bundle Statement
-- statement:
--   Definitions and structural lemmas for Exists Model Kernel Vector Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelKernelVectorBundleStatement.lean

import Mathlib
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelKernelVectorBundle
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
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


