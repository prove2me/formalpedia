-- Prove2me | Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelKernelVectorBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelKernelVectorBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:13:00.872663+00:00
-- url     : https://prove2.me/theorems/c0ad6198-e961-5ec0-9376-96e94cff1ae3
-- title:
--   Exists Model Kernel Vector Bundle
-- statement:
--   Definitions and structural lemmas for Exists Model Kernel Vector Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelKernelVectorBundle.lean

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfInjectiveCodimOne
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KernelModif
end GlobalTheory.KernelModif


