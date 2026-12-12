-- Prove2me | Definitions.hex_54.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfPullbackChainThroughSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfPullbackChainThroughSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:21:35.742833+00:00
-- url     : https://prove2.me/theorems/5478a190-90dc-5673-a46a-369e91b52bd4
-- title:
--   Line Bundle Iso Of Pullback Chain Through Section
-- statement:
--   Definitions and structural lemmas for Line Bundle Iso Of Pullback Chain Through Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoOfPullbackChainThroughSection.lean

import Mathlib
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroupImports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.LbChain
end GlobalTheory.LbChain


