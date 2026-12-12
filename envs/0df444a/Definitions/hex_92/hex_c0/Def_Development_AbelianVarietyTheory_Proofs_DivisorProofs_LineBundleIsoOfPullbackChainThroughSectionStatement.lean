-- Prove2me | Definitions.hex_92.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfPullbackChainThroughSectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfPullbackChainThroughSectionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:04:13.669184+00:00
-- url     : https://prove2.me/theorems/92c05fc5-d373-532d-bf35-a0c12a8ce87c
-- title:
--   Line Bundle Iso Of Pullback Chain Through Section Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Iso Of Pullback Chain Through Section Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoOfPullbackChainThroughSectionStatement.lean

import Mathlib
import Definitions.hex_54.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfPullbackChainThroughSection
import Mathlib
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


