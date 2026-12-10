-- Prove2me | Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPointwiseOneCocycleOpenCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPointwiseOneCocycleOpenCoverStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T16:32:19.426686+00:00
-- url     : https://prove2.me/theorems/f048d89e-a013-56f9-b5fb-3ac18566bf3e
-- title:
--   Exists Section Pointwise One Cocycle Open Cover Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Pointwise One Cocycle Open Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionPointwiseOneCocycleOpenCoverStatement.lean

import Mathlib
import Definitions.hex_2a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPointwiseOneCocycleOpenCover
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory


