-- Prove2me | Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPresentationCocycleMemBialgebraSymmetrStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPresentationCocycleMemBialgebraSymmetrStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T22:03:33.139764+00:00
-- url     : https://prove2.me/theorems/43134eb3-0ff5-5346-a7de-b2d02bb6ee5b
-- title:
--   Rigidified Presentation Cocycle Mem Bialgebra Symmetr Statement
-- statement:
--   Definitions and structural lemmas for Rigidified Presentation Cocycle Mem Bialgebra Symmetr Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedPresentationCocycleMemBialgebraSymmetrStatement.lean

import Mathlib
import Definitions.hex_0e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPresentationCocycleMemBialgebraSymmetr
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


