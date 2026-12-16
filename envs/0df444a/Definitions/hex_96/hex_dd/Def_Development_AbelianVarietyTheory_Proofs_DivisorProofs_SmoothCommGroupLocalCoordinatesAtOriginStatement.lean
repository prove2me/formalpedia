-- Prove2me | Definitions.hex_96.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCommGroupLocalCoordinatesAtOriginStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCommGroupLocalCoordinatesAtOriginStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:19:47.722147+00:00
-- url     : https://prove2.me/theorems/96dd9d8c-b3c9-5bde-9a92-6e0d561c6ec3
-- title:
--   Smooth Comm Group Local Coordinates At Origin Statement
-- statement:
--   Definitions and structural lemmas for Smooth Comm Group Local Coordinates At Origin Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothCommGroupLocalCoordinatesAtOriginStatement.lean

import Mathlib
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCommGroupLocalCoordinatesAtOrigin
import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory


