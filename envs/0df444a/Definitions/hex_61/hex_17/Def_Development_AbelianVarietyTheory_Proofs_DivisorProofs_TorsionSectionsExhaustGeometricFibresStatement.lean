-- Prove2me | Definitions.hex_61.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSectionsExhaustGeometricFibresStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSectionsExhaustGeometricFibresStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:02.06276+00:00
-- url     : https://prove2.me/theorems/61170685-d960-5c48-9218-62a793ff5d21
-- title:
--   Torsion Sections Exhaust Geometric Fibres Statement
-- statement:
--   Definitions and structural lemmas for Torsion Sections Exhaust Geometric Fibres Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionSectionsExhaustGeometricFibresStatement.lean

import Mathlib
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSectionsExhaustGeometricFibres
import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
open GlobalTheory.Poinc.Tors


