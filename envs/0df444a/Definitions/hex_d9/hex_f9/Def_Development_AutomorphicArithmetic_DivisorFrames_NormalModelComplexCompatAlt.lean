-- Prove2me | Definitions.hex_d9.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompatAlt
-- name    : Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompatAlt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T07:04:36.26725+00:00
-- url     : https://prove2.me/theorems/d9f9213f-ccae-5157-b394-85fa03d4d98a
-- title:
--   Normal Model Complex Compat Alt
-- statement:
--   Definitions and structural lemmas for Normal Model Complex Compat Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/NormalModelComplexCompatAlt.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsNormalVerticalModel
import Definitions.hex_2c.hex_a4.Def_Development_AutomorphicArithmetic_DivisorFrames_VerticalModelMatchCompat
import Definitions.hex_3a.hex_d9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitAtPowDivFnMapOfReadsOfGReads
import Definitions.hex_6b.hex_8d.Def_Development_AutomorphicArithmetic_DivisorFrames_VerticalDegreeRationalSection
import Definitions.hex_77.hex_46.Def_Development_AutomorphicArithmetic_DivisorFrames_VerticalModelDimensionMatch
import Definitions.hex_a3.hex_61.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompat
import Definitions.hex_05.hex_91.Def_Development_AutomorphicArithmetic_DivisorFrames_PullClassRationalPower
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicArithmetic_DivisorFrames_PdegSmulPower
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical


