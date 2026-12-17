-- Prove2me | Definitions.hex_c8.hex_96.Def_Development_AutomorphicArithmetic_DivisorFrames_HeightChartsCoverPowerTangents
-- name    : Development_AutomorphicArithmetic_DivisorFrames_HeightChartsCoverPowerTangents
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:58:08.978093+00:00
-- url     : https://prove2.me/theorems/c8961fb4-2d24-514e-ac68-5ba785f152b6
-- title:
--   Height Charts Cover Power Tangents
-- statement:
--   Definitions and structural lemmas for Height Charts Cover Power Tangents, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HeightChartsCoverPowerTangents.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_75.hex_65.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentCombinationTransitivity
import Definitions.hex_f9.hex_8e.Def_Development_AutomorphicArithmetic_DivisorFrames_CutLatticeNormBound
import Definitions.hex_8b.hex_45.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentBasisChangeTorsionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame


