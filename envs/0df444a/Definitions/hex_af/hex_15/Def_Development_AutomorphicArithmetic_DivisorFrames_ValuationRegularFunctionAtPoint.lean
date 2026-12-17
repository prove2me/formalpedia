-- Prove2me | Definitions.hex_af.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationRegularFunctionAtPoint
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ValuationRegularFunctionAtPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:12:43.76517+00:00
-- url     : https://prove2.me/theorems/af15c762-92d8-582e-ba69-0beb6a16e208
-- title:
--   Valuation Regular Function At Point
-- statement:
--   Definitions and structural lemmas for Valuation Regular Function At Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ValuationRegularFunctionAtPoint.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointClosureExtension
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


