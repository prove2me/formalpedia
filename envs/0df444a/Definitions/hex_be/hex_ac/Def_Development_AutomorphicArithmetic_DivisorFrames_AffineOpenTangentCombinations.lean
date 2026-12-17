-- Prove2me | Definitions.hex_be.hex_ac.Def_Development_AutomorphicArithmetic_DivisorFrames_AffineOpenTangentCombinations
-- name    : Development_AutomorphicArithmetic_DivisorFrames_AffineOpenTangentCombinations
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:15:21.206857+00:00
-- url     : https://prove2.me/theorems/beac47bc-744f-5879-a44e-aa9e8781b02e
-- title:
--   Affine Open Tangent Combinations
-- statement:
--   Definitions and structural lemmas for Affine Open Tangent Combinations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AffineOpenTangentCombinations.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_a1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEq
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


