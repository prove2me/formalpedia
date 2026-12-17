-- Prove2me | Definitions.hex_60.hex_07.Def_Development_AutomorphicArithmetic_DivisorFrames_HeightChartsTwoFamilies
-- name    : Development_AutomorphicArithmetic_DivisorFrames_HeightChartsTwoFamilies
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:38:26.069702+00:00
-- url     : https://prove2.me/theorems/60076f89-cb19-55fe-a32c-1ca8585f5c2f
-- title:
--   Height Charts Two Families
-- statement:
--   Definitions and structural lemmas for Height Charts Two Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HeightChartsTwoFamilies.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_75.hex_65.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentCombinationTransitivity
import Definitions.hex_be.hex_43.Def_Development_AutomorphicArithmetic_DivisorFrames_CutLatticeTwoEmbeddingsBound
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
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


