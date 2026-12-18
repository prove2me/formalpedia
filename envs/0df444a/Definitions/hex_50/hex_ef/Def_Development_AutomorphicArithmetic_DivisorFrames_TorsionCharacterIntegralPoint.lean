-- Prove2me | Definitions.hex_50.hex_ef.Def_Development_AutomorphicArithmetic_DivisorFrames_TorsionCharacterIntegralPoint
-- name    : Development_AutomorphicArithmetic_DivisorFrames_TorsionCharacterIntegralPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:08:24.584482+00:00
-- url     : https://prove2.me/theorems/50efed0c-516c-594c-ac54-0109872c8b39
-- title:
--   Torsion Character Integral Point
-- statement:
--   Definitions and structural lemmas for Torsion Character Integral Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TorsionCharacterIntegralPoint.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_36.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCharsStatement
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplitStatement
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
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


