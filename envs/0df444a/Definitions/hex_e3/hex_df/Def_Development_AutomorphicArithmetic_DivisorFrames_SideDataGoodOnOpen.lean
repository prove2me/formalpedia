-- Prove2me | Definitions.hex_e3.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_SideDataGoodOnOpen
-- name    : Development_AutomorphicArithmetic_DivisorFrames_SideDataGoodOnOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:54:47.712635+00:00
-- url     : https://prove2.me/theorems/e3dfd022-4e58-54f7-84f6-be91b22fa1f9
-- title:
--   Side Data Good On Open
-- statement:
--   Definitions and structural lemmas for Side Data Good On Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SideDataGoodOnOpen.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicArithmetic_DivisorFrames_CramerMatrixBlockTriangularFactor
import Definitions.hex_1d.hex_cc.Def_Development_AutomorphicArithmetic_DivisorFrames_ColMinorMulTriangular
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegularStatement
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMapGenericPointSpecializesStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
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


