-- Prove2me | Definitions.hex_de.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtAbelianVarietyHomDescent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtAbelianVarietyHomDescent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:38:56.328182+00:00
-- url     : https://prove2.me/theorems/dedd52cc-8e1d-51fa-a47d-edf55875739f
-- title:
--   Exists Finite Ext Abelian Variety Hom Descent
-- statement:
--   Definitions and structural lemmas for Exists Finite Ext Abelian Variety Hom Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtAbelianVarietyHomDescent.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomPairDescendsToFinite
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_ac.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonHomOverAlgebraicClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.HomFinExt
open GlobalTheory.Spread GlobalTheory.HomExtNormal
end GlobalTheory.HomFinExt


