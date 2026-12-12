-- Prove2me | Definitions.hex_30.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullDegArcDataAtUniformiser
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullDegArcDataAtUniformiser
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:18:10.955517+00:00
-- url     : https://prove2.me/theorems/30f7d151-65b1-5e19-ac3f-300bb875dd29
-- title:
--   Exists Pull Deg Arc Data At Uniformiser
-- statement:
--   Definitions and structural lemmas for Exists Pull Deg Arc Data At Uniformiser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullDegArcDataAtUniformiser.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_25.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLevelPointsOfLattice
import Definitions.hex_76.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelOKOfIsPullDeg
import Definitions.hex_22.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegCompOfInjective
import Definitions.hex_5a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsPullDegId
import Definitions.hex_08.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsArcDataOfBadReductionFiniteExtension
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionValuation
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
noncomputable section
namespace GlobalTheory.TraitArcMatch
open GlobalTheory.TraitArc GlobalTheory.TauTwist GlobalTheory.ArcBuild GlobalTheory.ArcOfPoint Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {T : CDVR}
end GlobalTheory.TraitArcMatch


