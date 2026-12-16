-- Prove2me | Definitions.hex_4a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelledSemiAbelianCoverFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelledSemiAbelianCoverFiniteExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:20:54.652034+00:00
-- url     : https://prove2.me/theorems/4a9df29c-1874-519b-8c92-a8de81cb8104
-- title:
--   Exists Labelled Semi Abelian Cover Finite Extension
-- statement:
--   Definitions and structural lemmas for Exists Labelled Semi Abelian Cover Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelledSemiAbelianCoverFiniteExtension.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_a3.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeometricFibreIsoOfTraitUniformisationStatement
import Definitions.hex_f7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedTraitDescentFiniteExtStatement
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionLabelsUniformisedDominatingTraitStatement
import Definitions.hex_e5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionGaloisEquivariantLabelsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


