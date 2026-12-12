-- Prove2me | Definitions.hex_c1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationEndomorphismCarriesPeriodPointBala
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationEndomorphismCarriesPeriodPointBala
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:37:27.126283+00:00
-- url     : https://prove2.me/theorems/c177b8a2-3e44-5568-bd53-ba56507935bb
-- title:
--   Uniformisation Endomorphism Carries Period Point Bala
-- statement:
--   Definitions and structural lemmas for Uniformisation Endomorphism Carries Period Point Bala, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationEndomorphismCarriesPeriodPointBala.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformizationEndomorphismOfLinear
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_1d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndDataSymmAndOfOAct
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.UT
noncomputable section
namespace GlobalTheory.Mum.KeepsIota
variable {R : Type} [CommRing R] [IsDomain R]
end GlobalTheory.Mum.KeepsIota
end


