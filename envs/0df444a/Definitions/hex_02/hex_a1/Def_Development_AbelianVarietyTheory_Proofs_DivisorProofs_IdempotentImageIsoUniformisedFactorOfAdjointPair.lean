-- Prove2me | Definitions.hex_02.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageIsoUniformisedFactorOfAdjointPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageIsoUniformisedFactorOfAdjointPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T03:49:21.955488+00:00
-- url     : https://prove2.me/theorems/02a1b1f2-60fe-52f4-b691-a0d446e95c9d
-- title:
--   Idempotent Image Iso Uniformised Factor Of Adjoint Pair
-- statement:
--   Definitions and structural lemmas for Idempotent Image Iso Uniformised Factor Of Adjoint Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentImageIsoUniformisedFactorOfAdjointPair.lean

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianEndomorphismUniqueOverDegenerationDat
import Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorProjectionAdjointPairStatement
import Definitions.hex_9f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupsAdjointHomPairClosedFormStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum GlobalTheory.MumFam
namespace GlobalTheory.MumIsoAdj
section
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
  {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
end
end GlobalTheory.MumIsoAdj


