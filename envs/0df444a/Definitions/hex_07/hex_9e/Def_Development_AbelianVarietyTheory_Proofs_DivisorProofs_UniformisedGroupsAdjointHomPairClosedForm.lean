-- Prove2me | Definitions.hex_07.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupsAdjointHomPairClosedForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupsAdjointHomPairClosedForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:39:39.154786+00:00
-- url     : https://prove2.me/theorems/079e38c5-70cb-5eda-a1b9-bc6b218f909c
-- title:
--   Uniformised Groups Adjoint Hom Pair Closed Form
-- statement:
--   Definitions and structural lemmas for Uniformised Groups Adjoint Hom Pair Closed Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupsAdjointHomPairClosedForm.lean

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianEndomorphismUniqueOverDegenerationDat
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointEndomorphismsActionUniformisedThick
import Definitions.hex_cd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordFormalEndomorphismAlgebraicStatement
import Definitions.hex_4d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupEndomorphismsAdjointPair
import Definitions.hex_cb.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPullPerm
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumLeftPull
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndDataOfAdj
import Definitions.hex_57.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GAdjSwapComp
import Definitions.hex_5a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductUniformisedGroupsSumDataStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum GlobalTheory.MumFam
namespace GlobalTheory.MumAdj
section
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D D₁ D₂ : DegData R (maximalIdeal R)}
  {A A₁ A₂ : PolAV (Sp (FractionRing R))} {G G₁ G₂ : Over (Sp R)} [GrpObj G] [IsCommMonObj G] [GrpObj G₁] [IsCommMonObj G₁]
  [GrpObj G₂] [IsCommMonObj G₂]
end
end GlobalTheory.MumAdj


