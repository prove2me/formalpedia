-- Prove2me | solution 1 for GlobalTheory.MumAdj.adj_groups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T04:18:25.998488+00:00
-- url     : https://prove2.me/submissions/25409855-ca0f-422d-94d8-c06770653151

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
import Definitions.hex_07.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupsAdjointHomPairClosedForm
import Theorems.hex_4e.hex_9f.Thm_GlobalTheory_MumAdj_exists_linHom
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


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
open GlobalTheory GlobalTheory.MumAdj
namespace GlobalTheory.MumAdj
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D₁ : DegData R (maximalIdeal R)) (A₁ : PolAV (Sp (FractionRing R))) (G₁ : Over (Sp R)) [GrpObj G₁] [IsCommMonObj G₁], IsSemiAbelian G₁ → ∀ (U₁ : Unif (maximalIdeal R) D₁ A₁ G₁) (D₂ : DegData R (maximalIdeal R)) (A₂ : PolAV (Sp (FractionRing R))) (G₂ : Over (Sp R)) [GrpObj G₂] [IsCommMonObj G₂], IsSemiAbelian G₂ → ∀ (U₂ : Unif (maximalIdeal R) D₂ A₂ G₂) (a : D₁.toPre.P.A ⟶ D₂.toPre.P.A) (a' : D₂.toPre.P.A ⟶ D₁.toPre.P.A) (h : D₁.toPre.X →+ D₂.toPre.X) (h' : D₂.toPre.X →+ D₁.toPre.X), Adj (pol D₁) (pol D₂) a a' h h' → ∃ (u : G₁ ⟶ G₂) (u' : G₂ ⟶ G₁), LinHom U₁.toUnifPre U₂.toUnifPre a h' u ∧ LinHom U₂.toUnifPre U₁.toUnifPre a' h u' ∧ GAdj U₁.LG.L U₂.LG.L u u' := fun R _ _ _ hR D₁ A₁ G₁ _ _ hG₁ U₁ D₂ A₂ G₂ _ _ hG₂ U₂ _ _ _ _ H =>
  exists_linHom hR hG₁ hG₂ U₁ U₂ H
end GlobalTheory.MumAdj
