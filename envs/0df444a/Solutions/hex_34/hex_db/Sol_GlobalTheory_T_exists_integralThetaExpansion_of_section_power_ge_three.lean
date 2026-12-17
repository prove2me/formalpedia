-- Prove2me | solution 1 for GlobalTheory.T.exists_integralThetaExpansion_of_section_power_ge_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:45:34.653691+00:00
-- url     : https://prove2.me/submissions/165e2a4a-e890-44b2-bc96-b51802145540

import Mathlib
import Definitions.hex_9f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralThetaExpansionOfSectionPowerGeThre
import Mathlib
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartExpOn
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_6e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralThetaExpansionOfSectionPowerGeThreStatement
import Theorems.hex_28.hex_ad.Thm_GlobalTheory_Mum_SecExp_exists_intFam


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ U : Unif (maximalIdeal R) D A G, ∀ k : ℕ, 3 ≤ k → ∀ s : H0 U.LG.L k, ∃ f : IntFam (maximalIdeal R) D.toPre k, ∀ e : ℕ, U.ExpandsAt e k s f.f := by
  first | exact @GlobalTheory.Mum.SecExp.exists_intFam | exact GlobalTheory.Mum.SecExp.exists_intFam | (intros; apply GlobalTheory.Mum.SecExp.exists_intFam <;> assumption)
end _root_.GlobalTheory.T
