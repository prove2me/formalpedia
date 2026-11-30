-- Prove2me | solution 1 for GlobalTheory.AbDual.IsPerfect.swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:55:43.997144+00:00
-- url     : https://prove2.me/submissions/c01c661e-2282-47bc-add1-a70002970b53

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_ba.hex_42.Thm_GlobalTheory_AbDual_pull_evc
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_AbDual_triv_ev_iff
import Theorems.hex_2c.hex_05.Thm_GlobalTheory_AbDual_evc_swap
import Theorems.hex_ab.hex_aa.Thm_GlobalTheory_AbDual_evc_one_right
import Theorems.hex_28.hex_a0.Thm_GlobalTheory_AbDual_evc_one_left
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S : Scheme.{0}} {A B T Y Z : Over S}
variable [GrpObj A] [GrpObj B]
namespace GlobalTheory.AbDual
namespace IsPerfect
theorem _root_.solution {P : LB (A ⊗ B).left} (h : IsPerfect A B P) : IsPerfect B A (swap P) := by
  have hs : (AbDual.swap P).IsLB := pull_isLB h.isLB _
  refine ⟨hs, ?_, ?_, fun T x hx ↦ h.ker_right T x ?_, fun T x hx ↦ h.ker_left T x ?_⟩
  · rw [triv_ev_iff hs, evc_swap h.isLB, evc_one_right h.isLB h.zero_right]
  · rw [triv_ev_iff hs, evc_swap h.isLB, evc_one_left h.isLB h.zero_left]
  · have e := congrArg (CechPic.pull (lift (snd A T) (fst A T)).left) ((triv_ev_iff hs _ _).1 hx)
    rwa [pull_evc, map_zero, lift_fst_assoc, lift_snd, evc_swap h.isLB, ← triv_ev_iff] at e
  · have e := congrArg (CechPic.pull (lift (snd T B) (fst T B)).left) ((triv_ev_iff hs _ _).1 hx)
    rwa [pull_evc, map_zero, lift_snd_assoc, lift_fst, evc_swap h.isLB, ← triv_ev_iff] at e
end IsPerfect
end GlobalTheory.AbDual
