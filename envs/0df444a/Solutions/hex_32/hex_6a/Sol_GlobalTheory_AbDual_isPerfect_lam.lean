-- Prove2me | solution 1 for GlobalTheory.AbDual.isPerfect_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:30.594059+00:00
-- url     : https://prove2.me/submissions/8c542b27-3520-4933-9fe5-cf492588effe

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_ba.hex_42.Thm_GlobalTheory_AbDual_pull_evc
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_AbDual_triv_ev_iff
import Theorems.hex_08.hex_59.Thm_GlobalTheory_AbDual_pull_eq_zero_of_mem
import Theorems.hex_aa.hex_49.Thm_GlobalTheory_AbDual_pull_translDiff
import Theorems.hex_de.hex_bb.Thm_GlobalTheory_AbDual_exists_pull_eq_zero
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_CechPic_lam_one_left
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_CechPic_lam_one_right
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_bb.hex_18.Thm_GlobalTheory_memKL_iff_of_kTriv
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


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
theorem _root_.solution [IsCommMonObj A] {L : LB A.left} (hL : L.IsLB) (hK : Out.KTriv A L) :
    IsPerfect A A (abelian₂ A L) := by
  have hP : (abelian₂ A L).IsLB := LB.isLB_linComb hL _ _
  have e : ∀ (Y : Over S) (a b : Y ⟶ A), evc hP a b = lam (cls L hL) a b := fun Y a b ↦ by
    rw [evc, show cls _ hP = lam (cls L hL) (fst A A) (snd A A) from cls_cube_two hL _ _ hP, pull_lam, lift_fst,
      lift_snd]
  have k : ∀ (T : Over S) (x : T ⟶ A), lam (cls L hL) (fst T A ≫ x) (snd T A) = 0 → x = 1 := fun T x hx ↦ by
    have hD : (Out.translDiff A L x).IsLB := LB.isLB_linComb hL _ _
    obtain ⟨z, rfl⟩ := (memKL_iff_of_kTriv hL hK x).1 fun p ↦ by
      obtain ⟨V, hV, hc⟩ := exists_pull_eq_zero
        (CechPic.pull x.left (cls L hL) - CechPic.pull (1 : T ⟶ A).left (cls L hL)) p
      refine ⟨V, hV, (cls_eq_zero_iff (pull_isLB hD _)).1 ?_⟩
      have e₁ := pull_translDiff hL x hD (fst T A) (snd T A)
      rw [lift_fst_snd, Over.id_left, pull_id] at e₁
      have e₂ : cls _ hD = CechPic.pull (fst T A).left
          (CechPic.pull x.left (cls L hL) - CechPic.pull (1 : T ⟶ A).left (cls L hL)) := by
        rw [e₁, map_sub, ← pull_comp, ← pull_comp, ← Over.comp_left, ← Over.comp_left, MonObj.comp_one,
          ← sub_eq_zero, ← hx, lam]
        abel
      rw [cls_pull hD, e₂, ← pull_comp]
      exact pull_eq_zero_of_mem V (((fst T A).left ⁻¹ᵁ V).ι ≫ (fst T A).left) (fun z ↦ z.2) hc
    rw [toUnit_unique z (toUnit T)]
    rfl
  refine ⟨hP, ?_, ?_, fun T x hx ↦ k T x ?_, fun T x hx ↦ k T x ?_⟩
  · rw [triv_ev_iff hP, e, lam_one_left]
  · rw [triv_ev_iff hP, e, lam_one_right]
  · rwa [triv_ev_iff hP, e] at hx
  · have e' := congrArg (CechPic.pull (lift (snd T A) (fst T A)).left) ((triv_ev_iff hP _ _).1 hx)
    rwa [pull_evc, map_zero, lift_snd_assoc, lift_fst, e, lam_comm] at e'
end GlobalTheory.AbDual
