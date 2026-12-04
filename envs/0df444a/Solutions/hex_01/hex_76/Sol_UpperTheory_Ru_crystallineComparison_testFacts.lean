-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.testFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:14:46.537228+00:00
-- url     : https://prove2.me/submissions/65bf9b4b-2ebd-4c04-9015-a04f60496b18

import Definitions.hex_cf.hex_a6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFacts
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_b1.hex_d3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFactsAlt
import Theorems.hex_e2.hex_bc.Thm_CrystallineSemistableComparison_RL_aic_limit
import Theorems.hex_97.hex_45.Thm_CrystallineSemistableComparison_RL_dich_comp
import Theorems.hex_e4.hex_ba.Thm_CrystallineSemistableComparison_RL_dich_of_mod
import Theorems.hex_89.hex_0a.Thm_CrystallineSemistableComparison_RL_glue
import Theorems.hex_af.hex_07.Thm_CrystallineSemistableComparison_RL_idem_au
import Theorems.hex_5e.hex_f4.Thm_CrystallineSemistableComparison_RL_int_closed
import Theorems.hex_1e.hex_21.Thm_CrystallineSemistableComparison_RL_loc_aic
import Theorems.hex_3e.hex_7d.Thm_CrystallineSemistableComparison_RL_pow_dvd
import Theorems.hex_b8.hex_22.Thm_CrystallineSemistableComparison_RL_sec_add
import Theorems.hex_e5.hex_dd.Thm_CrystallineSemistableComparison_RL_sec_rules
import Theorems.hex_24.hex_da.Thm_CrystallineSemistableComparison_RL_split_pt
import Theorems.hex_98.hex_36.Thm_CrystallineSemistableComparison_RL_step_comp
import Theorems.hex_7c.hex_0f.Thm_CrystallineSemistableComparison_RL_step_glob
import Theorems.hex_46.hex_3d.Thm_CrystallineSemistableComparison_RL_surj_pass
import Theorems.hex_2b.hex_a6.Thm_CrystallineSemistableComparison_RL_u_complete
import Theorems.hex_cb.hex_48.Thm_CrystallineSemistableComparison_RL_u_tf
import Theorems.hex_e5.hex_f7.Thm_CrystallineSemistableComparison_RL_untilt_valuation_mod_square
import Theorems.hex_b6.hex_42.Thm_CrystallineSemistableComparison_RL_val_of_dich
import Theorems.hex_d2.hex_a0.Thm_CrystallineSemistableComparison_RL_val_pow
import Theorems.hex_9d.hex_58.Thm_CrystallineSemistableComparison_RL_valuation_square_of_valuation_mod
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_80.hex_b5.Thm_GlobalTheory_CompanionTheory_CompDich_dich_comp
import Theorems.hex_01.hex_42.Thm_GlobalTheory_CompanionTheory_DichMod_dich_of_mod
import Theorems.hex_3f.hex_ae.Thm_GlobalTheory_CompanionTheory_Idem_val_of_dich
import Theorems.hex_6f.hex_20.Thm_GlobalTheory_CompanionTheory_NewtonStep_step_comp
import Theorems.hex_be.hex_96.Thm_GlobalTheory_CompanionTheory_PowComp_val_pow
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
private theorem val_aic {S : Type} [CommRing S] (ϖ : S) [IsAdicComplete (Ideal.span {ϖ}) S]
    (hnz : ϖ ∈ nonZeroDivisors S) (h0 : Val0 (S ⧸ Ideal.span {ϖ ^ 2})) (ha : Aic (S ⧸ Ideal.span {ϖ ^ 2})) :
    Val ϖ ∧ Aic S := by
  have hj : ϖ ∈ (⊥ : Ideal S).jacobson :=
    IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self ϖ)
  have hjb : ∀ J : Ideal S, Ideal.Quotient.mk J ϖ ∈ (⊥ : Ideal (S ⧸ J)).jacobson := by
    intro J
    rw [Ideal.mem_jacobson_bot]
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    simpa using (Ideal.mem_jacobson_bot.1 hj z).map (Ideal.Quotient.mk J)
  have hd : ∀ P : Ideal S, P.IsPrime → Dich (Ideal.Quotient.mk (compI P) ϖ) := fun P hP =>
    RL.dich_of_mod _ (hjb _) (RL.valuation_square_of_valuation_mod ϖ h0 P hP)
  have hv : Val ϖ := RL.val_of_dich ϖ fun m hm => hd m hm.isPrime
  refine ⟨hv, RL.aic_limit ϖ (RL.step_glob ϖ fun m hm => ?_) (RL.pow_dvd ϖ hnz hv)⟩
  refine RL.step_comp _ (hjb _) ((RL.dich_comp ϖ m hm.isPrime).2 hnz) (hd m hm.isPrime) ?_
  refine (RL.surj_pass (Ideal.Quotient.lift (Ideal.span {ϖ ^ 2})
    ((Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk (compI m) ϖ ^ 2})).comp (Ideal.Quotient.mk (compI m))) ?_)
    (Ideal.Quotient.lift_surjective_of_surjective _ _
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))).1 ha
  intro a ha'
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
  simp only [RingHom.comp_apply, map_mul, map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
private theorem splits {T : Type} [CommRing T] (ha : Aic T) (hl : Loc T) (Y : Scheme.{0})
    (f : Y ⟶ Spec (CommRingCat.of T)) (he : Etale f) (hs : Surjective f) : ∃ s, s ≫ f = 𝟙 _ := by
  obtain ⟨h0, hm, h1⟩ := RL.sec_rules Y f
  exact h1 (RL.glue (SecOn f) h0 (fun e e' _ _ h => hm e e' h)
    (fun e e' h₁ h₂ h₃ => RL.sec_add Y f e e' h₁ h₂ h₃) fun m hm' => RL.split_pt ha hl Y f he hs m hm')
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    UpperTheory.Ru.crystallineComparison.TestFacts := by
  intro l _ A hA
  obtain ⟨ϖ, hϖ, h0, ha⟩ := RL.untilt_valuation_mod_square A hA
  have hl : (l : A.U) ∈ nonZeroDivisors A.U := (RL.u_tf A).1
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  haveI : IsAdicComplete (Ideal.span {ϖ}) A.U :=
    (RL.val_pow ϖ l hl0).2 (by rw [hϖ]; exact RL.u_complete A)
  have hnz : ϖ ∈ nonZeroDivisors A.U := by
    have h : ϖ ^ (l - 1) * ϖ ∈ nonZeroDivisors A.U := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0), hϖ]
      exact hl
    exact (mul_mem_nonZeroDivisors.1 h).2
  obtain ⟨hv, hU⟩ := val_aic ϖ hnz h0 ha
  have hvl : Val (l : A.U) := by
    rw [← hϖ]
    exact (RL.val_pow ϖ l hl0).1.2 hv
  obtain ⟨hL, hLg⟩ := (RL.loc_aic (l : A.U)).1 hvl
  exact ⟨hl, RL.int_closed _ hl hvl, fun Y f he hs => splits ((RL.loc_aic (l : A.U)).2 hU) hLg Y f he hs,
    fun Y f he hs => splits hU hL Y f he hs, RL.idem_au A⟩
end UpperTheory.Ru.crystallineComparison
