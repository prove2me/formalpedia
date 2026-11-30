-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.acyc_rees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:36.556137+00:00
-- url     : https://prove2.me/submissions/597bb395-d2f2-4ebb-8133-9f5e24450096

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_68.hex_03.Thm_GlobalTheory_CompanionTheory_ReesUp_rees_ext
import Theorems.hex_87.hex_9b.Thm_GlobalTheory_CompanionTheory_ReesUp_cv_map
import Theorems.hex_52.hex_69.Thm_GlobalTheory_CompanionTheory_ReesUp_cv_sub
import Theorems.hex_4e.hex_40.Thm_GlobalTheory_CompanionTheory_ReesUp_cv_X_zero
import Theorems.hex_a0.hex_7b.Thm_GlobalTheory_CompanionTheory_ReesUp_cv_X_succ
import Theorems.hex_63.hex_36.Thm_GlobalTheory_CompanionTheory_ReesUp_cv_shift_zero
import Theorems.hex_26.hex_60.Thm_GlobalTheory_CompanionTheory_ReesUp_cv_shift_succ
import Theorems.hex_24.hex_71.Thm_GlobalTheory_CompanionTheory_ReesUp_X_smul_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
namespace GlobalTheory.CompanionTheory.ReesUp
theorem _root_.solution {T T' : C} (i : T ⟶ T') (g : T' ⟶ T') (h : Φ.FAcyc i g) :
    Acyc1 (X : ℤ[X]) (Φ.rees.map i).hom (Φ.rees.map g).hom := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · refine X_smul_eq_zero Φ x fun r => ?_
    have : (cv Φ x r).1 = 0 := h1 (by
      have e : (cv Φ ((Φ.rees.map i).hom x) r).1 = (cv Φ (0 : Φ.rees.obj T') r).1 := by rw [hx]
      rw [cv_map] at e
      exact e.trans (map_zero (F.map i).hom).symm)
    rw [this, smul_zero]
  · have := fun r => h2 r (cv Φ x r).1 (cv Φ x r).2 (by
      have e : (cv Φ ((Φ.rees.map g).hom x) r).1 = (cv Φ x r).1 := by rw [hx]
      rwa [cv_map] at e)
    choose m hm hm' using this
    refine ⟨shiftV Φ fun r => ⟨m r, hm r⟩, rees_ext Φ fun r => ?_⟩
    rw [cv_map]
    cases r with
    | zero =>
      rw [cv_X_zero, cv_shift_zero]
      exact map_zero _
    | succ r =>
      rw [cv_X_succ, cv_shift_succ]
      exact hm' r
  · have := fun r => h3 r (cv Φ x r).1 (cv Φ x r).2
    choose y hy hy' using this
    refine ⟨shiftV Φ fun r => ⟨y r, hy r⟩, rees_ext Φ fun r => ?_⟩
    rw [cv_sub, cv_map]
    cases r with
    | zero =>
      rw [cv_X_zero, cv_shift_zero, map_zero, sub_zero]
    | succ r =>
      rw [cv_X_succ, cv_shift_succ]
      exact hy' r
end GlobalTheory.CompanionTheory.ReesUp
