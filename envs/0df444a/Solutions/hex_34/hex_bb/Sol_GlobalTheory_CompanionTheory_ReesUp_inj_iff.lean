-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.inj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:18:15.424862+00:00
-- url     : https://prove2.me/submissions/098f3b19-a2e7-4888-99bd-f6bef3078f9e

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_f0.hex_31.Thm_GlobalTheory_CompanionTheory_ReesUp_pull_cls
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_CompanionTheory_ReesUp_pull_cocycle
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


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
theorem _root_.solution (F : C ⥤ ModuleCat.{w} R) (G : C' ⥤ C) (j : ℕ) :
    InjUpTo (1 : R) ((Mor.restrict F G).pull j) ↔
      ∀ a, d F j a = 0 → (Mor.restrict F G).pullC j a ∈ (cx (G ⋙ F)).B j → a ∈ (cx F).B j := by
  constructor
  · intro h a ha hb
    have := h ((cx F).cls a ha) (by
      rw [pull_cls F G j a ha (pull_cocycle F G j a ha)]
      exact ((CrystallineSemistableComparison.P.cls_surj _ j).2.1 _ _).2 hb)
    rw [one_smul] at this
    exact ((CrystallineSemistableComparison.P.cls_surj _ j).2.1 _ _).1 this
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ j).1 x
    rw [one_smul]
    rw [pull_cls F G j a ha (pull_cocycle F G j a ha)] at hx
    exact ((CrystallineSemistableComparison.P.cls_surj _ j).2.1 _ _).2 (h a ha (((CrystallineSemistableComparison.P.cls_surj _ j).2.1 _ _).1 hx))
end GlobalTheory.CompanionTheory.ReesUp
