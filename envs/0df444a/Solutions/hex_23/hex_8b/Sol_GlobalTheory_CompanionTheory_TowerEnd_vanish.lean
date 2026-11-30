-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEnd.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:06:25.983063+00:00
-- url     : https://prove2.me/submissions/fcae9061-250f-4a97-8f5a-37fa8ec14c0d

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_e9.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingAlongIdealFiltration
import Theorems.hex_60.hex_05.Thm_GlobalTheory_CompanionTheory_TowerEnd_cl_surj
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_CompanionTheory_TowerEnd_cl_eq_zero
import Theorems.hex_dc.hex_25.Thm_GlobalTheory_CompanionTheory_TowerEnd_d_cl
import Theorems.hex_2a.hex_84.Thm_GlobalTheory_CompanionTheory_TowerEnd_step_zero
import Theorems.hex_4a.hex_f5.Thm_GlobalTheory_CompanionTheory_TowerEnd_exists_primitive
import Theorems.hex_cb.hex_9e.Thm_CrystallineSemistableComparison_CechClassBoundaries_class_zero_eq_zero_iff
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_33.hex_d8.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory.CompanionTheory.TowerEnd
namespace GlobalTheory.CompanionTheory.TowerEnd
theorem _root_.solution {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R} (a : ℕ → IdF A) :
    (∀ k T, (a (k + 1)).S T ≤ (a k).S T) → (∀ T, ∃ k, (a k).S T = ⊥) →
    (∀ k j, Subsingleton (CH.H (sq (a k) (a (k + 1))) j)) → ∀ j, Subsingleton (CH.H (sq (a 0) (IdF.bot A)) j) := by
  intro ha he h j
  have key : ∀ x : CH.H (sq (a 0) (IdF.bot A)) j, x = 0 := by
    intro x
    obtain ⟨f, hf, rfl⟩ := CechClassBoundaries.clsSurj x
    obtain ⟨z, hz, rfl⟩ := cl_surj _ _ f
    have hd : dQ A j z = 0 := by
      rw [d_cl] at hf
      funext s
      exact cl_eq_zero _ _ hf s
    cases j with
    | zero =>
      have hall : ∀ k, Vals (a k) z := by
        intro k
        induction k with
        | zero => exact hz
        | succ k ih => exact step_zero _ _ (h k 0) ih hd
      have h0 : cl (a 0) (IdF.bot A) z hz = 0 := by
        funext s
        obtain ⟨k, hk⟩ := he (s.obj (Fin.last 0))
        have h1 := hall k s
        rw [hk, Ideal.mem_bot] at h1
        apply Subtype.ext
        change Ideal.Quotient.mk _ (val z s) = 0
        rw [h1]
        exact map_zero (Ideal.Quotient.mk _)
      exact (CechClassBoundaries.class_zero_eq_zero_iff _ _).2 h0
    | succ n =>
      obtain ⟨Y, hY, e⟩ := exists_primitive a ha he (fun k => h k (n + 1)) hz hd
      refine (CechClassBoundaries.cls_eq_zero _ _).2 ((CechClassBoundaries.mem_Bs _).2 ⟨cl _ _ Y hY, ?_⟩)
      rw [d_cl]
      subst e
      rfl
  exact ⟨fun x y => (key x).trans (key y).symm⟩
end GlobalTheory.CompanionTheory.TowerEnd
