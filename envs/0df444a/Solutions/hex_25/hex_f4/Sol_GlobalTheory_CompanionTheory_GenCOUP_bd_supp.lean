-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.bd_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:54:36.089549+00:00
-- url     : https://prove2.me/submissions/5def86b8-e468-4423-a849-d0ae0825bedf

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_6b.hex_d9.Thm_CompanionTheory_D_LK_ann_ne
import Theorems.hex_47.hex_81.Thm_CompanionTheory_D_LK_bd_ne
import Theorems.hex_91.hex_da.Thm_CompanionTheory_D_LK_tri_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution (lev : Fin n → ℕ) (E : Fin n → Fin n → Module.End ℂ V) {x : Cn n V}
    (h : SuppIn (inU lev) x) : SuppIn (inU lev) (bd (allT n) E x) := by
  intro A hA i hi
  rcases bd_ne (allT n) E x A hA with ⟨i', _, h1⟩ | ⟨i', j, k, ht, h1⟩
  · exact h _ (ann_ne h1).2 i (mem_insert_of_mem hi)
  · obtain ⟨h2, h3, h4, h5⟩ := tri_ne h1
    by_cases hk : i = k
    · subst hk
      obtain ⟨-, -, t1, t2, t3⟩ := ht
      have u1 : inU lev i' := h _ h5 i' (mem_insert_self _ _)
      have u2 : inU lev j := h _ h5 j (mem_insert_of_mem (mem_insert_self _ _))
      show lev i.1.1 < lev i.1.2
      rw [t2, t3]
      have : lev i'.1.2 = lev j.1.1 := by rw [t1]
      have u1' : lev i'.1.1 < lev i'.1.2 := u1
      have u2' : lev j.1.1 < lev j.1.2 := u2
      omega
    · exact h _ h5 i (mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨hk, hi⟩)))
end GlobalTheory.CompanionTheory.GenCOUP
