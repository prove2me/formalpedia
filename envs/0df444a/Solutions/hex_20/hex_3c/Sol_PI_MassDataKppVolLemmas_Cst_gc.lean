-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Cst_gc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:37:47.454582+00:00
-- url     : https://prove2.me/submissions/eaf2f14c-062d-4768-b1a4-2ae5dae2e88a

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Theorems.hex_37.hex_e6.Thm_PI_MassDataKppVolLemmas_Cst_apply
import Theorems.hex_d2.hex_18.Thm_PI_MassDataKppVolLemmas_Cst_natCast_apply
import Theorems.hex_bc.hex_2d.Thm_PI_MassDataKppVolLemmas_Cst_sum_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_69.Thm_Formalism_L2_SG_TypedSets_mem_typSet
import Theorems.hex_f0.hex_23.Thm_PI_MassDataKppVolLemmas_Comp_chi_ne
import Theorems.hex_33.hex_27.Thm_PI_MassDataKppVolLemmas_Comp_chi_same
import Theorems.hex_99.hex_0b.Thm_PI_MassDataKppVolLemmas_Comp_one_apply
import Theorems.hex_93.hex_54.Thm_PI_MassDataKppVolLemmas_Comp_sub_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (g1 g2 : ℕ) (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) :
    ((g1 * g2 : ℕ) : Af I.F) * cElt I g1 g2 = 1 - ∑ p : TypP I.F g1 g2, chi I p.1 := by
  classical
  apply FiniteAdeleRing.ext
  intro v
  rw [Comp_mul_apply, Comp_sub_apply, Comp_one_apply, Cst_natCast_apply, Cst_sum_apply, Cst_apply]
  by_cases hv : IsTyped I.F g1 g2 v
  · have hmem : v ∈ typSet I.F g1 g2 := (mem_typSet I.F g1 g2 h1 h2 v).mpr hv
    rw [if_pos hv, mul_zero, Finset.sum_eq_single (⟨v, hmem⟩ : TypP I.F g1 g2)]
    · rw [Comp_chi_same, sub_self]
    · intro b _ hb
      exact Comp_chi_ne I b.1 v (fun h => hb (Subtype.ext h.symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hv, Finset.sum_eq_zero, sub_zero]
    · apply mul_inv_cancel₀
      intro h0
      have : ((g1 * g2 : ℕ) : I.F) = 0 := by
        have h3 : algebraMap I.F (Fv I.F v) ((g1 * g2 : ℕ) : I.F) = 0 := by rw [map_natCast]; exact h0
        exact (algebraMap I.F (Fv I.F v)).injective (by rw [h3, map_zero])
      exact (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero h1 h2)) this
    · intro p _
      refine Comp_chi_ne I p.1 v fun h => hv ?_
      rw [h]
      exact (mem_typSet I.F g1 g2 h1 h2 p.1).mp p.2
end PI.MassDataKppVolLemmas
