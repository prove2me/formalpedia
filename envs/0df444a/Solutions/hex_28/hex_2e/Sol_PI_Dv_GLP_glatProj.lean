-- Prove2me | solution 1 for PI.Dv.GLP.glatProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:19:01.526434+00:00
-- url     : https://prove2.me/submissions/e13efbfd-a6da-4bab-b494-a3e61b3e42db

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_6d.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_FinrankIntertw
import Definitions.hex_40.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_IsIntegralTraceOfPow
import Definitions.hex_12.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_MajAtZeroRight
import Definitions.hex_db.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_StarMapTraceOfPowEqOne
import Definitions.hex_43.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_CGIntegral
import Theorems.hex_b3.hex_59.Thm_PI_Dv_GLP_asAlg_eG
import Theorems.hex_8d.hex_a4.Thm_PI_Dv_GLP_cG_integral
import Theorems.hex_1e.hex_22.Thm_PI_Dv_GLP_star_cG
import Theorems.hex_2b.hex_06.Thm_P2M_PI_Dv_GLP_majAt_selfadj__941a67e8f641
import Theorems.hex_79.hex_02.Thm_PI_Dv_GLP_eG_mul_eG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.GLP
open NumberField
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
namespace PI.Dv.GLP
theorem _root_.solution : PI.Dv.GLatProj := by
  intro K _ _ _ _ G _ _ T A ρ hA
  obtain ⟨hgood, hL, hnorm⟩ := hA
  refine ⟨hgood, Fintype.card_pos, ?_, ?_, ?_⟩
  · rw [← map_mul, eG_mul_eG]
  · intro y hy
    rw [asAlg_eG]
    have hz : ∀ x : G, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = ((Fintype.card G : ℕ) : K) * cG T x :=
      fun x => ⟨⟨_, cG_integral T x⟩, rfl⟩
    choose a ha using hz
    have h1 : (((Fintype.card G : ℕ) : 𝓞 K)) • (∑ x : G, cG T x • ρ x) y =
        ∑ x : G, a x • ρ x y := by
      rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul K, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [LinearMap.smul_apply, smul_smul, ← ha, algebraMap_smul]
    rw [h1]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hL x y hy)
  · intro v x y
    rw [asAlg_eG]
    exact majAt_selfadj' A.b A.X v ρ (fun g z => hnorm g v z) (cG T)
      (fun g => star_cG v.embedding T g) x y
end PI.Dv.GLP
