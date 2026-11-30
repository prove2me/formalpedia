-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TRA.rWord_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:01:31.894589+00:00
-- url     : https://prove2.me/submissions/beb49f3c-f236-41ca-8cd4-c9b322b12680

import Definitions.hex_24.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_DerivEntries
import Definitions.hex_40.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IndicatorRholMem
import Definitions.hex_50.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferA
import Definitions.hex_f0.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferB
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_3d.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_EqZeroOfCoef
import Theorems.hex_a8.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_coef_deriv
import Theorems.hex_90.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_act_cpart
import Theorems.hex_6e.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_inner_deriv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f1.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_inG_cpart1
import Theorems.hex_be.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_inG_cpart2
import Theorems.hex_0c.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_inUJ_mul_exp
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TRA
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TRA
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {V : Submodule ℂ D}
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (ι : V ≃ₗ[ℂ] U) (Ψ : Matrix (Fin n) (Fin n) ℂ → (U →L[ℂ] U))
    (hco : ∀ g, inUJ ε g → ∀ v v' : V,
      ⟪((v' : D) : H), σ g ((v : D) : H)⟫_ℂ = ⟪ι v', Ψ g (ι v)⟫_ℂ)
    (L : List (Matrix (Fin n) (Fin n) ℂ)) : ∀ g, inUJ ε g → ∀ v v' : V,
      ⟪ι v', rWord ε L Ψ g (ι v)⟫_ℂ =
        ⟪((v' : D) : H), σ g (((L.map (actM E)).prod (v : D) : D) : H)⟫_ℂ := by
  induction L with
  | nil => intro g hg v v'; exact (hco g hg v v').symm
  | cons Z L ih =>
    intro g hg v v'
    have hR : ∀ X, inG ε X → ⟪ι v', RdV X (rWord ε L Ψ) g (ι v)⟫_ℂ =
        ⟪((v' : D) : H), σ g ((actM E X ((L.map (actM E)).prod (v : D)) : D) : H)⟫_ℂ := by
      intro X hX
      have := inner_deriv (fun t : ℝ => rWord ε L Ψ (g * NormedSpace.exp ((t : ℂ) • X)))
        (fun a b => ⟪((ι.symm a : D) : H),
          σ g ((actM E X ((L.map (actM E)).prod (ι.symm b : D)) : D) : H)⟫_ℂ)
        (fun a b => by
          refine (coef_deriv hσ hD hg hX _ _).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
          have := ih _ (ta_inUJ_mul_exp ε hg hX t) (ι.symm b) (ι.symm a)
          rwa [ι.apply_symm_apply, ι.apply_symm_apply] at this) (ι v') (ι v)
      rwa [ι.symm_apply_apply, ι.symm_apply_apply] at this
    show ⟪ι v', (RdV (cpart1 ε Z) (rWord ε L Ψ) g + Complex.I • RdV (cpart2 ε Z) (rWord ε L Ψ) g) (ι v)⟫_ℂ = _
    rw [_root_.add_apply, _root_.smul_apply, inner_add_right,
      inner_smul_right, hR _ (ta_inG_cpart1 ε Z), hR _ (ta_inG_cpart2 ε Z), List.map_cons,
      List.prod_cons, Module.End.mul_apply, act_cpart (ε := ε) E Z, Submodule.coe_add,
      Submodule.coe_smul, map_add, map_smul, inner_add_right, inner_smul_right]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TRA
