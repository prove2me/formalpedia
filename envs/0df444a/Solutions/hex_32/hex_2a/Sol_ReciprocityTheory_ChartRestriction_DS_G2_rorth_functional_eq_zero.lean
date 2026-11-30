-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.rorth_functional_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:58:43.267168+00:00
-- url     : https://prove2.me/submissions/7f027607-e09e-46eb-bd5f-e3da551ca8d5

import Definitions.hex_b6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_RorthFunctionalEqZero
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_4b.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CasimirGapAtNoncompactWeight
import Definitions.hex_7e.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_LayerBound
import Definitions.hex_2f.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_BochIneq
import Definitions.hex_47.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpSlotBound
import Definitions.hex_9f.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_NcVOneDecomp
import Definitions.hex_36.hex_ae.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpEigGap
import Definitions.hex_07.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_Numerics
import Definitions.hex_00.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_KhwEqZeroSharp
import Definitions.hex_6a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RorthFunctionalEqZero
import Theorems.hex_7f.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_G2_khw_lowK_mem
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_b0.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_genSub_eq_iSup_layer
import Theorems.hex_32.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_khw_lowK_mem
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_genSub
import Theorems.hex_b4.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_layer_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hgap : StdGap ε lam) (f : M →ₗ[ℂ] ℂ) (hfV : ∀ v ∈ V, f v = 0)
    (hfd : ∀ a y, f (E a a y) = (lowK ε lam a : ℂ) * f y)
    (hfl : ∀ a b, a < b → ε a = ε b → ∀ y, f (E b a y) = 0) :
    ∀ y ∈ genSub E V, f y = 0 := by
  intro y hy
  rw [genSub_eq_iSup_layer hE hV.2.1,
    Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun _ _ h => layer_mono h)] at hy
  obtain ⟨k, hk⟩ := hy
  set W := layer ε E V k with hW
  have : FiniteDimensional ℂ W := finiteDimensional_layer hV.1 k
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hWK : IsKStableSub ε E W := layer_kStable hE hV.2.1 k
  obtain ⟨u, hu⟩ : ∃ u : W, ∀ w : W, inner ℂ (u : M) (w : M) = f w := by
    refine ⟨(InnerProductSpace.toDual ℂ W).symm
      (LinearMap.toContinuousLinearMap (f.comp W.subtype)), fun w => ?_⟩
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := w)
      (y := LinearMap.toContinuousLinearMap (f.comp W.subtype))
    exact this
  have hsg : ∀ a b, ε a = ε b → adjSign ε a b = 1 := fun a b h => by simp [adjSign, h]
  have hkhw : IsKHWVec ε E (lowK ε lam) (u : M) := by
    refine ⟨fun a => ?_, fun a b hab h => ?_⟩
    · have hz : E a a u - (lowK ε lam a : ℂ) • (u : M) ∈ W :=
        W.sub_mem (hWK a a rfl _ u.2) (W.smul_mem _ u.2)
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
      have key : ∀ z ∈ W, inner ℂ (E a a u - (lowK ε lam a : ℂ) • (u : M)) z = 0 := by
        intro z hz
        rw [inner_sub_left, inner_smul_left, hU a a, hsg a a rfl, one_mul,
          hu ⟨_, hWK a a rfl _ hz⟩, hu ⟨z, hz⟩]
        simp [hfd]
      exact key _ hz
    · have hz : E a b u ∈ W := hWK a b h _ u.2
      rw [← inner_self_eq_zero (𝕜 := ℂ), hU a b, hsg a b h, one_mul]
      exact (hu ⟨_, hWK b a h.symm _ hz⟩).trans (hfl a b hab h _)
  have huV : (u : M) ∈ V := khw_lowK_mem hE hU hV hc hgap (layer_le_genSub k u.2) hkhw
  have hu0 : (u : M) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), hu u]
    exact hfV _ huV
  rw [← hu ⟨y, hk⟩, hu0, inner_zero_left]
end ReciprocityTheory.ChartRestriction.DS.G2
