-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coefB_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:16:26.764056+00:00
-- url     : https://prove2.me/submissions/6302f443-278b-4ed8-b68a-85140686f23c

import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_bc.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TensorV
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_ae.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefAInnerEqZero
import Definitions.hex_c6.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefBTensSubKStable
import Theorems.hex_1e.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_khw_le
import Theorems.hex_57.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_casimirK_comm
import Theorems.hex_e7.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_casimirK_khwVec
import Theorems.hex_be.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_exists_khw
import Theorems.hex_fd.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_exists_layer_of_mem_genSub
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_genSub
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_orthogonal_kStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hgap : StdGap ε lam) (C : ℝ) :
    ∃ k : ℕ, ∀ y ∈ genSub E V, ∀ θ : ℝ, θ ≤ C → casimirK ε E y = (θ : ℂ) • y →
      y ∈ layer ε E V k := by
  obtain ⟨K, hK⟩ := coefB_khw_le hE hU hV hc hgap C
  refine ⟨K, fun y hy θ hθ hyθ => ?_⟩
  have hUk := isKUnitary_of_isInfUnitary hU
  obtain ⟨m, hm⟩ := exists_layer_of_mem_genSub hE hV.2.1 hy
  have hfm : FiniteDimensional ℂ (layer ε E V m) := finiteDimensional_layer hV.1 m
  set T : Submodule ℂ M := layer ε E V m ⊓ LinearMap.ker (casimirK ε E - (θ : ℂ) • 1) with hTdef
  have memT : ∀ x, x ∈ T ↔ x ∈ layer ε E V m ∧ casimirK ε E x = (θ : ℂ) • x := by
    intro x
    simp only [T, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
  have hTd : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le inf_le_left
  have hTs : IsKStableSub ε E T := by
    intro a b hab x hx
    rw [memT] at hx ⊢
    refine ⟨layer_kStable hE hV.2.1 m a b hab x hx.1, ?_⟩
    have := congrArg (fun F : Module.End ℂ M => F x) (casimirK_comm ε hE a b hab)
    simp only [Module.End.mul_apply] at this
    rw [this, hx.2, map_smul]
  set T₀ : Submodule ℂ M := T ⊓ layer ε E V K
  have hT0d : FiniteDimensional ℂ T₀ := Submodule.finiteDimensional_of_le inf_le_left
  have hT0s : IsKStableSub ε E T₀ := fun a b hab x hx =>
    ⟨hTs a b hab x hx.1, layer_kStable hE hV.2.1 K a b hab x hx.2⟩
  have hyT : y ∈ T := (memT y).2 ⟨hm, hyθ⟩
  set r := y - T₀.starProjection y
  by_cases hr : r = 0
  · have : y = T₀.starProjection y := sub_eq_zero.1 hr
    rw [this]
    exact (Submodule.starProjection_apply_mem T₀ y).2
  exfalso
  set S : Submodule ℂ M := T ⊓ T₀ᗮ
  have hrS : r ∈ S := ⟨T.sub_mem hyT (Submodule.starProjection_apply_mem T₀ y).1,
    Submodule.sub_starProjection_mem_orthogonal y⟩
  have hSd : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le inf_le_left
  have hSs : IsKStableSub ε E S := fun a b hab x hx =>
    ⟨hTs a b hab x hx.1, orthogonal_kStable hUk hT0s a b hab x hx.2⟩
  have hne : S ≠ ⊥ := by
    intro h
    have := hrS
    rw [h, Submodule.mem_bot] at this
    exact hr this
  obtain ⟨w, hwS, hw0, μ, hμ⟩ := exists_khw hE hUk hSd hSs hne
  have hwT := (memT w).1 hwS.1
  have h1 := casimirK_khwVec ε hE hμ
  rw [hwT.2] at h1
  have h2 : (θ : ℂ) = ((nsq (μ + rhoC ε) - nsq (rhoC ε) : ℝ) : ℂ) := smul_left_injective ℂ hw0 h1
  have h3 : casValK ε μ = θ := by
    have := Complex.ofReal_injective h2
    rw [this]; rfl
  have hwK := hK w (layer_le_genSub m hwT.1) μ hμ (h3 ▸ hθ)
  have hwT0 : w ∈ T₀ := ⟨hwS.1, hwK⟩
  have := Submodule.inner_right_of_mem_orthogonal hwT0 hwS.2
  exact hw0 (inner_self_eq_zero.1 this)
end ReciprocityTheory.ChartRestriction.DS
