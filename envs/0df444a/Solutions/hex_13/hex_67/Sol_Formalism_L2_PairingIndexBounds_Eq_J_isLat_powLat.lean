-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.isLat_powLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:24:48.941596+00:00
-- url     : https://prove2.me/submissions/4504bc2f-9dd8-4253-b253-8a18f16fe538

import Definitions.hex_b6.hex_95.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_LineOfSpans
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Definitions.hex_8e.hex_48.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ZeroInjectionMemFourthPower
import Theorems.hex_30.hex_c5.Thm_Formalism_L2_PairingIndexBounds_Eq_J_putL_mem
import Theorems.hex_ea.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Eq_J_sum_putL
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
variable {n : Type} [Fintype n]
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (ΛM : AddSubgroup (n → ℂ)) (h : IsLat ΛM) (N N' : ℕ) : IsLat (Ker.powLat ΛM N N') := by
  constructor
  · haveI := h.1
    let f : Ker.powLat ΛM N N' → (∀ _ : Fin N' × Fin N, ΛM) := fun x k => ⟨fun τ => x.1 τ k.1 k.2, x.2 k.1 k.2⟩
    have hf : Continuous f := by
      refine continuous_pi fun k => Continuous.subtype_mk (continuous_pi fun τ => ?_) _
      have h1 : Continuous fun z : n → Fin N' → Fin N → ℂ => z τ k.1 k.2 := by fun_prop
      exact h1.comp continuous_subtype_val
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      funext τ i j
      exact congrFun (congrArg Subtype.val (congrFun hxy (i, j))) τ
    exact DiscreteTopology.of_continuous_injective hf hinj
  · rw [eq_top_iff]
    intro z _
    rw [sum_putL N N' z]
    refine Submodule.sum_mem _ fun k _ => ?_
    have h2 : (Submodule.span ℝ (ΛM : Set (n → ℂ))).map ((putL n N N' k).restrictScalars ℝ) ≤
        Submodule.span ℝ ((Ker.powLat ΛM N N' : AddSubgroup (n → Fin N' → Fin N → ℂ)) : Set (n → Fin N' → Fin N → ℂ)) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact Submodule.subset_span (putL_mem ΛM N N' k hy)
    exact h2 ⟨_, by rw [h.2]; trivial, rfl⟩
end Formalism.L2.PairingIndexBounds.Eq.J
