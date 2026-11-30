-- Prove2me | solution 1 for Formalism.DivisionValues.commuting_full_eigenspaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:27:01.06247+00:00
-- url     : https://prove2.me/submissions/6158fa61-47bc-4823-b3bc-59cff277a2ea

import Mathlib
import Definitions.hex_74.hex_18.Def_Formalism_QuotientMetricDivisors_EigenRatHermLcv
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_f6.hex_54.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_extSpan_eq_range
import Theorems.hex_0b.hex_2e.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_comm_ext
import Theorems.hex_ff.hex_bc.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_posDef_all
import Theorems.hex_82.hex_4d.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_herm_of_pos
import Theorems.hex_60.hex_43.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_isUnit_of_pos
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_b3.hex_ef.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_adj_matrix
import Theorems.hex_cc.hex_8a.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_comm_of_stable
import Theorems.hex_e7.hex_89.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_map_conjTranspose_twist
import Theorems.hex_ca.hex_e4.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_map_twist_of_mem
import Theorems.hex_b0.hex_7b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_iSup_simEig_top
import Theorems.hex_e3.hex_bc.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_dichotomy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.DivisionValues
open FinitelyNonzeroLinear
namespace Formalism.DivisionValues
theorem _root_.solution : CommFullEig := by
  intro K _ _ _ K0 hK0 v0 hv0 n H hH hpos 𝒯 h𝒯 hcomm hadj Z hZ σ
  obtain ⟨e, hee, heH, h1, h2⟩ := exists_proj hv0 (hpos v0) Z
  have hHh : Hᴴ = H := herm_of_pos hv0 (hpos v0)
  have hHu : IsUnit H := isUnit_of_pos (hpos v0)
  have hadjK : ∀ T ∈ 𝒯, ∃ T' ∈ 𝒯, Tᴴ * H = H * T' := by
    intro T hT
    obtain ⟨T', hT', h⟩ := hadj T hT
    exact ⟨T', hT', adj_matrix h⟩
  have hec := comm_of_stable hHh hHu hadjK hZ heH h1 h2
  have hPD := posDef_all hpos σ
  have hadjC : ∀ T ∈ 𝒯, ∃ T' ∈ 𝒯, (T.map σ)ᴴ * H.map σ = H.map σ * T'.map σ := by
    intro T hT
    obtain ⟨T', hT', h⟩ := hadjK T hT
    refine ⟨T', hT', ?_⟩
    have := congrArg (fun X => X.map σ) h
    simp only [Matrix.map_mul] at this
    rwa [map_conjTranspose_twist, map_twist_of_mem hK0 σ T (h𝒯 T hT)] at this
  have hEE : e.map σ * e.map σ = e.map σ := by rw [← Matrix.map_mul, hee]
  have hEc : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ T ∈ 𝒯, M * T.map σ = T.map σ * M) →
      e.map σ * M = M * e.map σ := fun M hM => comm_ext σ hec M hM
  have hdich := dichotomy σ hPD 𝒯 hadjC (e.map σ) hEE hEc
  refine ⟨{χ | ∀ y ∈ simEig σ 𝒯 χ, e.map σ *ᵥ y = y}, ?_⟩
  rw [extSpan_eq_range Z e h1 h2]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : v ∈ ⨆ χ, simEig σ 𝒯 χ := by
      rw [iSup_simEig_top σ hPD 𝒯 hcomm hadjC]
      exact Submodule.mem_top
    rw [Matrix.mulVecLin_apply]
    induction hv using Submodule.iSup_induction' with
    | mem χ y hy =>
      rcases hdich χ with hS | h0
      · rw [hS y hy]
        exact (le_iSup₂ (f := fun χ (_ : χ ∈ {χ | ∀ y ∈ simEig σ 𝒯 χ, e.map σ *ᵥ y = y}) =>
          simEig σ 𝒯 χ) χ hS) hy
      · rw [h0 y hy]
        exact Submodule.zero_mem _
    | zero =>
      rw [Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [Matrix.mulVec_add]
      exact Submodule.add_mem _ hx hy
  · refine iSup₂_le fun χ hχ => ?_
    intro y hy
    exact LinearMap.mem_range.2 ⟨y, by rw [Matrix.mulVecLin_apply]; exact hχ y hy⟩
end Formalism.DivisionValues
