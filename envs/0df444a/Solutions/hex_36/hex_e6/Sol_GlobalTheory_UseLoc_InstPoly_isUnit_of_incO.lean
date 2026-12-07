-- Prove2me | solution 1 for GlobalTheory.UseLoc.InstPoly.isUnit_of_incO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:23:22.43036+00:00
-- url     : https://prove2.me/submissions/701c712c-122b-452e-8f5e-dac3e71d00db

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.InstPoly
open Polynomial
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.UseLoc.InstPoly
theorem _root_.solution {LL LL' : FinExt l} (h : LL.1 ≤ LL'.1) (x : ↥(OL LL)) (hx : IsUnit (incO h x)) :
    IsUnit x := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [map_zero] at hx
    exact absurd hx not_isUnit_zero
  have hx0' : (x : ↥LL.1) ≠ 0 := fun e => hx0 (Subtype.ext e)
  obtain ⟨u, hu⟩ := hx
  have hinv : IsIntegral ℤ_[l] ((x : ↥LL.1)⁻¹) := by
    have hy : IsIntegral ℤ_[l] (((u⁻¹ : (↥(OL LL'))ˣ) : ↥(OL LL')) : ↥LL'.1) := (((u⁻¹ : (↥(OL LL'))ˣ) : ↥(OL LL'))).2
    have he : IntermediateField.inclusion h ((x : ↥LL.1)⁻¹) = (((u⁻¹ : (↥(OL LL'))ˣ) : ↥(OL LL')) : ↥LL'.1) := by
      rw [map_inv₀]
      have h1 : ((incO h x : ↥(OL LL')) : ↥LL'.1) = IntermediateField.inclusion h (x : ↥LL.1) := rfl
      rw [← h1, ← hu]
      have h2 : ((u : ↥(OL LL')) : ↥LL'.1) * (((u⁻¹ : (↥(OL LL'))ˣ) : ↥(OL LL')) : ↥LL'.1) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      exact inv_eq_of_mul_eq_one_right h2
    rw [← he] at hy
    exact (isIntegral_algHom_iff ((IntermediateField.inclusion h).restrictScalars ℤ_[l])
      (IntermediateField.inclusion h).injective).1 hy
  refine isUnit_iff_exists_inv.2 ⟨⟨(x : ↥LL.1)⁻¹, hinv⟩, Subtype.ext ?_⟩
  show (x : ↥LL.1) * (x : ↥LL.1)⁻¹ = 1
  exact mul_inv_cancel₀ hx0'
end GlobalTheory.UseLoc.InstPoly
