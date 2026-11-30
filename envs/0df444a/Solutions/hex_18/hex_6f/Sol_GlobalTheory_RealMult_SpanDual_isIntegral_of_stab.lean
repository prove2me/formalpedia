-- Prove2me | solution 1 for GlobalTheory.RealMult.SpanDual.isIntegral_of_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:30.880128+00:00
-- url     : https://prove2.me/submissions/07f01fcc-c6d6-4ab1-a009-83f37dfa7cc4

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_6b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRealMultiplicationSpan
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open NumberField GlobalTheory.RealMult
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.SpanDual
namespace GlobalTheory.RealMult.SpanDual
theorem _root_.solution {F : Type} [Field F] {n : ℕ} (hn : 0 < n)
    (Λ : Submodule ℤ (Fin n → ℂ)) (e : Fin n → (F →+* ℝ))
    [DiscreteTopology Λ] (hspan : Submodule.span ℝ (Λ : Set (Fin n → ℂ)) = ⊤) (s : F)
    (hs : ∀ l ∈ Λ, (fun j ↦ (e j s : ℂ) * l j) ∈ Λ) : IsIntegral ℤ s := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let φ : F →+* (Fin n → ℂ) := Pi.ringHom fun j ↦ Complex.ofRealHom.comp (e j)
  letI : Module F (Fin n → ℂ) := Module.compHom _ φ
  have hsmul : ∀ (t : F) (z : Fin n → ℂ), t • z = fun j ↦ (e j t : ℂ) * z j := fun _ _ ↦ rfl
  haveI : IsScalarTower ℤ F (Fin n → ℂ) := ⟨fun k x y ↦ by
    funext j
    simp only [hsmul, Pi.smul_apply, zsmul_eq_mul, map_mul, map_intCast]
    push_cast; ring⟩
  haveI : Module.IsTorsionFree F (Fin n → ℂ) := ⟨fun r hr z w hzw ↦ by
    have hr0 : r ≠ 0 := hr.ne_zero
    funext j
    have := congrFun hzw j
    simp only [hsmul] at this
    exact mul_left_cancel₀ (by simpa using (e j).injective.ne hr0 |>.trans_eq (map_zero _)) this⟩
  haveI : IsZLattice ℝ Λ := ⟨hspan⟩
  haveI := ZLattice.module_finite ℝ Λ
  have hfg : Λ.FG := Module.Finite.iff_fg.mp inferInstance
  have hne : Λ ≠ ⊥ := by
    intro h0
    rw [h0, Submodule.bot_coe, Submodule.span_zero_singleton] at hspan
    exact bot_ne_top hspan
  exact isIntegral_of_smul_mem_submodule Λ hne hfg s hs
end GlobalTheory.RealMult.SpanDual
