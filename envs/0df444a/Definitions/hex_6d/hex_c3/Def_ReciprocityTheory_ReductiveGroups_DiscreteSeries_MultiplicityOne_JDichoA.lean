-- Prove2me | Definitions.hex_6d.hex_c3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:53:22.558173+00:00
-- url     : https://prove2.me/theorems/6dc3c011-8d5e-544c-9b16-d93ba12bc7b2
-- title:
--   JDicho A
-- statement:
--   Definitions and structural lemmas for JDicho A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoA.lean

import Mathlib
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
def Cj (H : Type*) := H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def toCj (x : H) : Cj H := x
def ofCj (x : Cj H) : H := x
instance : NormedAddCommGroup (Cj H) := inferInstanceAs (NormedAddCommGroup H)
instance instModuleCj : Module ℂ (Cj H) := Module.compHom H (starRingEnd ℂ)
instance : NormedSpace ℂ (Cj H) where
  norm_smul_le c x := by
    show ‖(conj c • ofCj x : H)‖ ≤ ‖c‖ * ‖(ofCj x : H)‖
    rw [norm_smul, Complex.norm_conj]
instance : Inner ℂ (Cj H) := ⟨fun x y => ⟪(ofCj y : H), ofCj x⟫_ℂ⟩
instance : InnerProductSpace ℂ (Cj H) where
  norm_sq_eq_re_inner x := by
    show ‖(ofCj x : H)‖ ^ 2 = RCLike.re ⟪(ofCj x : H), ofCj x⟫_ℂ
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (ofCj x : H)).symm
  conj_inner_symm x y := by
    show conj ⟪(ofCj x : H), ofCj y⟫_ℂ = ⟪(ofCj y : H), ofCj x⟫_ℂ
    exact inner_conj_symm _ _
  add_left x y z := by
    show ⟪(ofCj z : H), ofCj x + ofCj y⟫_ℂ = ⟪(ofCj z : H), ofCj x⟫_ℂ + ⟪(ofCj z : H), ofCj y⟫_ℂ
    exact inner_add_right _ _ _
  smul_left x y r := by
    show ⟪(ofCj y : H), conj r • ofCj x⟫_ℂ = conj r * ⟪(ofCj y : H), ofCj x⟫_ℂ
    exact inner_smul_right _ _ _
instance [CompleteSpace H] : CompleteSpace (Cj H) := inferInstanceAs (CompleteSpace H)
instance [Nontrivial H] : Nontrivial (Cj H) := inferInstanceAs (Nontrivial H)
def opCj (A : H →L[ℂ] H) : Cj H →L[ℂ] Cj H where
  toFun x := toCj (A (ofCj x))
  map_add' x y := A.map_add (ofCj x) (ofCj y)
  map_smul' c x := A.map_smul (conj c) (ofCj x)
  cont := A.continuous
def eCj : Cj H ≃ₗᵢ⋆[ℂ] H where
  toFun := ofCj
  invFun := toCj
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl
end ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace


