-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_ratDiv_90b2969a9db0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:09:09.693341+00:00
-- url     : https://prove2.me/submissions/f1dbf388-d8f6-4a56-b238-edf8f1ddb11f

import Mathlib
import Definitions.hex_54.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Theorems.hex_7a.hex_54.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_cycle_c5687593b92b
import Theorems.hex_d5.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_1ff2acf1daf6
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_db.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_add_of_ratDiv_ne_zero_3d7a72c557d0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (hC3 : CutByEffectiveDivisor.Statement.{0}) (hϖ : Irreducible ϖ)
    {P : Ideal (MRing ι O)} {b : K → ℤ} {f g : MRing ι O} (hD : IsVerticalDivisor P ϖ b f g)
    {cs ch : K → ℕ} {s h : MRing ι O} (hs : IsMultiHomog s cs) (hh : IsMultiHomog h ch) (hsP : s ∉ P)
    (hhP : h ∉ P)
    (hgen : ∀ H, (divCycle P s H ≠ 0 ∨ divCycle P h H ≠ 0) → (C ϖ : MRing ι O) ∉ H →
      IsVerticalDivisor H ϖ b f g)
    (l : List (K → ℤ)) (hP : IsModelOver P (l.length + 1)) :
    cycEval (fun G => vNumL G ((fun k => (cs k : ℤ) - ch k) :: l)) (ratDiv P f g) =
      cycEval (fun W => if (C ϖ : MRing ι O) ∈ W then vNumL W (b :: l)
        else cycEval (fun G => vNumL G l) (ratDiv W f g)) (ratDiv P s h) := by
  have e1 := cut_list hC3 hϖ hD hs hsP (fun H hH => hgen H (Or.inl hH)) l hP
  have e2 := cut_list hC3 hϖ hD hh hhP (fun H hH => hgen H (Or.inr hH)) l hP
  have hr : ratDiv P s h = divCycle P s - divCycle P h := rfl
  have hfg := ratDiv_finite_support P f g
  rw [hr, ← cycEval_sub_cycle _ _ _ (divCycle_finite_support P s) (divCycle_finite_support P h), ← e1, ← e2,
    cycEval_eq_sum hfg, cycEval_eq_sum hfg, cycEval_eq_sum hfg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hG' : ratDiv P f g G ≠ 0 := by simpa using hG
  have hadd := vNumL_add_of_ratDiv_ne_zero hϖ hP hD hG' (fun k => (cs k : ℤ) - ch k)
    (fun k => (ch k : ℤ)) l le_rfl
  have e : ((fun k => (cs k : ℤ) - ch k) + fun k => (ch k : ℤ)) = fun k => (cs k : ℤ) := by
    funext k
    simp
  rw [e] at hadd
  rw [hadd]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR
