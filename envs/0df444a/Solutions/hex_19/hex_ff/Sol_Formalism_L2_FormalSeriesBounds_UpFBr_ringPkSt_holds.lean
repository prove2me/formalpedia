-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.ringPkSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:58:39.302196+00:00
-- url     : https://prove2.me/submissions/b7743c4e-79e7-46c9-902b-dc2ebd3a1346

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Theorems.hex_f2.hex_21.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_vmOf_l
import Theorems.hex_40.hex_87.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_valTie_vmOf
import Theorems.hex_66.hex_50.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_integers_vmOf
import Theorems.hex_4b.hex_8c.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_not_isUnit_of_mm
import Theorems.hex_ea.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_hausdorff_RR
import Theorems.hex_4a.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_precomplete_RR
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ValuationFitting
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution : RingPkSt := by
  intro C _ _ V hc
  haveI : Fact V.l.Prime := ⟨V.l_prime⟩
  have hl : (V.l : C) ≠ 0 := by
    intro h
    have h1 := V.v_l
    rw [h, AddValuation.map_zero] at h1
    simp at h1
  have hvl : V.MM ((((V.l : ℕ) : V.RR)) : C) := by
    show (0 : WithTop ℝ) < V.v ((((V.l : ℕ) : V.RR)) : C)
    push_cast
    rw [V.v_l]
    exact (WithTop.coe_lt_coe.mpr (zero_lt_one : (0 : ℝ) < 1))
  have hunit : ∀ x : V.RR, ¬ V.MM (x : C) → IsUnit x := by
    intro x hx
    have hx0 : (x : C) ≠ 0 := by
      intro h
      apply hx
      show (0 : WithTop ℝ) < V.v (x : C)
      rw [h, AddValuation.map_zero]
      exact WithTop.coe_lt_top 0
    have hv0 : V.v (x : C) = 0 := by
      have h1 : (0 : WithTop ℝ) ≤ V.v (x : C) := x.2
      have h2 : ¬ (0 : WithTop ℝ) < V.v (x : C) := hx
      exact le_antisymm (not_lt.mp h2) h1
    have hinv : V.Ge 0 ((x : C)⁻¹) := by
      show ((0 : ℝ) : WithTop ℝ) ≤ V.v ((x : C)⁻¹)
      have h3 : V.v ((x : C) * (x : C)⁻¹) = 0 := by
        rw [mul_inv_cancel₀ hx0, AddValuation.map_one]
      rw [AddValuation.map_mul, hv0, zero_add] at h3
      rw [h3]
      rfl
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : C)⁻¹, hinv⟩, ?_⟩
    apply Subtype.ext
    show (x : C) * (x : C)⁻¹ = 1
    exact mul_inv_cancel₀ hx0
  have hloc : IsLocalRing V.RR := IsLocalRing.of_nonunits_add (fun a b ha hb => by
    have ha' : V.MM (a : C) := by
      by_contra h
      exact (mem_nonunits_iff.mp ha) (hunit a h)
    have hb' : V.MM (b : C) := by
      by_contra h
      exact (mem_nonunits_iff.mp hb) (hunit b h)
    exact mem_nonunits_iff.mpr (not_isUnit_of_mm (V := V) (x := a + b)
      (lt_of_lt_of_le (lt_min ha' hb') (V.v.map_add _ _))))
  haveI hcpl : IsAdicComplete (Ideal.span {((V.l : ℕ) : V.RR)}) V.RR :=
    { haus' := (hausdorff_RR (V := V)).haus', prec' := (precomplete_RR (V := V) hc).prec' }
  haveI := hloc
  exact ⟨{ vm := vmOf V
           tie := valTie_vmOf
           int := integers_vmOf
           pos := by
             rw [vmOf_l]
             exact_mod_cast bb_pos V
           lt := by
             rw [vmOf_l]
             exact_mod_cast bb_lt V
           nonunit := not_isUnit_of_mm (V := V) hvl
           cpl := hcpl
           loc := hloc
           alg := (zlHom V.l V.RR).toAlgebra
           mm := fun x hx => (IsLocalRing.mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr (not_isUnit_of_mm hx)) }⟩
end Formalism.L2.FormalSeriesBounds.UpFBr
