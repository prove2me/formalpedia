-- Prove2me | solution 1 for GlobalTheory.CongruentCharacters.eq_of_congruent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:22:46.867273+00:00
-- url     : https://prove2.me/submissions/1d5663a2-2cf4-423e-86c7-d4d6ff87d608

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_35.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RingHomEqOfCongruentIntegralUnramified
import Theorems.hex_c1.hex_74.Thm_GlobalTheory_CongruentCharacters_mm_add
import Theorems.hex_87.hex_a8.Thm_GlobalTheory_CongruentCharacters_mm_neg
import Theorems.hex_37.hex_82.Thm_GlobalTheory_CongruentCharacters_mm_int_mul
import Theorems.hex_7b.hex_51.Thm_GlobalTheory_CongruentCharacters_mm_l
import Theorems.hex_ce.hex_8c.Thm_GlobalTheory_CongruentCharacters_cancel_unit
import Theorems.hex_03.hex_84.Thm_GlobalTheory_CongruentCharacters_pow_sub_pow_factor
import Theorems.hex_7a.hex_fe.Thm_GlobalTheory_CongruentCharacters_eq_zero_of_ge_all
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_dd.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_l_mul
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_natCast
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.CongruentCharacters
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.CongruentCharacters
theorem _root_.solution : ∀ (C : Type) [Field C] (V : VF C) (O : Type) [CommRing O] (d : ℕ), 0 < d → ∀ ε : O, (∃ y, ε * ε - ε = (V.l : O) * y) → (∀ x : O, ∃ y, ε * (x ^ (V.l ^ d) - x) = (V.l : O) * y) → ∀ ψ φ : O →+* C, (∀ x, V.Ge 0 (ψ x)) → (∀ x, V.Ge 0 (φ x)) → V.MM (ψ ε - 1) → (∀ x, V.MM (ψ x - φ x)) → ψ = φ := by
  intro C _ V O _ d hd ε ⟨y, hy⟩ hx ψ φ hψ hφ hε hc
  have hl0 : 0 < V.l := V.l_prime.pos
  obtain ⟨m, hm⟩ : ∃ m, V.l ^ d = m + 1 := ⟨V.l ^ d - 1, by have := pow_pos hl0 d; omega⟩
  have hq : V.MM ((m + 1 : ℕ) : C) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [← hm, pow_succ, Nat.cast_mul]
    exact mm_int_mul (VF.ge_natCast _) mm_l
  have key : ∀ n : ℕ, ∀ x, V.Ge n (ψ x - φ x) := by
    intro n
    induction n with
    | zero => intro x; simpa using (hψ x).sub (hφ x)
    | succ n ih =>
      have hl : ∀ z, V.Ge ((n + 1 : ℕ) : ℝ) ((V.l : C) * (ψ z - φ z)) := fun z => by
        have := (ih z).l_mul
        convert this using 1
        push_cast; ring
      have hδε : V.Ge ((n + 1 : ℕ) : ℝ) (ψ ε - φ ε) := by
        have e1 := congrArg ψ hy
        have e2 := congrArg φ hy
        simp only [map_sub, map_mul, map_natCast] at e1 e2
        apply cancel_unit (u := ψ ε + φ ε - 1)
        · have := mm_add (mm_add hε hε) (mm_neg (hc ε))
          convert this using 1; ring
        · convert hl y using 1
          linear_combination e1 - e2
      intro x
      obtain ⟨z, hz⟩ := hx x
      have e1 := congrArg ψ hz
      have e2 := congrArg φ hz
      simp only [map_sub, map_mul, map_natCast, map_pow, hm] at e1 e2
      obtain ⟨S, hS1, hS2⟩ := pow_sub_pow_factor (hψ x) (hφ x) (hc x) m
      have hS : V.MM S := by
        have := mm_add hS2 (mm_int_mul ((hφ x).pow m) hq)
        convert this using 1; ring
      have ht : V.Ge 0 (φ x ^ (m + 1) - φ x) := ((hφ x).pow _).sub (hφ x)
      apply cancel_unit (u := 1 - S)
      · have := mm_neg hS
        convert this using 1; ring
      apply cancel_unit hε
      have := (VF.Ge.mul_int ht hδε).sub (hl z)
      convert this using 1
      linear_combination ψ ε * hS1 - e1 + e2
  ext x
  exact sub_eq_zero.1 (eq_zero_of_ge_all fun n => key n x)
end GlobalTheory.CongruentCharacters
