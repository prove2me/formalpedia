-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.m3mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:50.199171+00:00
-- url     : https://prove2.me/submissions/5c23649a-94e7-4a0d-9bae-3e3ad9c309c5

import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
import Theorems.hex_58.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_multiplication_first_only
import Theorems.hex_65.hex_6a.Thm_Formalism_L2_FormalSeriesBounds_FunEq_coeff_triple_multiplication_single
import Theorems.hex_f7.hex_f7.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_multiplication_frobenius
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_56.hex_50.Thm_Formalism_L2_FormalSeriesBounds_FunEq_index_raise_first
import Theorems.hex_b7.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_multiplication_constantCoeff
import Theorems.hex_5b.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_FunEq_x_le
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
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


section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
private theorem mm_zero_of_vf : V.MM (0 : C) := by
  unfold VF.MM
  rw [AddValuation.map_zero, ← WithTop.coe_zero]
  exact WithTop.coe_lt_top _
private theorem mm_add_character_germs {a b : C} (ha : V.MM a) (hb : V.MM b) : V.MM (a + b) := by
  unfold VF.MM at *
  exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add _ _ _)
private theorem mm_sum_character_germs {ι : Type} (s : Finset ι) (a : ι → C) (h : ∀ i ∈ s, V.MM (a i)) :
    V.MM (∑ i ∈ s, a i) :=
  Finset.sum_induction a (fun x => V.MM x) (fun x y hx hy => mm_add_character_germs hx hy) mm_zero_of_vf h
private theorem mm_mul_ge_zero_right {a b : C} (ha : V.MM a) (hb : V.Ge 0 b) : V.MM (a * b) := by
  unfold VF.MM at *
  unfold VF.Ge at hb
  rw [AddValuation.map_mul]
  have hb' : (0 : WithTop ℝ) ≤ V.v b := by simpa using hb
  exact lt_of_lt_of_le ha (le_add_of_nonneg_right hb')
end Formalism.L2.FormalSeriesBounds.FunEq
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (Y : FBChart C V O dd) (k i : Fin dd) (γ : Fin 2 × Fin dd →₀ ℕ) {G : PS C 3 dd} (hG : IntS V G) :
    V.MM (coeff (ix i V.l γ) (m3 Y.B.G V.l k * G) -
      coeff (Finsupp.single ((0 : Fin 1), i) V.l) (mulL Y.B.G.F V.l k) * coeff (γ.mapDomain (up 2)) G) := by
  classical
  set N := ix i V.l γ with hN
  have hl0 : 0 < V.l := V.l_prime.pos
  have hNi : N ((0 : Fin 3), i) = V.l := by rw [hN, index_raise_first, if_pos rfl]
  have key : ∀ a : Fin 3 × Fin dd →₀ ℕ, a ≤ N → a ≠ Finsupp.single ((0 : Fin 3), i) V.l →
      V.MM (coeff a (m3 Y.B.G V.l k)) := by
    intro a ha hne
    by_cases hz : ∃ s : Fin 3 × Fin dd, s.1 ≠ 0 ∧ a s ≠ 0
    · obtain ⟨s, hs, has⟩ := hz
      rw [triple_multiplication_first_only Y k a s hs has]
      exact mm_zero_of_vf
    · push_neg at hz
      have hx : ∀ j, j ≠ i → a ((0 : Fin 3), j) = 0 := fun j hj => x_le i γ ha j hj
      by_cases hd : V.l ∣ a ((0 : Fin 3), i)
      · have hle : a ((0 : Fin 3), i) ≤ V.l := by
          have := ha ((0 : Fin 3), i)
          rwa [hNi] at this
        have h01 : a ((0 : Fin 3), i) = 0 ∨ a ((0 : Fin 3), i) = V.l := by
          obtain ⟨q, hq⟩ := hd
          rcases q with _ | _ | q
          · left
            simpa using hq
          · right
            simpa using hq
          · exfalso
            have h3 := hq ▸ hle
            nlinarith
        have hext : ∀ c : ℕ, a ((0 : Fin 3), i) = c → a = Finsupp.single ((0 : Fin 3), i) c := by
          intro c hc
          ext ⟨kk, j⟩
          induction kk using Fin.cases with
          | zero =>
            rw [Finsupp.single_apply]
            by_cases hj : j = i
            · subst hj
              rw [if_pos rfl]
              exact hc
            · rw [if_neg (fun h => hj (congrArg Prod.snd h).symm), hx j hj]
          | succ kk' =>
            rw [Finsupp.single_apply, if_neg (fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h).symm)]
            exact hz _ (Fin.succ_ne_zero _)
        rcases h01 with h0 | hL
        · rw [hext 0 h0, Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, triple_multiplication_constantCoeff]
          exact mm_zero_of_vf
        · exact absurd (hext V.l hL) hne
      · exact triple_multiplication_frobenius Y k a ⟨i, hd⟩
  rw [MvPowerSeries.coeff_mul]
  have hx0 : (Finsupp.single ((0 : Fin 3), i) V.l, γ.mapDomain (up 2)) ∈ Finset.HasAntidiagonal.antidiagonal N := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal, hN]
    rfl
  rw [← Finset.add_sum_erase _ _ hx0]
  dsimp only
  rw [coeff_triple_multiplication_single Y k i V.l, add_sub_cancel_left]
  apply mm_sum_character_germs
  intro x hx
  obtain ⟨hne, hxa⟩ := Finset.mem_erase.mp hx
  have hxa' := Finset.HasAntidiagonal.mem_antidiagonal.mp hxa
  have ha : x.1 ≤ N := by
    rw [← hxa']
    exact le_self_add
  have hne1 : x.1 ≠ Finsupp.single ((0 : Fin 3), i) V.l := by
    intro h1
    apply hne
    have h2 : x.2 = γ.mapDomain (up 2) := by
      have h3 := hxa'
      rw [h1, hN] at h3
      unfold ix at h3
      exact add_left_cancel h3
    exact Prod.ext h1 h2
  exact mm_mul_ge_zero_right (key x.1 ha hne1) (hG x.2)
end Formalism.L2.FormalSeriesBounds.FunEq
