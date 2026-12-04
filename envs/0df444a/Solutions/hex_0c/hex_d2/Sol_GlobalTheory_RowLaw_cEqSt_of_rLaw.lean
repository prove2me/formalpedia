-- Prove2me | solution 1 for GlobalTheory.RowLaw.cEqSt_of_rLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:53.483973+00:00
-- url     : https://prove2.me/submissions/79fe3c48-d703-4858-9a1c-d50705851c06

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_d6.hex_d8.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_sub
import Theorems.hex_40.hex_06.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_smul
import Theorems.hex_f1.hex_80.Thm_GlobalTheory_RowLaw_GaugeDeriv_group_point
import Theorems.hex_9c.hex_28.Thm_GlobalTheory_RowLaw_GaugeDeriv_pderiv_gauge
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_natCast
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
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



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw
open GaugeDeriv
namespace GlobalTheory.RowLaw
theorem _root_.solution (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)]
    (κ : Type) [Fintype κ] (Y : RawChart C d I κ) (R : RLaw Y V) (H : ∀ g, Y.CartHyp V g) : RawChart.CEqSt H := by
  classical
  intro _ g a a' hodd S t ht k hk
  have hne : a' ≠ a := by
    rintro rfl
    simp at hodd
  have hg : g ≠ 1 - g := by
    clear * -
    revert g
    decide
  have hΘ0 : ∀ w : WV I, constantCoeff (upG w.1 (t w.1 w.2)) = 0 := fun w =>
    constantCoeff_subst_zero (fun _ => constantCoeff_X _) ((ht w.1).1 w.2)
  have hsΘ := hasSubst_of_constantCoeff_zero hΘ0
  choose P h0 hi hP hσ using fun g => group_point R (S g) (ht g) hΘ0 (fun _ => rfl)
  obtain ⟨J₁, hJ₁, e₁⟩ := pderiv_gauge R hΘ0 h0 hi hP hg k
  obtain ⟨J₂, hJ₂, e₂⟩ := hσ g k
  refine ⟨_, ⟨(Y.k : C) • (J₁ - J₂), int_smul (VF.ge_natCast _) (int_sub hJ₁ hJ₂), rfl⟩, ?_⟩
  have e₃ : ∑ q : JJ I g, Y.pairK g q k • upG g ((S g).ze (t g) q) = -((Y.k : C) • upG g ((S g).ze (t g) k)) := by
    rw [Finset.sum_eq_single k]
    · simp [RawChart.pairK]
    · intro q _ hq
      simp [RawChart.pairK, hq]
    · simp
  have hk' : Y.OnLf g a a' ⟨1 - g, k⟩ := Or.inr ⟨rfl, hk⟩
  rw [e₃]
  ext μ
  rw [map_sub]
  have hsupp : (∀ w ∈ (μ + Finsupp.single (⟨1 - g, k⟩ : WV I) 1).support, Y.OnLf g a a' w) ↔
      ∀ w ∈ μ.support, Y.OnLf g a a' w := by
    constructor
    · intro h w hw
      apply h
      rw [Finsupp.mem_support_iff] at hw ⊢
      rw [Finsupp.add_apply]
      omega
    · intro h w hw
      rcases Finset.mem_union.1 (Finsupp.support_add hw) with h' | h'
      · exact h w h'
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h')]
        exact hk'
  have hL : ∀ F : MvPowerSeries (WV I) C, coeff μ (toLeaf (fun g => RawChart.cart (H g)) g a a' F) =
      if ∀ w ∈ μ.support, Y.OnLf g a a' w then coeff μ F else 0 := fun F => by
    show (if ∀ w ∈ μ.support, OnLeafV (fun g => RawChart.cart (H g)) g a a' w then coeff μ F else 0) = _
    congr
  have hD : coeff μ (dVar (⟨1 - g, k⟩ : WV I) (Y.hLf g a a')) =
      if ∀ w ∈ μ.support, Y.OnLf g a a' w then coeff μ (pderiv C (⟨1 - g, k⟩ : WV I) Y.hRow) else 0 := by
    show ((μ ⟨1 - g, k⟩ + 1 : ℕ) : C) * Y.hLf g a a' (μ + Finsupp.single (⟨1 - g, k⟩ : WV I) 1) = _
    unfold RawChart.hLf
    by_cases h : ∀ w ∈ μ.support, Y.OnLf g a a' w
    · rw [if_pos h, if_pos (hsupp.2 h), coeff_pderiv, mul_comm]
      push_cast
      rfl
    · rw [if_neg h, if_neg (fun h' => h (hsupp.1 h')), mul_zero]
  rw [hD, hL, hL]
  split_ifs with h
  · have hz : coeff μ (∑ y : I g, (if Y.ty g y = Y.ty (1 - g) k then Y.sg1 (Y.u g y) (Y.u (1 - g) k) else 0) •
        (X (⟨g, y⟩ : WV I) : MvPowerSeries (WV I) C)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [coeff_smul, coeff_X]
      split_ifs with h1 h2
      · exfalso
        rcases h ⟨g, y⟩ (by rw [h2]; simp) with h3 | h3
        · exact hne (hk.symm.trans (h1.symm.trans h3.2))
        · exact hg h3.1
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [RawChart.hRow, Derivation.map_smul, e₁, e₂, subst_smul hsΘ, subst_sub hsΘ]
    simp only [coeff_smul, map_sub, map_add, map_neg, hz]
    ring
  · exact sub_zero _
end GlobalTheory.RowLaw
