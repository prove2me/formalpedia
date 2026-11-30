-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.der_mon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:32:04.895794+00:00
-- url     : https://prove2.me/submissions/02e65652-58b0-4bfd-966d-21ab27fd29d7

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_b1.hex_7c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CntCoord
import Definitions.hex_76.hex_01.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaChar
import Definitions.hex_9c.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DetUpdateRowDiagonal
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Theorems.hex_39.hex_93.Thm_PositivityTheory_Xgn_TestGroupPoint_der_one
import Theorems.hex_e1.hex_cf.Thm_PositivityTheory_Xgn_TestGroupPoint_der_mul
import Theorems.hex_c3.hex_52.Thm_PositivityTheory_Xgn_TestGroupPoint_mul_mem_pInt
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_3e.hex_75.Thm_PositivityTheory_HtPt_Ra_monomialCount_prod_pow_mem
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
variable {W : Type} [AddCommGroup W] [Module R W] {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
  {AA : HopfOrder (C := C) R N} {Dv : AA.carrier →ₗ[R] W}
omit [Fact p.Prime] [IsAlgClosed C] [CharZero C]
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (hD : IsDerAt0 _ Dv) (hW : ∀ w : W, (p : R) • w = 0) (X : I → N → C) (hX : ∀ j, X j ∈ AA.carrier)
    (h0 : ∀ j, X j 0 ∈ pInt (C := C) R p) (n : I → ℕ) :
    Dv ⟨_, monomialCount_prod_pow_mem AA X hX n⟩ = 0 ∨ ∃ j, n = Pi.single j 1 := by
  have split : ∀ (n : I → ℕ) j, n j ≠ 0 → (fun y => ∏ i, X i y ^ n i) =
      X j * fun y => ∏ i, X i y ^ (n - Pi.single j 1 : I → ℕ) i := by
    intro n j hj
    funext y
    have e : n = Pi.single j 1 + (n - Pi.single j 1) := by
      funext i
      by_cases h : i = j
      · subst h; simp; omega
      · simp [h]
    conv_lhs => rw [e]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Pi.mul_apply]
    congr 1
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  by_cases hn : n = 0
  · left
    subst hn
    have : (⟨_, monomialCount_prod_pow_mem AA X hX 0⟩ : AA.carrier) = ⟨1, AA.one_mem⟩ :=
      Subtype.ext (funext fun y => by simp)
    rw [this, der_one hD]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
    by_cases hn' : n - Pi.single j 1 = 0
    · right
      refine ⟨j, funext fun i => ?_⟩
      have := congrFun hn' i
      by_cases h : i = j
      · subst h; simp at this hj ⊢; omega
      · simpa [h] using this
    · left
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn'
      refine der_mul hD hW ⟨_, hX j⟩ ⟨_, monomialCount_prod_pow_mem AA X hX (n - Pi.single j 1)⟩ _
        (split n j hj) (h0 j) ?_
      change (fun y => ∏ i, X i y ^ (n - Pi.single j 1 : I → ℕ) i) 0 ∈ _
      rw [split _ i hi]
      exact mul_mem_pInt (monomialCount_prod_pow_mem AA X hX _) (h0 i)
end PositivityTheory.Xgn.TestGroupPoint
