-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.ret_colen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:44:24.463554+00:00
-- url     : https://prove2.me/submissions/0dff4410-0a2e-4ca7-b94f-91b39dab8663

import Definitions.hex_d1.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd
import Definitions.hex_b1.hex_7c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CntCoord
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Definitions.hex_d1.hex_e9.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedAFStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_64.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfPowMul
import Theorems.hex_4a.hex_13.Thm_PositivityTheory_HtPt_Re_hasColen_tn
import Theorems.hex_39.hex_9a.Thm_PositivityTheory_HtPt_Re_tn_char
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_09.hex_4a.Thm_ReciprocityTheory_PGsh_Up_hasColen_map
import Theorems.hex_cc.hex_57.Thm_ReciprocityTheory_PGsh_Up_map_pbE_symm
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
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
namespace PositivityTheory.HtPt.Re
theorem _root_.solution {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R]
    [Algebra R C] {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) {N₁ : Type} [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁]
    {N₂ : Type} [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂]
    (ι₁ : N₁ →+ N) (π₁ : N →+ N₁) (ι₂ : N₂ →+ N) (π₂ : N →+ N₂) (h11 : ∀ y, π₁ (ι₁ y) = y)
    (h22 : ∀ y, π₂ (ι₂ y) = y) (hsum : ∀ x, ι₁ (π₁ x) + ι₂ (π₂ x) = x) (h12 : ∀ y, π₁ (ι₂ y) = 0)
    (h21 : ∀ y, π₂ (ι₁ y) = 0) (hs₁ : ∀ g ∈ AA.carrier, (fun x => g (ι₁ (π₁ x))) ∈ AA.carrier)
    (a b : NNReal)
    (ha : HasColen R v (AA.carrier.map (LinearMap.funLeft R C (ι₁ : N₁ → N))) a)
    (hb : HasColen R v (AA.carrier.map (LinearMap.funLeft R C (ι₂ : N₂ → N))) b) :
    HasColen R v AA.carrier (a ^ Fintype.card N₂ * b ^ Fintype.card N₁) := by
  let e := splitEquiv ι₁ π₁ ι₂ π₂ h11 h22 hsum h12 h21
  have e1 : (fun y : N₁ => e (y, 0)) = ι₁ := by
    funext y
    show ι₁ y + ι₂ 0 = ι₁ y
    simp
  have e2 : (fun y : N₂ => e (0, y)) = ι₂ := by
    funext y
    show ι₁ 0 + ι₂ y = ι₂ y
    simp
  have h := tn_char AA e (fun g hg => by
    convert hs₁ g hg using 3 with x
    exact congrFun e1 _)
  rw [e1, e2] at h
  have h2 := hasColen_tn ha hb
  rw [← h] at h2
  have h3 := hasColen_map v e.symm _ _ h2
  rwa [show AA.carrier.map (LinearMap.funLeft R C (e : N₁ × N₂ → N)) =
    AA.carrier.map (pbE (C := C) (R := R) e : (N → C) →ₗ[R] (N₁ × N₂ → C)) from rfl,
    map_pbE_symm] at h3
end PositivityTheory.HtPt.Re
