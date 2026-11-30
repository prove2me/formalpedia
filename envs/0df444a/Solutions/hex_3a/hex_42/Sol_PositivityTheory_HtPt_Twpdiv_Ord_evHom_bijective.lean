-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpdiv.Ord.evHom_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:43:35.081161+00:00
-- url     : https://prove2.me/submissions/8a78daa1-7765-41a1-8b85-cc99ee1dcc8f

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.PDiv Coalgebra Bialgebra WithConv
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] {A : Subalgebra R (T → R)}
open PositivityTheory.HtPt.Twpdiv.Ord
variable (h : IsHopfOrder A)
variable [Finite T]
namespace PositivityTheory.HtPt.Twpdiv.Ord
theorem _root_.solution [IsDomain R] : Function.Bijective (evHom h) := by
  classical
  have := Fintype.ofFinite T
  obtain ⟨d, hd, hA⟩ := h.full
  let e : T → Ord h := fun t => (equiv h).symm ⟨_, hA (Pi.single t 1)⟩
  have he : ∀ s t, ev h s (e t) = if s = t then d else 0 := fun s t => by
    change d • (Pi.single t (1 : R) : T → R) s = _
    simp [Pi.single_apply]
  constructor
  · intro s t hst
    have h1 : ev h s (e t) = ev h t (e t) := DFunLike.congr_fun (congrArg ofConv hst) (e t)
    rw [he, he, if_pos rfl] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact hd h1.symm
  · intro x
    have h1 : ∑ t, e t = algebraMap R _ d := sep h _ _ fun s => by simp [he]
    obtain ⟨t, ht⟩ : ∃ t, x.ofConv (e t) ≠ 0 := by
      by_contra! H
      have := congrArg x.ofConv h1
      simp [H] at this
      exact hd this.symm
    refine ⟨t, ofConv_injective (AlgHom.ext fun f => ?_)⟩
    have h2 : f * e t = ev h t f • e t := sep h _ _ fun s => by
      by_cases hs : s = t <;> simp [he, hs]
    have h3 := congrArg x.ofConv h2
    rw [map_mul, map_smul, smul_eq_mul] at h3
    exact (mul_right_cancel₀ ht h3).symm
end PositivityTheory.HtPt.Twpdiv.Ord
