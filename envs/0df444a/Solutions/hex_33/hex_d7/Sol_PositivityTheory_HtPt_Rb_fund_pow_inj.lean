-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.fund_pow_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:27:42.863713+00:00
-- url     : https://prove2.me/submissions/04bed162-b364-48b3-862c-ec630ce49a49

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Theorems.hex_d6.hex_a0.Thm_PositivityTheory_HtPt_Rb_frob_pow_inj
import Theorems.hex_2b.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_toHom_apply
import Theorems.hex_13.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_toHom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (p : ℕ) [Fact p.Prime] {C : Type} [Field C]
    (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] (hv : v.Integers R)
    (hp : v (p : C) < 1) (F : Type) [Field F] [Fintype F] [CharP F p]
    (f : ℕ) (hc : Fintype.card F = p ^ f) (σ : MulChar F R)
    (hσ : ∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) (n m : Fin f)
    (h : σ ^ p ^ (n : ℕ) = σ ^ p ^ (m : ℕ)) : n = m := by
  have hn : ∀ k : ℕ, p ^ k ≠ 0 := fun k => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  refine frob_pow_inj p F f hc n m fun a => toHom_injective v R hv hp F σ hσ ?_
  have := congrArg (fun χ : MulChar F R => χ a) h
  simp only [MulChar.pow_apply' _ (hn _)] at this
  rw [toHom_apply, toHom_apply, map_pow σ, map_pow σ, this]
end PositivityTheory.HtPt.Rb
