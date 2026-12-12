-- Prove2me | solution 1 for GlobalTheory.AV.GalPow.exists_frob_pow_on_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:23:00.598456+00:00
-- url     : https://prove2.me/submissions/b0f806c6-6c88-40a1-af22-66d6cc5381d8

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_06.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetFixingPointLocallyFiniteType
import Definitions.hex_76.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsFixedFrobeniusPower
import Theorems.hex_e5.hex_9e.Thm_GlobalTheory_AV_GalPow_exists_pow_card_of_finset
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_42.hex_60.Thm_GlobalTheory_PtFin_exists_finset_fix
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.GalPow
namespace GlobalTheory.AV.GalPow
theorem _root_.solution : ∀ (K : Type) [Field K] [Fintype K] (σ : Gal K) (X : Over (Sp K)) (s : Finset (ptOver K (AlgebraicClosure K) ⟶ X)), LocallyOfFiniteType X.hom → ∃ m : ℕ, ∀ x ∈ s, specAut σ ≫ x = specAut (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K) ^ m) ≫ x := by
  classical
  intro K _ _ σ X s hX
  set Φ := FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K) with hΦ
  have hF : ∀ x : ptOver K (AlgebraicClosure K) ⟶ X, ∃ t : Finset (AlgebraicClosure K), ∀ τ : Gal K,
      (∀ a ∈ t, τ a = a) → specAut τ ≫ x = x := fun x =>
    GlobalTheory.PtFin.exists_finset_fix K (AlgebraicClosure K) X hX x
  choose F hF using hF
  obtain ⟨i, hi⟩ := exists_pow_card_of_finset σ (s.biUnion F)
  have hΦi : ∀ a : AlgebraicClosure K, (Φ ^ i) a = a ^ Fintype.card K ^ i := fun a => by
    rw [AlgEquiv.coe_pow, hΦ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  refine ⟨i, fun x hx => ?_⟩
  set τ : Gal K := (Φ ^ i)⁻¹ * σ with hτ
  have hτfix : ∀ a ∈ F x, τ a = a := fun a ha => by
    have h1 := hi a (Finset.mem_biUnion.2 ⟨x, hx, ha⟩)
    rw [hτ, AlgEquiv.mul_apply, h1, ← hΦi]
    exact (Φ ^ i).symm_apply_apply a
  have hτx : specAut τ ≫ x = x := hF x τ hτfix
  have hσ : σ = Φ ^ i * τ := by rw [hτ, mul_inv_cancel_left]
  rw [hσ, specAut_mul, Category.assoc, hτx]
end GlobalTheory.AV.GalPow
