-- Prove2me | solution 1 for GlobalTheory.RaynaudTorsionMap.exists_lim_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:56:03.228147+00:00
-- url     : https://prove2.me/submissions/4af46aae-cf13-4789-8f08-dce43683290e

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Theorems.hex_d8.hex_2a.Thm_GlobalTheory_RaynaudTorsionMap_ptMap_inj
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b2.hex_a3.Thm_GlobalTheory_TangentPow_ptMap_comp_ptMap
import Theorems.hex_b0.hex_09.Thm_GlobalTheory_TorsionCharacter_exists_ptMap
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f1.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_ChPt_algLimSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RaynaudTorsionMap
open GlobalTheory.KernelNoTorsion GlobalTheory.TangentPow GlobalTheory.TorsionCharacter GlobalTheory.HTLat.OmegaRank
namespace GlobalTheory.RaynaudTorsionMap
theorem _root_.solution {p : ℕ} {O A B : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing B]
    [Algebra O B] (hc : IsAdicComplete (Ideal.span {(p : B)}) B)
    (y : ∀ m : ℕ, specO O (B ⧸ Ideal.span {(p : B) ^ m}) ⟶ specO O A)
    (hy : ∀ m : ℕ, ptMap (Ideal.Quotient.factorₐ O (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (p : B) (Nat.le_succ m)))) ≫ y (m + 1) = y m) :
    ∃ Q : specO O B ⟶ specO O A, ∀ m, ptMap (redR p O B m) ≫ Q = y m := by
  choose a ha using fun m => exists_ptMap (y m)
  obtain ⟨L, hL⟩ := ChPt.algLimSt O A B (p : B) hc a (by
    intro m z w hw
    have e := hy m
    rw [ha, ha, ptMap_comp_ptMap] at e
    have e' := congrArg (fun k => k z) (ptMap_inj e)
    exact (congrArg (Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (p : B) (Nat.le_succ m)))) hw).trans e')
  exact ⟨ptMap L, fun m => by rw [ptMap_comp_ptMap, ha, ← hL m]⟩
end GlobalTheory.RaynaudTorsionMap
