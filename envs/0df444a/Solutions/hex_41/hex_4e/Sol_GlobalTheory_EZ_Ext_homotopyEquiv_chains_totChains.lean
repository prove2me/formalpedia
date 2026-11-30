-- Prove2me | solution 1 for GlobalTheory.EZ.Ext.homotopyEquiv_chains_totChains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:35:44.355142+00:00
-- url     : https://prove2.me/submissions/f50f248c-8467-444f-92c5-e0509a666724

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ab.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairPowerSumValue
import Theorems.hex_5a.hex_8a.Thm_GlobalTheory_EZ_Ext_totIso_inv_f
import Theorems.hex_2b.hex_9e.Thm_GlobalTheory_EZ_Ext_diagIso_hom_f
import Theorems.hex_66.hex_f1.Thm_GlobalTheory_EZ_Ext_ev_awO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Ext
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.EZ.Ext
theorem _root_.solution : ∀ (R : Type) [CommRing R] (X : SimplicialObject GlobalTheory.EtC.Spc), (∃ e : HomotopyEquiv (diagCx ((freeBi R).obj X)) (tot ((freeBi R).obj X)), ∀ n : ℕ, e.hom.f n = awF _ n) → ∃ e : HomotopyEquiv ((GlobalTheory.EtC.chains R).obj (GlobalTheory.EtC.bidiag.obj X)) (totChains R X), ∀ n : ℕ, e.hom.f (-(n : ℤ)) = awZ R X n := by
  intro R _ X ⟨e, he⟩
  haveI : (ext2 (dbl ((freeBi R).obj X))).HasTotal (ComplexShape.up ℤ) := hasTotal_biChains R X
  refine ⟨(HomotopyEquiv.ofIso (diagIso R X)).trans ((extHE e).trans
    (HomotopyEquiv.ofIso (totIso (dbl ((freeBi R).obj X))).symm)), fun n => ?_⟩
  change (diagIso R X).hom.f (-(n:ℤ)) ≫ (HomologicalComplex.extendMap e.hom ComplexShape.embeddingDownNat).f (-(n:ℤ)) ≫
    (totIso (dbl ((freeBi R).obj X))).inv.f (-(n:ℤ)) = _
  rw [diagIso_hom_f, HomologicalComplex.extendMap_f _ _ (fN n), he n, totIso_inv_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [awZ, awF]
  congr 1
  simp only [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := ι_invF (dbl ((freeBi R).obj X)) (a : ℕ) (n - a) n (by omega)
  rw [Category.assoc, ev_awO R X n a (by omega)]
  exact (congrArg ((GlobalTheory.EtC.free R).map (awP X n a (n - a)) ≫ ·) h).trans rfl
end GlobalTheory.EZ.Ext
