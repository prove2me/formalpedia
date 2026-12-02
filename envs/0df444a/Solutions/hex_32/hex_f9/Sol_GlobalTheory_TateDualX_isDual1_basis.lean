-- Prove2me | solution 1 for GlobalTheory.TateDualX.isDual1_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:39:21.879323+00:00
-- url     : https://prove2.me/submissions/d43ab708-d29a-4db7-90df-264e7e6402e6

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_87.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsUEqCycLL
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousLoc
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTateDualLocalGaloisRepAtPlace
import Theorems.hex_cf.hex_a9.Thm_GlobalTheory_TateDualX_toMat_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.TateDualX
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [Module O V] [IsScalarTower O LL V] {k : ℕ}
namespace GlobalTheory.TateDualX
theorem _root_.solution (b : Basis (Fin k) LL V) (ρ : Representation LL G V)
    (U : G →* Matrix (Fin k) (Fin k) LL)
    (hd : IsDual1 PD (matRep (toMat b ρ)) (matRep U) (dotProductBilin LL LL)) :
    IsDual1 PD ρ (matRep U) ((dotProductBilin LL LL).comp b.equivFun.toLinearMap) := by
  have hM : ∀ g x, b.equivFun (ρ g x) = matRep (toMat b ρ) g (b.equivFun x) := by
    intro g x
    change _ = (toMat b ρ g).mulVec _
    rw [toMat_apply, Basis.equivFun_apply, Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
  refine ⟨fun g x y => ?_, fun x hx => ?_, fun y hy => ?_, ?_⟩
  · change dotProductBilin LL LL (b.equivFun (ρ g x)) (matRep U g y) = _ * dotProductBilin LL LL (b.equivFun x) y
    rw [hM]
    exact hd.1 g (b.equivFun x) y
  · have := hd.2.1 (b.equivFun x) fun y => hx y
    exact b.equivFun.injective (by rw [this, map_zero])
  · refine hd.2.2.1 y fun v => ?_
    have h := hy (b.equivFun.symm v)
    change dotProductBilin LL LL (b.equivFun (b.equivFun.symm v)) y = 0 at h
    rwa [LinearEquiv.apply_symm_apply] at h
  · rw [Module.finrank_fin_fun, Module.finrank_eq_card_basis b, Fintype.card_fin]
end GlobalTheory.TateDualX
