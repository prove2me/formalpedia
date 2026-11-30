-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.pt_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:15.308546+00:00
-- url     : https://prove2.me/submissions/437a6d1a-ca61-423d-bcc6-008068c2fba0

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_5e.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsFractionRingOfIntegers
import Definitions.hex_74.hex_4c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FreeOfFg
import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart
import Definitions.hex_95.hex_d5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ChartMatrices
import Theorems.hex_40.hex_87.Thm_PositivityTheory_Xgn_TestGroupPoint_pt_swap
import Theorems.hex_d5.hex_a3.Thm_PositivityTheory_Xgn_TestGroupPoint_pt_tate
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_9c.hex_cc.Thm_PositivityTheory_HtPt_Gb_isFractionRing_of_integers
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



set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω' : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {v : Valuation C NNReal} (hv : v.Integers O) (P : HTPoint C O c κ N V Ω') {g : ℕ}
    (bo : Basis (Fin g) O P.om) :
    ∃ (Hm : Matrix (Fin g) (Ix E N) O) (Eg : Matrix (Ix E N) (Ix E N) O),
      Fintype.card (Ix E N) = g + g ∧ Egᵀ = -Eg ∧
      (∃ Ei : Matrix (Ix E N) (Ix E N) O, Ei * Eg = 1 ∧ Hm * Ei * Hmᵀ = 0) ∧
      (∀ m m', algebraMap O C (Eg m m') = P.e (P.tate (dl m)) (P.tate (dl m'))) ∧
      ∀ m, ∃ h : P.ht (P.tate (dl m)) ∈ P.om, ∀ k, Hm k m = bo.repr ⟨_, h⟩ k := by
  classical
  haveI : IsDomain O := hv.hom_inj.isDomain (algebraMap O C)
  haveI := PositivityTheory.HtPt.Gb.isFractionRing_of_integers hv
  haveI := P.om_lat
  have hinj := hv.hom_inj
  have hsp : ⊤ ≤ Submodule.span C (Set.range fun q : Ix E N =>
      P.ρ (RingOfIntegers.basis E q.2) (P.t q.1)) := by
    rw [← Submodule.span_span_of_tower O C, ← P.free.2.2, P.free.2.1]
  let B : Basis (Ix E N) C V := Basis.mk P.free.1 hsp
  have hBt : ∀ m, P.tate (dl m) = B m := fun m => by rw [pt_tate, Basis.mk_apply]
  have hT : P.T = Submodule.span O (Set.range B) := by rw [Basis.coe_mk, ← P.free.2.2]
  have hB : ∀ q, B q ∈ P.T := fun q => by
    rw [hT]
    exact Submodule.subset_span ⟨q, rfl⟩
  haveI : FiniteDimensional C V := Module.Finite.of_basis B
  have hnd : ∀ x, (∀ y, P.e x y = 0) → x = 0 := fun x hx =>
    P.nondeg x fun y => by rw [pt_swap, hx, neg_zero]
  have hei : Function.Injective (P.e : V →ₗ[C] Module.Dual C V) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hnd x fun y => by rw [hx]; rfl
  have hes := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).1 hei
  have hE : ∀ m m', ∃ r : O, algebraMap O C r = P.e (B m) (B m') := fun m m' => by
    have := hB m'
    rw [← P.perfect] at this
    exact this _ (hB m)
  choose Eg hEg using hE
  choose w hw using fun m => hes (B.coord m)
  have hwT : ∀ m, w m ∈ P.T := fun m => by
    rw [← P.perfect]
    intro x hx
    rw [pt_swap, hw]
    refine neg_mem ?_
    rw [hT] at hx
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hx
    refine ⟨a m, ?_⟩
    simp only [map_sum, LinearMap.map_smul_of_tower, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
    simp [Algebra.smul_def]
  choose Ei hEi using fun m => (Submodule.mem_span_range_iff_exists_fun O).1 (hT ▸ hwT m)
  let bC := bo.extendOfIsLattice C
  have hbC : ∀ (y : P.om) k, bC.repr (y : Ω') k = algebraMap O C (bo.repr y k) := fun y k => by
    have e : (y : Ω') = ∑ j, algebraMap O C (bo.repr y j) • bC j := by
      have := congrArg Subtype.val (bo.sum_repr y)
      rw [Submodule.coe_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [algebraMap_smul, Submodule.coe_smul, Basis.extendOfIsLattice_apply]
    rw [e, bC.repr_sum_self]
  let Hm : Matrix (Fin g) (Ix E N) O := fun k m => bo.repr ⟨P.ht (B m), P.ht_mem _ (hB m)⟩ k
  have hHm : ∀ k m, algebraMap O C (Hm k m) = bC.repr (P.ht (B m)) k := fun k m =>
    (hbC ⟨_, P.ht_mem _ (hB m)⟩ k).symm
  refine ⟨Hm, Matrix.of Eg, ?_, ?_, ⟨Matrix.of Ei, ?_, ?_⟩, fun m m' => by rw [hBt, hBt]; exact hEg m m',
    fun m => ⟨by rw [hBt]; exact P.ht_mem _ (hB m), fun k => by simp only [Hm, hBt]⟩⟩
  · have hsurj : LinearMap.range P.ht = ⊤ := by
      rw [eq_top_iff, ← bC.span_eq, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨x, -, hx⟩ := P.κ_mem _ (bo k).2
      refine ⟨(algebraMap O C κ)⁻¹ • x, ?_⟩
      rw [map_smul, hx, ← algebraMap_smul C κ, inv_smul_smul₀ P.κ_ne]
      exact (Basis.extendOfIsLattice_apply C bo k).symm
    have h1 := LinearMap.finrank_range_add_finrank_ker P.ht
    rw [hsurj, finrank_top, finrank_eq_card_basis bC, finrank_eq_card_basis B, Fintype.card_fin] at h1
    have horth : LinearMap.BilinForm.orthogonal P.e (LinearMap.ker P.ht) = LinearMap.ker P.ht := by
      ext x
      rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker, P.lagr]
      refine forall_congr' fun y => ?_
      rw [LinearMap.mem_ker]
      refine imp_congr_right fun _ => ?_
      change P.e y x = 0 ↔ _
      rw [pt_swap P y x, neg_eq_zero]
    have h2 := LinearMap.BilinForm.finrank_orthogonal (B := P.e) ⟨hnd, P.nondeg⟩ (LinearMap.ker P.ht)
    rw [horth, finrank_eq_card_basis B] at h2
    omega
  · ext m m'
    apply hinj
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, map_neg, hEg]
    exact pt_swap P _ _
  · ext m m'
    apply hinj
    have h := congrArg (fun f : Module.Dual C V => f (B m')) (hw m)
    simp only [← hEi m, map_sum, LinearMap.sum_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
      Basis.coord_apply, Basis.repr_self, ← hEg] at h
    rw [Matrix.mul_apply, map_sum]
    simp only [Matrix.of_apply, map_mul, ← Algebra.smul_def]
    rw [h, Matrix.one_apply, Finsupp.single_apply]
    by_cases hm : m = m'
    · simp [hm]
    · simp [hm, Ne.symm hm]
  · ext k k'
    apply hinj
    let x : V := ∑ m, algebraMap O C (Hm k m) • w m
    have hx : P.e x = (bC.coord k) ∘ₗ P.ht := by
      refine B.ext fun m => ?_
      simp only [x, map_sum, map_smul, hw, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply,
        Basis.repr_self, LinearMap.comp_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp [hHm]
    have h0 : P.ht x = 0 := (P.lagr x).2 fun y hy => by rw [hx, LinearMap.comp_apply, hy, map_zero]
    have h1 := congrArg (fun z => bC.repr z k') h0
    simp only [x, ← hEi, map_sum, map_smul, LinearMap.map_smul_of_tower, Finsupp.coe_finset_sum, Finset.sum_apply,
      map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [Matrix.zero_apply, map_zero, ← h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finsupp.smul_apply, Finsupp.coe_finset_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [hHm k' m', ← algebraMap_smul C (Ei m m'), map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
end PositivityTheory.Xgn.TestGroupPoint
