-- Prove2me | Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:20.566054+00:00
-- url     : https://prove2.me/theorems/cc9ac90b-e77b-5477-bd5e-aaf5928d8e8d
-- title:
--   Adelic Admissible Smul
-- statement:
--   Definitions and structural lemmas for Adelic Admissible Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
namespace GlobalTheory.WeilM.SplitModel
variable {K : Type} [Field K]
def sw (K : Type) [Field K] : (K × K) →ₐ[K] (K × K) := (AlgHom.snd K K K).prod (AlgHom.fst K K K)
@[simp] lemma sw_apply (z : K × K) : sw K z = (z.2, z.1) := rfl
def xi (K : Type) [Field K] : K × K := (1, -1)
def J₁ (K : Type) [Field K] : Matrix Unit Unit (K × K) := 1
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma symp_eq (J : Matrix ι ι (K × K)) (hJ : IsHerm (sw K) J) (x y : Matrix Unit ι (K × K)) :
    symp (sw K) (xi K) (J₁ K) J x y =
      (fun j => (x () j).1) ⬝ᵥ (J.map Prod.fst *ᵥ fun j => (y () j).2) -
      (fun j => (y () j).1) ⬝ᵥ (J.map Prod.fst *ᵥ fun j => (x () j).2) := by
  have h2 : ∀ i j, (J i j).2 = (J j i).1 := fun i j => by rw [← hJ.1 i j]; rfl
  simp only [symp, hTens, Algebra.trace_prod_apply, Algebra.trace_self_apply, xi, J₁, Fintype.sum_unique,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_sum, Prod.snd_sum, sw_apply, dotProduct, mulVec, Matrix.map_apply, h2,
    Finset.mul_sum, Matrix.one_apply_eq, Prod.fst_one, Prod.snd_one]
  rw [sub_eq_add_neg, Finset.sum_comm (f := fun i j => (y () i).1 * ((J i j).1 * (x () j).2)), ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
lemma isUnit_fst (J : Matrix ι ι (K × K)) (hJ : IsHerm (sw K) J) : IsUnit (J.map Prod.fst).det := by
  have := hJ.2.map (RingHom.fst K K)
  rwa [RingHom.map_det] at this
def darb (J : Matrix ι ι (K × K)) (hJ : IsHerm (sw K) J) : Darboux (symp (sw K) (xi K) (J₁ K) J) ι where
  e :=
    { toFun := fun x => (fun j => (x () j).1, J.map Prod.fst *ᵥ fun j => (x () j).2)
      map_add' := fun x y => by
        ext j <;> simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        ext j <;> simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      invFun := fun p => Matrix.of fun _ j => (p.1 j, ((J.map Prod.fst)⁻¹ *ᵥ p.2) j)
      left_inv := fun x => by
        ext i j
        · rfl
        · simp [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_fst J hJ)]
      right_inv := fun p => by
        ext j
        · rfl
        · show ((J.map Prod.fst) *ᵥ ((J.map Prod.fst)⁻¹ *ᵥ p.2)) j = p.2 j
          simp [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_fst J hJ)] }
  form := fun x y => symp_eq J hJ x y
def g₁ (J : Matrix ι ι (K × K)) : UG (sw K) J →* GL ι K :=
  (Matrix.GeneralLinearGroup.map (RingHom.fst K K)).comp (UG (sw K) J).subtype
def om (lam : Kˣ →* ℂ) (J : Matrix ι ι (K × K)) : UG (sw K) J →* Module.End ℂ ((ι → K) → ℂ) where
  toFun g := lam (Matrix.GeneralLinearGroup.det (g₁ J g)) •
    LinearMap.funLeft ℂ ℂ (fun x : ι → K => (((g₁ J g)⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x)
  map_one' := by
    ext φ x; simp [LinearMap.funLeft_apply]
  map_mul' g h := by
    refine LinearMap.ext fun φ => funext fun x => ?_
    simp only [map_mul, _root_.mul_inv_rev, Units.val_mul, LinearMap.smul_apply, Pi.smul_apply,
      LinearMap.funLeft_apply, Module.End.mul_apply, map_smul, smul_eq_mul, mulVec_mulVec]
    ring
lemma om_apply (lam : Kˣ →* ℂ) (J : Matrix ι ι (K × K)) (g : UG (sw K) J) (φ : (ι → K) → ℂ) (x : ι → K) :
    om lam J g φ x = lam (Matrix.GeneralLinearGroup.det (g₁ J g)) *
      φ ((((g₁ J g)⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) := rfl
variable [Invertible (2 : K)]
omit [Invertible (2 : K)] in
lemma herm_one : IsHerm (sw K) (J₁ K) := ⟨fun i j => by simp [J₁], by simp [J₁]⟩
omit [Invertible (2 : K)] in
lemma herm_dbl : IsHerm (sw K) (dbl (J₁ K)) := by
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) <;> simp [dbl, J₁, Prod.ext_iff]
  · simp [dbl, J₁, Matrix.det_fromBlocks_zero₂₁]
def lamOf (χ : (K × K)ˣ →* Circle) : Kˣ →* ℂ :=
  Circle.coeHom.comp (χ.comp (Units.map (MonoidHom.inl K K)))
variable [Fintype K]
variable [TopologicalSpace K] [DiscreteTopology K] [IsTopologicalRing K]
omit [Invertible (2 : K)] [Fintype K] [TopologicalSpace K] [DiscreteTopology K] [IsTopologicalRing K] in
lemma om_comm (lam lam' : Kˣ →* ℂ) (g h : UG (sw K) (J₁ K)) : Commute (om lam (J₁ K) g) (om lam' (J₁ K) h) := by
  refine LinearMap.ext fun φ => funext fun x => ?_
  simp only [Module.End.mul_apply, om_apply, mulVec_mulVec]
  have : ∀ M N : Matrix Unit Unit K, M * N = N * M := fun M N => by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  rw [this]; ring
end GlobalTheory.WeilM.SplitModel
namespace GlobalTheory.WeilM.SplitModel
end GlobalTheory.WeilM.SplitModel
end
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
namespace GlobalTheory.WeilM.SiegelModel
section Alg
variable {R : Type} [CommRing R] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
variable [Invertible (2 : R)]
end Alg
section Forms
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
def HasDiagForm (C : TestClass R) (κ : Type) [Fintype κ] : Prop :=
  ∃ l ∈ C.adm (κ ⊕ κ), (∃ φ ∈ C.sp (κ ⊕ κ), l φ ≠ 0) ∧ ∀ φ ∈ C.sp (κ ⊕ κ), ∀ (φ' : (κ ⊕ κ → R) → ℂ) (a : κ → R),
    (∀ u, φ' (Sum.elim u u) = φ (Sum.elim (u + a) (u + a))) → l φ' = l φ
end Forms
section RankZero
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
def darbZero (ξ : E) (JA : Matrix α α E) (JB : Matrix β β E) (κ : Type) [Fintype κ] [IsEmpty κ] [IsEmpty (α × β)] :
    Darboux (R := R) (symp c ξ JA JB) κ :=
  haveI : Subsingleton (Matrix α β E) := ⟨fun _ _ => by ext i j; exact isEmptyElim (i, j)⟩
  { e := LinearEquiv.ofSubsingleton _ _
    form := fun w w' => by
      rw [Subsingleton.elim w 0]
      simp [symp, hTens, dotProduct] }
def detOm (lam : Eˣ →* Circle) (J : Matrix β β E) (X : Type) : UG c J →* Module.End ℂ (X → ℂ) :=
  (algebraMap ℂ (Module.End ℂ (X → ℂ)) : ℂ →* _).comp
    (Circle.coeHom.comp (lam.comp (GeneralLinearGroup.det.comp (UG c J).subtype)))
variable [TopologicalSpace R] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology R E] {C : TestClass R}
end RankZero
def argC : ℂˣ →* Circle where
  toFun z := ⟨z / ‖(z : ℂ)‖, by simp [Submonoid.unitSphere, z.ne_zero]⟩
  map_one' := Circle.ext (by simp)
  map_mul' z w := Circle.ext (by
    show ((z * w : ℂˣ) : ℂ) / ‖((z * w : ℂˣ) : ℂ)‖ = z / ‖(z : ℂ)‖ * (w / ‖(w : ℂ)‖)
    simp [mul_div_mul_comm])
end GlobalTheory.WeilM.SiegelModel
end


