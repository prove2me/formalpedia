-- Prove2me | solution 1 for UpperTheory.V.Loc.admissible_of_bilinear_openSubgroup_galois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:24:50.950339+00:00
-- url     : https://prove2.me/submissions/c002d380-837e-44bb-b8f7-d02aa9b01833

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_83.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfTensorInjStatement
import Definitions.hex_13.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjectiveStatement
import Definitions.hex_dc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0
import Definitions.hex_e3.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmBilin
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits
import Theorems.hex_87.hex_71.Thm_GlobalTheory_Per_FontaineBound_frac_dR
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_Per_FontaineBound_isField_of_tied
import Theorems.hex_43.hex_fc.Thm_GlobalTheory_Per_FontaineBound_linearIndepOn_of_invariant
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_20.hex_4f.Thm_GlobalTheory_RegularRing_eq_top_of_tmul
import Theorems.hex_94.hex_fc.Thm_GlobalTheory_RegularRing_finite_le
import Theorems.hex_74.hex_70.Thm_GlobalTheory_RegularRing_finrank_swap
import Theorems.hex_e1.hex_05.Thm_GlobalTheory_RegularRing_fracInv
import Theorems.hex_53.hex_79.Thm_GlobalTheory_RegularRing_indepB
import Theorems.hex_d7.hex_22.Thm_GlobalTheory_RegularRing_isDomain_of_tied
import Theorems.hex_56.hex_59.Thm_GlobalTheory_RegularRing_isField_of_tied
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_RegularRing_lineUnit
import Theorems.hex_4e.hex_16.Thm_GlobalTheory_RegularRing_linearIndepOn_of_invariant
import Theorems.hex_cc.hex_16.Thm_GlobalTheory_RegularRing_sig_smul
import Theorems.hex_09.hex_3c.Thm_GlobalTheory_RegularRing_sig_tmul
import Theorems.hex_dd.hex_4e.Thm_GlobalTheory_RegularRing_span_eq_top_of_invariant
import Theorems.hex_bc.hex_db.Thm_GlobalTheory_T_algClosure_tensor_bcris_to_bdR_injective
import Theorems.hex_60.hex_ce.Thm_GlobalTheory_T_bcris_regular_of_tensorInj
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_d5.hex_5b.Thm_UpperTheory_V_Loc_openField
import Theorems.hex_7c.hex_98.Thm_UpperTheory_V_Loc_tiedP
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
noncomputable section
namespace UpperTheory.V.Loc.AdmBilin
variable {G Q : Type} (F : Type) {B : Type} [Field Q] [Field F] [CommRing B] [Algebra Q F] [Algebra Q B] [Algebra F B]
  [IsScalarTower Q F B] (a : G → B →ₐ[Q] B) (ha : ∀ g (c : F), a g (algebraMap F B c) = algebraMap F B c)
  {V V' W : Type} [AddCommGroup V] [Module Q V] [AddCommGroup V'] [Module Q V'] [AddCommGroup W] [Module Q W]
private theorem finrank_swap (ρ : G → V →ₗ[Q] V) (D : Submodule Q (V ⊗[Q] B))
    (hD : ∀ x, x ∈ D ↔ ∀ g, TensorProduct.map (ρ g) (a g).toLinearMap x = x) :
    finrank Q ↥D = finrank Q F * finrank F ↥(DD F a ha ρ) := by
  have hc : ∀ g w, TensorProduct.comm Q B V (sig a ρ g w) =
      TensorProduct.map (ρ g) (a g).toLinearMap (TensorProduct.comm Q B V w) := by
    intro g w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c v => simp [sig_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  let e : ↥(DD F a ha ρ) ≃ₗ[Q] ↥D :=
    { toFun := fun x => ⟨TensorProduct.comm Q B V x, (hD _).2 fun g => by rw [← hc, x.2 g]⟩
      invFun := fun y => ⟨(TensorProduct.comm Q B V).symm y, fun g => by
        apply (TensorProduct.comm Q B V).injective
        rw [hc, LinearEquiv.apply_symm_apply, (hD _).1 y.2 g]⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (map_smul (TensorProduct.comm Q B V) c _)
      left_inv := fun x => Subtype.ext ((TensorProduct.comm Q B V).symm_apply_apply _)
      right_inv := fun y => Subtype.ext ((TensorProduct.comm Q B V).apply_symm_apply _) }
  rw [Module.finrank_mul_finrank, e.finrank_eq]
private theorem span_bilin (ρ : G → V →ₗ[Q] V) (ρ' : G → V' →ₗ[Q] V') (π : G → W →ₗ[Q] W)
    (b : V →ₗ[Q] V' →ₗ[Q] W) (hb : ∀ g x y, b (ρ g x) (ρ' g y) = π g (b x y))
    (hs : Submodule.span Q (Set.range fun p : V × V' => b p.1 p.2) = ⊤)
    (h : Submodule.span B (DD F a ha ρ : Set (B ⊗[Q] V)) = ⊤)
    (h' : Submodule.span B (DD F a ha ρ' : Set (B ⊗[Q] V')) = ⊤) :
    Submodule.span B (DD F a ha π : Set (B ⊗[Q] W)) = ⊤ := by
  let m : B ⊗[Q] V →ₗ[B] B ⊗[Q] V' →ₗ[B] B ⊗[Q] W :=
    (TensorProduct.mk B (B ⊗[Q] V) (B ⊗[Q] V')).compr₂
      ((TensorProduct.lift b).baseChange B ∘ₗ (AlgebraTensorModule.distribBaseChange Q B V V').symm.toLinearMap)
  have hm : ∀ c c' v v', m (c ⊗ₜ v) (c' ⊗ₜ v') = (c * c') ⊗ₜ b v v' := by
    intro c c' v v'
    simp [m]
  have hG : ∀ g x y, sig a π g (m x y) = m (sig a ρ g x) (sig a ρ' g y) := by
    intro g x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul c v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, hx, hx']
      | tmul c' v' => simp only [sig_tmul, hm, map_mul, hb]
  set S := Submodule.span B (DD F a ha π : Set (B ⊗[Q] W))
  have key : ∀ x y, m x y ∈ S := by
    intro x y
    have h1 : Submodule.map₂ m (Submodule.span B (DD F a ha ρ : Set (B ⊗[Q] V)))
        (Submodule.span B (DD F a ha ρ' : Set (B ⊗[Q] V'))) ≤ S := by
      rw [Submodule.map₂_span_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩ g
      rw [hG, hx g, hy g]
    exact h1 (Submodule.apply_mem_map₂ m (h ▸ Submodule.mem_top) (h' ▸ Submodule.mem_top))
  refine GlobalTheory.RegularRing.eq_top_of_tmul _ fun c w => ?_
  have hw : w ∈ Submodule.span Q (Set.range fun p : V × V' => b p.1 p.2) := hs ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    have := key (c ⊗ₜ p.1) (1 ⊗ₜ p.2)
    rwa [hm, mul_one] at this
  | zero => simp
  | add x y _ _ hx hy => rw [tmul_add]; exact S.add_mem hx hy
  | smul q x _ hx => rw [tmul_smul, ← algebraMap_smul B]; exact S.smul_mem _ hx
variable [IsDomain B]
  (hf : ∀ b b' : B, b ≠ 0 → (∀ g, b * a g b' = a g b * b') → ∃ c : F, b' = algebraMap F B c * b)
  (hu : ∀ b : B, b ≠ 0 → (∀ g, ∃ x : Q, a g b = algebraMap Q B x * b) → IsUnit b)
include hf in
private theorem indepB (ρ : G → V →ₗ[Q] V) {ι : Type} (d : ι → ↥(DD F a ha ρ))
    (hd : LinearIndependent F d) : LinearIndependent B fun i => (d i : B ⊗[Q] V) := by
  have h1 : LinearIndependent F fun i => (d i : B ⊗[Q] V) :=
    hd.map' (DD F a ha ρ).subtype (DD F a ha ρ).ker_subtype
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  exact GlobalTheory.RegularRing.linearIndepOn_of_invariant (fun g b => a g b) (fun g => (sig a ρ g).toAddMonoidHom)
    (sig_smul a ρ) hf _ (fun g i => (d i).2 g) s (h1.linearIndepOn _)
include hf in
private theorem finite_le [FiniteDimensional Q V] (ρ : G → V →ₗ[Q] V) :
    Module.Finite F ↥(DD F a ha ρ) ∧ finrank F ↥(DD F a ha ρ) ≤ finrank Q V := by
  have hr : Module.rank F ↥(DD F a ha ρ) ≤ finrank Q V := by
    refine rank_le fun s hs => ?_
    simpa using LinearIndependent.fintype_card_le_finrank (indepB F a ha hf ρ _ hs)
  haveI : Module.Finite F ↥(DD F a ha ρ) := by
    rw [← Module.rank_lt_aleph0_iff]
    exact lt_of_le_of_lt hr Cardinal.natCast_lt_aleph0
  exact ⟨inferInstance, finrank_le_of_rank_le hr⟩
include hu in
private theorem span_eq_top_of_invariant [FiniteDimensional Q V] (ρ : G → V →ₗ[Q] V)
    (d : Fin (finrank Q V) → B ⊗[Q] V) (hd : ∀ g i, sig a ρ g (d i) = d i)
    (hi : LinearIndependent B d) : Submodule.span B (Set.range d) = ⊤ := by
  classical
  let v := Module.finBasis Q V
  let e := Algebra.TensorProduct.basis B v
  let A := e.toMatrix d
  have hA : A.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hc
    funext i
    refine Fintype.linearIndependent_iff.1 hi c ?_ i
    apply e.repr.injective
    ext j
    have := congrFun hc0 j
    simp only [Matrix.mulVec, dotProduct, A, Basis.toMatrix_apply, Pi.zero_apply] at this
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hrep : ∀ g (w : B ⊗[Q] V) k, e.repr (sig a ρ g w) k =
      ∑ j, algebraMap Q B (v.repr (ρ g (v j)) k) * a g (e.repr w j) := by
    intro g w k
    conv_lhs => rw [← e.sum_repr w]
    simp only [map_sum, sig_smul, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 1
    simp [e, sig_tmul, Algebra.algebraMap_eq_smul_one]
  have hdet : IsUnit A.det := by
    refine hu _ hA fun g => ?_
    let M : Matrix (Fin (finrank Q V)) (Fin (finrank Q V)) Q := fun k j => v.repr (ρ g (v j)) k
    have h1 : A = (algebraMap Q B).mapMatrix M * (a g : B →+* B).mapMatrix A := by
      ext k i
      rw [Matrix.mul_apply]
      change e.repr (d i) k = _
      conv_lhs => rw [← hd g i, hrep]
      rfl
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det] at h2
    have h3 : M.det ≠ 0 := fun h => hA (by rw [h2, h, map_zero, zero_mul])
    refine ⟨M.det⁻¹, ?_⟩
    conv_rhs => rw [h2]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h3, map_one, one_mul]
    rfl
  exact ((Basis.is_basis_iff_det e).2 hdet).2
include hf hu in
private theorem admissible_iff_span_top [FiniteDimensional Q V] (ρ : G → V →ₗ[Q] V) :
    finrank F ↥(DD F a ha ρ) = finrank Q V ↔ Submodule.span B (DD F a ha ρ : Set (B ⊗[Q] V)) = ⊤ := by
  obtain ⟨h1, h2⟩ := finite_le F a ha hf ρ
  constructor
  · intro h
    let e := Module.finBasisOfFinrankEq F _ h
    rw [eq_top_iff, ← span_eq_top_of_invariant a hu ρ (fun i => e i)
      (fun g i => (e i).2 g) (indepB F a ha hf ρ e e.linearIndependent)]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact (e i).2
  · intro h
    refine le_antisymm h2 ?_
    have hs : Function.Surjective ((DD F a ha ρ).subtype.liftBaseChange B) := by
      rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, Submodule.range_subtype, h]
    simpa using LinearMap.finrank_le_finrank_of_surjective hs
include ha hf hu in
private theorem admissible_bilinear_image [FiniteDimensional Q F] [FiniteDimensional Q V] [FiniteDimensional Q V']
    [FiniteDimensional Q W] (ρ : G → V →ₗ[Q] V) (ρ' : G → V' →ₗ[Q] V') (π : G → W →ₗ[Q] W)
    (b : V →ₗ[Q] V' →ₗ[Q] W) (hb : ∀ g x y, b (ρ g x) (ρ' g y) = π g (b x y))
    (hs : Submodule.span Q (Set.range fun p : V × V' => b p.1 p.2) = ⊤)
    (D : Submodule Q (V ⊗[Q] B)) (hD : ∀ x, x ∈ D ↔ ∀ g, TensorProduct.map (ρ g) (a g).toLinearMap x = x)
    (D' : Submodule Q (V' ⊗[Q] B)) (hD' : ∀ x, x ∈ D' ↔ ∀ g, TensorProduct.map (ρ' g) (a g).toLinearMap x = x)
    (E : Submodule Q (W ⊗[Q] B)) (hE : ∀ x, x ∈ E ↔ ∀ g, TensorProduct.map (π g) (a g).toLinearMap x = x)
    (h : finrank Q ↥D = finrank Q F * finrank Q V) (h' : finrank Q ↥D' = finrank Q F * finrank Q V') :
    finrank Q ↥E = finrank Q F * finrank Q W := by
  have h0 : 0 < finrank Q F := finrank_pos
  rw [finrank_swap F a ha ρ D hD] at h
  rw [finrank_swap F a ha ρ' D' hD'] at h'
  rw [finrank_swap F a ha π E hE, (admissible_iff_span_top F a ha hf hu π).2 (span_bilin F a ha ρ ρ' π b hb hs
    ((admissible_iff_span_top F a ha hf hu ρ).1 (Nat.eq_of_mul_eq_mul_left h0 h))
    ((admissible_iff_span_top F a ha hf hu ρ').1 (Nat.eq_of_mul_eq_mul_left h0 h')))]
end UpperTheory.V.Loc.AdmBilin
end
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
namespace UpperTheory.V.Loc
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) {A : Type} [CommRing A] [Algebra ℚ_[l] A] {V : Type} [AddCommGroup V] [Module A V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V] [ContinuousConstSMul A V] {V' : Type} [AddCommGroup V'] [Module A V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] A V'] [FiniteDimensional ℚ_[l] V'] [TopologicalSpace V'] [IsModuleTopology ℚ_[l] V'] [IsTopologicalAddGroup V'] [ContinuousConstSMul A V'] {W : Type} [AddCommGroup W] [Module A W] [Module ℚ_[l] W] [IsScalarTower ℚ_[l] A W] [FiniteDimensional ℚ_[l] W] [TopologicalSpace W] [IsModuleTopology ℚ_[l] W] [IsTopologicalAddGroup W] [ContinuousConstSMul A W] (ρ : Representation A G V) (ρ' : Representation A G V') (π : Representation A G W), ContAction ρ → ContAction ρ' → ContAction π → ∀ b : V →ₗ[ℚ_[l]] V' →ₗ[ℚ_[l]] W, (∀ g x y, b (ρ g x) (ρ' g y) = π g (b x y)) → Submodule.span ℚ_[l] (Set.range fun p : V × V' => b p.1 p.2) = ⊤ → (IsCr φ ρ → IsCr φ ρ' → IsCr φ π) ∧ (IsDr φ ρ → IsDr φ ρ' → IsDr φ π) := by
  intro l _ G _ _ _ φ hφ A _ _ V _ _ _ _ _ _ _ _ _ V' _ _ _ _ _ _ _ _ _ W _ _ _ _ _ _ _ _ _ ρ ρ' π _ _ _ b hb hs
  obtain ⟨K, e, -, -, he, -, hK, hK0⟩ := UpperTheory.V.Loc.openField φ hφ
  obtain ⟨T⟩ := tiedP l
  obtain ⟨C, hfit⟩ := GlobalTheory.MemLoc.FitsEx.exists_fits l (PP l) (AIP l) T
  have hφe : ∀ g, φ g = (e g : GQ l) := fun g => by rw [← he]; rfl
  have eB : ∀ g z, (PP l).actQ (φ g) z = ((PP l).PD K).actB (e g) z := fun g z => by
    rw [hφe, (PP l).PD_actB]
  have eD : ∀ g z, (PP l).actQdR (φ g) z = ((PP l).PD K).actdR (e g) z := fun g z => by
    rw [hφe, (PP l).PD_actdR]
  have := ((PP l).PD K).finK₀
  have := ((PP l).PD K).finK
  have hF : IsField (Bdr l) := GlobalTheory.RegularRing.isField_of_tied T
  constructor
  · intro h h'
    have : IsDomain (Bcr l) := GlobalTheory.RegularRing.isDomain_of_tied T K
    unfold IsCr at h h' ⊢
    rw [hK0] at h h' ⊢
    refine AdmBilin.admissible_bilinear_image ↥(K0 K) (fun g => ((PP l).actQ (φ g) : Bcr l →ₐ[ℚ_[l]] Bcr l)) (fun g c => ?_)
      (fun x y hx hxy => ?_) (fun x hx hxy => ?_) (resCoef ℚ_[l] ρ) (resCoef ℚ_[l] ρ') (resCoef ℚ_[l] π) b hb hs
      _ (fun x => ?_) _ (fun x => ?_) _ (fun x => ?_) h h'
    · exact (eB g _).trans (AlgEquiv.commutes _ c)
    · refine GlobalTheory.RegularRing.fracInv hfit (GlobalTheory.T.algClosure_tensor_bcris_to_bdR_injective l C) K x y hx fun g => ?_
      obtain ⟨g, rfl⟩ := e.surjective g
      rw [← eB, ← eB]
      exact hxy g
    · refine GlobalTheory.RegularRing.lineUnit hfit (GlobalTheory.T.bcris_regular_of_tensorInj l C (GlobalTheory.T.algClosure_tensor_bcris_to_bdR_injective l C)) K x hx fun g => ?_
      obtain ⟨g, rfl⟩ := e.surjective g
      rw [← eB]
      exact hxy g
    all_goals
      simp only [Dcr, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      rfl
  · intro h h'
    have : IsDomain (Bdr l) := hF.isDomain
    unfold IsDr at h h' ⊢
    rw [hK] at h h' ⊢
    refine AdmBilin.admissible_bilinear_image ↥K.1 (fun g => ((PP l).actQdR (φ g) : Bdr l →ₐ[ℚ_[l]] Bdr l)) (fun g c => ?_)
      (fun x y hx hxy => ?_) (fun x hx _ => ?_) (resCoef ℚ_[l] ρ) (resCoef ℚ_[l] ρ') (resCoef ℚ_[l] π) b hb hs
      _ (fun x => ?_) _ (fun x => ?_) _ (fun x => ?_) h h'
    · exact (eD g _).trans (AlgEquiv.commutes _ c)
    · refine GlobalTheory.Per.FontaineBound.frac_dR ((PP l).PD K) hF x y hx fun g => ?_
      obtain ⟨g, rfl⟩ := e.surjective g
      rw [← eD, ← eD]
      exact hxy g
    · obtain ⟨u, hu⟩ := hF.mul_inv_cancel hx
      exact IsUnit.of_mul_eq_one u hu
    all_goals
      simp only [Ddr, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      rfl
end UpperTheory.V.Loc
