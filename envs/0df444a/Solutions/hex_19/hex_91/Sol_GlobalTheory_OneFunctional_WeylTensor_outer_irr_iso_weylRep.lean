-- Prove2me | solution 1 for GlobalTheory.OneFunctional.WeylTensor.outer_irr_iso_weylRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:59:29.019672+00:00
-- url     : https://prove2.me/submissions/1bdfd279-53da-4383-b701-466bdd568b3a

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquivStatement
import Definitions.hex_1a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRep
import Theorems.hex_1d.hex_24.Thm_GlobalTheory_OneFunctional_WeylTensor_span_orbit_eq_top
import Theorems.hex_30.hex_33.Thm_GlobalTheory_OneFunctional_WeylTensor_span_orbit_outer
import Theorems.hex_16.hex_12.Thm_GlobalTheory_OneFunctional_WeylTensor_iso_span_orbit
import Theorems.hex_24.hex_21.Thm_GlobalTheory_OneFunctional_WeylTensor_leftRep_prod
import Theorems.hex_18.hex_4a.Thm_GlobalTheory_OneFunctional_WeylTensor_hwVec_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cb.hex_6c.Thm_GlobalTheory_GLDuality_irreducibleDistinct_unitary
import Theorems.hex_ee.hex_28.Thm_GlobalTheory_GLDuality_pad_w_of_lt
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_e9.hex_1b.Thm_GlobalTheory_OneFunctional_Contracts_congr
import Theorems.hex_f5.hex_d5.Thm_GlobalTheory_OneFunctional_Iso_outer
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_a6.hex_d7.Thm_GlobalTheory_OneFunctional_conjU_coe
import Theorems.hex_c4.hex_9b.Thm_GlobalTheory_OneFunctional_outer_apply
import Theorems.hex_8f.hex_c9.Thm_GlobalTheory_T_exists_piTensor_mvPolynomial_prod_equiv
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.OneFunctional.conjU_coe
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


section
noncomputable section
open MvPolynomial Matrix GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
namespace GlobalTheory.OneFunctional.WeylTensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem extremal_ne_zero_twisted_operators (n : ℕ) (μ : DomWeight n) : extremal ℂ n μ ≠ 0 :=
  Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl μ.natW
private theorem coe_irr_apply_eq_detU_pow_smul_act (n : ℕ) (μ : DomWeight n) (u : U n) (x : nablaSq ℂ n μ) :
    ((irr n μ u x : nablaSq ℂ n μ) : MvPolynomial (Fin n × Fin n) ℂ) =
      ((detU n u ^ μ.detShift : ℂˣ) : ℂ) • Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) u.1ᵀ (x : MvPolynomial (Fin n × Fin n) ℂ) := by
  have hd : Matrix.GeneralLinearGroup.det (unitaryIncl n u) = detU n u := Units.ext (by simp [detU])
  simp only [irr, smallRep, MonoidHom.coe_comp, Function.comp_apply, sqRep_coe, sqAct, detPow, hd, unitaryIncl_coe]
private theorem span_irr_orbit_extremal_eq_univ (n : ℕ) (μ : DomWeight n) :
    Submodule.span ℂ (Set.range fun g : U n => irr n μ g ⟨extremal ℂ n μ, extremal_mem_nablaSq n μ⟩) = ⊤ := by
  let a : GlobalTheory.GLDuality.Part n := ⟨μ.natW, domWeight_natW_antitone μ⟩
  have hirr := (GlobalTheory.GLDuality.irreducibleDistinct_unitary (m := n) (n := n) le_rfl).1 a
  have h1 : ∀ k : Fin n, (GlobalTheory.GLDuality.pad n a).w k = μ.natW k := fun k => GlobalTheory.GLDuality.pad_w_of_lt a k k.2
  have hpad0 : (GlobalTheory.GLDuality.pad n a).detShift = 0 := by
    rw [DomWeight.detShift]
    split_ifs with hn
    · rw [h1, DomWeight.natW, DomWeight.detShift, dif_pos hn, sub_self]
      rfl
    · rfl
  have hPQ : nablaSq ℂ n (GlobalTheory.GLDuality.pad n a) = nablaSq ℂ n μ := by
    unfold nablaSq
    congr 1
    funext i
    rw [DomWeight.natW, hpad0, sub_zero, h1]
    simp
  let E := LinearEquiv.ofEq _ _ hPQ
  have hx0 : E.symm ⟨extremal ℂ n μ, extremal_mem_nablaSq n μ⟩ ≠ 0 := by
    intro h0
    apply extremal_ne_zero_twisted_operators n μ
    have := congrArg (fun y => ((E y : nablaSq ℂ n μ) : MvPolynomial (Fin n × Fin n) ℂ)) h0
    simpa using this
  have htop := span_orbit_eq_top _ hirr _ hx0
  have hle : Submodule.span ℂ (Set.range fun g : U n =>
      smallRep (unitaryIncl n) (GlobalTheory.GLDuality.pad n a) g (E.symm ⟨extremal ℂ n μ, extremal_mem_nablaSq n μ⟩)) ≤
      (Submodule.span ℂ (Set.range fun g : U n => irr n μ g ⟨extremal ℂ n μ, extremal_mem_nablaSq n μ⟩)).comap
        E.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    have hmem : irr n μ g ⟨extremal ℂ n μ, extremal_mem_nablaSq n μ⟩ ∈
        Submodule.span ℂ (Set.range fun g : U n => irr n μ g ⟨extremal ℂ n μ, extremal_mem_nablaSq n μ⟩) :=
      Submodule.subset_span ⟨g, rfl⟩
    have heq : E (smallRep (unitaryIncl n) (GlobalTheory.GLDuality.pad n a) g (E.symm ⟨extremal ℂ n μ, extremal_mem_nablaSq n μ⟩)) =
        ((detU n g ^ μ.detShift)⁻¹ : ℂˣ) • irr n μ g ⟨extremal ℂ n μ, extremal_mem_nablaSq n μ⟩ := by
      apply Subtype.ext
      have hd : Matrix.GeneralLinearGroup.det (unitaryIncl n g) = detU n g := Units.ext (by simp [detU])
      rw [Units.smul_def, Submodule.coe_smul, coe_irr_apply_eq_detU_pow_smul_act, smul_smul, Units.inv_mul, one_smul]
      simp [E, smallRep, sqRep_coe, sqAct, detPow, hpad0, unitaryIncl_coe]
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe]
    rw [heq]
    exact Submodule.smul_of_tower_mem _ _ hmem
  rw [eq_top_iff]
  intro q _
  have hq : E.symm q ∈ Submodule.span ℂ (Set.range fun g : U n =>
      smallRep (unitaryIncl n) (GlobalTheory.GLDuality.pad n a) g (E.symm ⟨extremal ℂ n μ, extremal_mem_nablaSq n μ⟩)) := by
    rw [htop]
    exact Submodule.mem_top
  simpa using hle hq
end GlobalTheory.OneFunctional.WeylTensor
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.WeylTensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.OneFunctional.WeylTensor
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : 0 < n) (lam : ι → ℕ → ℤ)
    (μ : ι → DomWeight n) (h : ∀ τ (i : Fin n), (μ τ).w i = lam τ i) :
    Iso (outer fun τ => irr n (μ τ)) (weylRep n lam) := by
  obtain ⟨e, he⟩ := GlobalTheory.T.exists_piTensor_mvPolynomial_prod_equiv ι (Fin n × Fin n)
  let j : (⨂[ℂ] τ, nablaSq ℂ n (μ τ)) →ₗ[ℂ] Pol ι n n :=
    e.toLinearMap ∘ₗ PiTensorProduct.map fun τ => (nablaSq ℂ n (μ τ)).subtype
  have hjt : ∀ f : ∀ τ, nablaSq ℂ n (μ τ), j (PiTensorProduct.tprod ℂ f) =
      ∏ τ, rename (Prod.mk τ) (f τ : MvPolynomial (Fin n × Fin n) ℂ) := by
    intro f
    simp only [j, LinearMap.coe_comp, Function.comp_apply, PiTensorProduct.map_tprod, LinearEquiv.coe_coe, he,
      Submodule.coe_subtype]
  have hj : Function.Injective j := by
    have hl : ∀ τ, ∃ r : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] nablaSq ℂ n (μ τ),
        r ∘ₗ (nablaSq ℂ n (μ τ)).subtype = LinearMap.id :=
      fun τ => LinearMap.exists_leftInverse_of_injective _ (Submodule.ker_subtype _)
    choose r hr using hl
    have hm : PiTensorProduct.map r ∘ₗ (PiTensorProduct.map fun τ => (nablaSq ℂ n (μ τ)).subtype) = LinearMap.id := by
      rw [← PiTensorProduct.map_comp]
      simp only [hr]
      exact PiTensorProduct.map_id
    intro x y hxy
    have h1 : PiTensorProduct.map (fun τ => (nablaSq ℂ n (μ τ)).subtype) x =
        PiTensorProduct.map (fun τ => (nablaSq ℂ n (μ τ)).subtype) y := e.injective hxy
    have h2 := LinearMap.congr_fun hm x
    have h3 := LinearMap.congr_fun hm y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2 h3
    rw [← h2, ← h3, h1]
  have hds : ∀ τ, (μ τ).detShift = lam τ (n - 1) := by
    intro τ
    rw [DomWeight.detShift, dif_pos hn]
    exact h τ ⟨n - 1, by omega⟩
  have htp : ∀ (g : UG ι n) (f : ∀ τ, nablaSq ℂ n (μ τ)),
      j (outer (fun τ => irr n (μ τ)) g (PiTensorProduct.tprod ℂ f)) =
        (detChar n (fun τ => lam τ (n - 1)) g : ℂ) • leftRep n g (j (PiTensorProduct.tprod ℂ f)) := by
    intro g f
    rw [outer_apply, PiTensorProduct.map_tprod, hjt, hjt, leftRep_prod]
    simp only [coe_irr_apply_eq_detU_pow_smul_act, hds, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.rename_C,
      Finset.prod_mul_distrib]
    congr 1
    rw [← map_prod]
    congr 1
    simp [detChar]
  have hequiv : ∀ g x, j (outer (fun τ => irr n (μ τ)) g x) =
      (detChar n (fun τ => lam τ (n - 1)) g : ℂ) • leftRep n g (j x) := by
    intro g x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c f => rw [map_smul, map_smul, map_smul, map_smul, htp, smul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  have hv := span_orbit_outer (fun τ => irr n (μ τ))
    (fun τ => (⟨extremal ℂ n (μ τ), extremal_mem_nablaSq n (μ τ)⟩ : nablaSq ℂ n (μ τ))) (fun τ => span_irr_orbit_extremal_eq_univ n (μ τ))
  have hw : j (PiTensorProduct.tprod ℂ
      (fun τ => (⟨extremal ℂ n (μ τ), extremal_mem_nablaSq n (μ τ)⟩ : nablaSq ℂ n (μ τ)))) = hwVec n lam := by
    rw [hjt]
    exact (hwVec_eq n hn lam μ h).symm
  exact iso_span_orbit _ (leftRep n) (detChar n fun τ => lam τ (n - 1)) j hj hequiv _ hv _ hw
end GlobalTheory.OneFunctional.WeylTensor
