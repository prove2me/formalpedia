-- Prove2me | solution 1 for GlobalTheory.T.cell_functor_rep_equiv_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:39:55.515012+00:00
-- url     : https://prove2.me/submissions/8105989f-ca95-4ef8-afec-0f58f8b01df9

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_a8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorRepEquivNonzero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_44.hex_d9.Thm_GlobalTheory_SmGL_continuous_leviTwo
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


section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
namespace GlobalTheory.CellDetSecond
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem eq_sizeSecond {u v : ℕ} (b : SizeMatrix (Two (Fin (u + 1)) (Fin v)) (Two (Fin (u + v)) (Fin 1)))
    (h : b.1 false true = 1) : b = sizeSecond u v := by
  have r0 := b.2.1 false
  have r1 := b.2.1 true
  have c1 := b.2.2 true
  simp only [Fintype.sum_bool, card_two_false', card_two_true', Fintype.card_fin] at r0 r1 c1
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  cases i <;> cases j <;> simp [sizeSecond] <;> omega
private theorem toCell_apply {χ₁ χ₂ : kˣ →* ℂˣ} (hχ₁ : IsSmoothChar χ₁) (u v : ℕ)
    (φ : IndSp (two (stdSum (rfl : u + v = u + v))) (rhoL (k := k) χ₁ χ₂ u v)) (x) :
    (toCell hχ₁ u v φ).1.1 x = toFun χ₁ χ₂ u v φ x := rfl
private theorem toCell_injective {χ₁ χ₂ : kˣ →* ℂˣ} (hχ₁ : IsSmoothChar χ₁) (u v : ℕ) :
    Function.Injective (toCell (k := k) (χ₂ := χ₂) hχ₁ u v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  refine Subtype.ext (Subtype.ext (funext fun x₁ => ?_))
  have h := congrArg (fun F => F.1.1 (leviTwo k (Fin (u + v)) (Fin 1) (x₁, 1))) hφ
  simp only [toCell_apply] at h
  have h' : (Submodule.Quotient.mk (φ.1.1 x₁) :
      Jacquet (rhoM (k := k) χ₁ χ₂ u v) (relUnip k (rowEq u v))) = 0 := by
    have e : toFun χ₁ χ₂ u v φ (leviTwo k (Fin (u + v)) (Fin 1) (x₁, 1)) =
        Submodule.Quotient.mk (φ.1.1 x₁) := by
      unfold toFun
      show ((((χ₁ * absPow k ((u : ℂ) / 2)) (GeneralLinearGroup.det (1 : GL (Fin 1) k)) : ℂˣ) : ℂ) • _) = _
      rw [map_one, map_one, Units.val_one, one_smul]
      rfl
    rw [← e]
    exact h
  rw [Submodule.Quotient.mk_eq_zero, twKer_rhoM, Submodule.mem_bot] at h'
  exact h'
private theorem restr_smooth (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (Φ : CellSp (k := k) χ₁ χ₂ u v) :
    (⟨restr χ₁ χ₂ u v Φ, fun q x₁ => restr_law χ₁ χ₂ u v Φ q x₁⟩ :
      indSpace (parab k (two (stdSum (rfl : u + v = u + v))))
        ((twist (rhoL (k := k) χ₁ χ₂ u v) (deltaHalf k (Two (Fin u) (Fin v)))).comp
          (leviProj k (two (stdSum (rfl : u + v = u + v)))))) ∈ smoothPart (ind _ _) := by
  have hΦ : IsOpen {y : Levi k (Two (Fin (u + v)) (Fin 1)) |
      ind (relParab k (colEq u v)) (sigmaC χ₁ χ₂ u v) y Φ.1 = Φ.1} := Φ.2
  have hcont : Continuous (incl (k := k) u v) :=
    (continuous_leviTwo k).comp (continuous_id.prodMk continuous_const)
  refine mem_smoothPart_of_nhds (Filter.mem_of_superset ((hΦ.preimage hcont).mem_nhds ?_) ?_)
  · show ind (relParab k (colEq u v)) (sigmaC χ₁ χ₂ u v) (incl u v 1) Φ.1 = Φ.1
    refine Subtype.ext (funext fun y => ?_)
    show Φ.1.1 (y * incl u v 1) = Φ.1.1 y
    rw [map_one, mul_one]
  · intro g₁ hg
    refine Subtype.ext (funext fun x₁ => ?_)
    show restr χ₁ χ₂ u v Φ (x₁ * g₁) = restr χ₁ χ₂ u v Φ x₁
    have h := congrArg (fun F => F.1 (incl u v x₁))
      (show ind (relParab k (colEq u v)) (sigmaC χ₁ χ₂ u v) (incl u v g₁) Φ.1 = Φ.1 from hg)
    have h' : Φ.1.1 (incl u v (x₁ * g₁)) = Φ.1.1 (incl u v x₁) :=
      (congrArg (fun y => Φ.1.1 y) (map_mul (incl (k := k) u v) x₁ g₁)).trans h
    unfold restr
    exact congrArg _ h'
private theorem toCell_surjective {χ₁ χ₂ : kˣ →* ℂˣ} (hχ₁ : IsSmoothChar χ₁) (u v : ℕ) :
    Function.Surjective (toCell (k := k) (χ₂ := χ₂) hχ₁ u v) := by
  intro Φ
  refine ⟨⟨⟨restr χ₁ χ₂ u v Φ, fun q x₁ => restr_law χ₁ χ₂ u v Φ q x₁⟩, restr_smooth χ₁ χ₂ u v Φ⟩,
    Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
  show toFun χ₁ χ₂ u v _ x = Φ.1.1 x
  have hx : x = leviTwo k (Fin (u + v)) (Fin 1) (1, x true) * incl u v (x false) := by
    funext j
    cases j
    · exact (one_mul (x false)).symm
    · exact (mul_one (x true)).symm
  have hp : leviTwo k (Fin (u + v)) (Fin 1) (1, x true) ∈ relParab k (colEq u v) :=
    (mem_relParab_colEq _).2 (one_mem _)
  have h1 : Φ.1.1 (leviTwo k (Fin (u + v)) (Fin 1) (1, x true) * incl u v (x false)) =
      sigmaC χ₁ χ₂ u v ⟨_, hp⟩ (Φ.1.1 (incl u v (x false))) := Φ.1.2 ⟨_, hp⟩ _
  have hl : leviProj k (two (stdSum (rfl : u + v = u + v)))
      ⟨(leviTwo k (Fin (u + v)) (Fin 1) (1, x true)) false, (mem_relParab_colEq _).1 hp⟩ = 1 :=
    map_one (leviProj k (two (stdSum (rfl : u + v = u + v))))
  conv_rhs => rw [hx, h1, ← mk_restr χ₁ χ₂ u v Φ (x false), inducing_mk]
  unfold toFun
  rw [hl]
  simp only [map_one, Pi.one_apply, Units.val_one, mul_one]
  rfl
private theorem mapF_bijective {χ₁ χ₂ : kˣ →* ℂˣ} (hχ₁ : IsSmoothChar χ₁) (u v : ℕ) :
    Function.Bijective (mapF (k := k) (χ₂ := χ₂) hχ₁ u v) :=
  ⟨(toCell_injective hχ₁ u v).comp (TensorProduct.rid ℂ _).injective,
    (toCell_surjective hχ₁ u v).comp (TensorProduct.rid ℂ _).surjective⟩
end GlobalTheory.CellDetSecond
end
end

set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → ∀ (u v : ℕ)
    (b : SizeMatrix (Two (Fin (u + 1)) (Fin v)) (Two (Fin (u + v)) (Fin 1))), b.1 false true = 1 →
    ∃ (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Two (Fin (u + 1)) (Fin v) i)
      (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Two (Fin (u + v)) (Fin 1) j),
      Nonempty (Representation.Equiv ((cellFunctor f g ((extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp
          (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom)).comp
            (leviTwo k (Fin (u + v)) (Fin 1)).toMonoidHom)
        (extTensor (prod₂ (detRep (Fin u) (χ₁ * absPow k (-(1 / 2)))) (detRep (Fin v) χ₂))
          (detRep (Fin 1) (χ₁ * absPow k ((u : ℂ) / 2))))) := by
  intro k _ _ _ _ χ₁ χ₂ h₁ _ u v b hb
  have e := GlobalTheory.CellDetSecond.eq_sizeSecond b hb
  subst e
  exact ⟨GlobalTheory.CellDetSecond.rowEq u v, GlobalTheory.CellDetSecond.colEq u v,
    ⟨(GlobalTheory.CellDetSecond.equivOfBij (GlobalTheory.CellDetSecond.mapF h₁ u v)
      (GlobalTheory.CellDetSecond.mapF_bijective h₁ u v)).symm⟩⟩
end _root_.GlobalTheory.T
