-- Prove2me | Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:05:36.19113+00:00
-- url     : https://prove2.me/theorems/f4a6083b-e212-53f6-9752-d10ffd9aca37
-- title:
--   Aestrongly Measurable Quot Measure Iff Lift
-- statement:
--   Definitions and structural lemmas for Aestrongly Measurable Quot Measure Iff Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean

import Mathlib
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_9f.Thm_Formalism_ThetaLiftIndependence_orbitSum
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_da.hex_52.Thm_GlobalTheory_FundDomDiscrete_exists_measurable_section
import Theorems.hex_4f.hex_e7.Thm_GlobalTheory_RationalDiscrete_discreteTopology_GQ
import Theorems.hex_49.hex_b4.Thm_GlobalTheory_RationalDiscrete_discreteTopology_HFinIn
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Subrep
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def IsSubrep (π : G →* (H →L[ℂ] H)) (W : Submodule ℂ H) : Prop :=
  IsClosed (W : Set H) ∧ ∀ g, ∀ v ∈ W, π g v ∈ W
def IsTopIrreducible (π : G →* (H →L[ℂ] H)) : Prop :=
  Nontrivial H ∧ ∀ W, IsSubrep π W → W = ⊥ ∨ W = ⊤
def IsIrredSubrep (π : G →* (H →L[ℂ] H)) (W : Submodule ℂ H) : Prop :=
  IsSubrep π W ∧ W ≠ ⊥ ∧ ∀ U ≤ W, IsSubrep π U → U = ⊥ ∨ U = W
def disc (π : G →* (H →L[ℂ] H)) : Submodule ℂ H := (sSup {W | IsIrredSubrep π W}).topologicalClosure
variable {π : G →* (H →L[ℂ] H)} {W U : Submodule ℂ H}
def IsSubrep.rep (hW : IsSubrep π W) : G →* (W →L[ℂ] W) where
  toFun g := ((π g).comp W.subtypeL).codRestrict W fun v => hW.2 g v v.2
  map_one' := by ext v; simp
  map_mul' g h := by ext v; exact DFunLike.congr_fun (map_mul π g h) (v : H)
@[simp] theorem IsSubrep.coe_rep_apply (hW : IsSubrep π W) (g : G) (v : W) : (hW.rep g v : H) = π g v := rfl
theorem isSubrep_topologicalClosure (h : ∀ g, ∀ v ∈ W, π g v ∈ W) : IsSubrep π W.topologicalClosure :=
  ⟨W.isClosed_topologicalClosure, fun g _ hv => map_mem_closure (π g).continuous hv (h g)⟩
theorem isSubrep_closure_sSup {S : Set (Submodule ℂ H)} (h : ∀ W ∈ S, IsSubrep π W) :
    IsSubrep π (sSup S).topologicalClosure :=
  isSubrep_topologicalClosure fun g _ hv =>
    (sSup_le fun W hW v hv => (le_sSup hW : W ≤ sSup S) ((h W hW).2 g v hv) :
      sSup S ≤ (sSup S).comap (π g : H →ₗ[ℂ] H)) hv
theorem isSubrep_disc : IsSubrep π (disc π) := isSubrep_closure_sSup fun _ h => h.1
theorem IsIrredSubrep.le_disc (hW : IsIrredSubrep π W) : W ≤ disc π :=
  (le_sSup (s := {W | IsIrredSubrep π W}) hW).trans (Submodule.le_topologicalClosure _)
theorem isIrredSubrep_span_singleton {v : H} (hv : v ≠ 0) (h : ∀ g, ∃ c : ℂ, π g v = c • v) :
    IsIrredSubrep π (ℂ ∙ v) := by
  refine ⟨⟨Submodule.closed_of_finiteDimensional _, fun g w hw => ?_⟩, by simpa using hv, fun U hU _ => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨c, hc⟩ := h g
    rw [map_smul, hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  · exact ((nonzero_span_atom v hv).le_iff).1 hU
variable [CompleteSpace H] [TopologicalSpace G]
variable [MeasurableSpace G] {μ : Measure G} {f : G → ℂ}
end Subrep
section Quotient
variable {G : Type*} [Group G] (Γ : Subgroup G)
abbrev Quot : Type _ := Quotient (QuotientGroup.rightRel Γ)
abbrev mk (g : G) : Quot Γ := Quotient.mk _ g
def rmul (g : G) : Quot Γ → Quot Γ :=
  Quotient.map' (· * g) fun x y h => by simpa [QuotientGroup.rightRel_apply, mul_assoc] using h
def LeftInv {X : Type*} (φ : G → X) : Prop := ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g
def descend {X : Type*} (φ : G → X) : Quot Γ → X := fun q => φ q.out
def lift {X : Type*} (F : Quot Γ → X) : G → X := fun g => F (mk Γ g)
def orbitSum (f : G → ℂ) (x : G) : ℂ := ∑' γ : Γ, f (γ * x)
def kernel (f : G → ℂ) (x y : G) : ℂ := ∑' γ : Γ, f (x⁻¹ * γ * y)
def kernelQ (f : G → ℂ) (p q : Quot Γ) : ℂ := kernel Γ f p.out q.out
def starFn (f : G → ℂ) : G → ℂ := fun g => conj (f g⁻¹)
variable {Γ}
theorem mk_eq_iff {x y : G} : mk Γ x = mk Γ y ↔ ∃ γ : Γ, γ * x = y :=
  Quotient.eq.trans <| QuotientGroup.rightRel_apply.trans
    ⟨fun h => ⟨⟨_, h⟩, by simp⟩, by rintro ⟨γ, rfl⟩; simp⟩
@[simp] theorem mk_mul (γ : Γ) (g : G) : mk Γ (γ * g) = mk Γ g := (mk_eq_iff.2 ⟨γ, rfl⟩).symm
@[simp] theorem rmul_mk (g x : G) : rmul Γ g (mk Γ x) = mk Γ (x * g) := rfl
@[simp] theorem rmul_one (q : Quot Γ) : rmul Γ 1 q = q := Quotient.inductionOn q fun x => by simp
theorem rmul_mul (g h : G) (q : Quot Γ) : rmul Γ (g * h) q = rmul Γ h (rmul Γ g q) :=
  Quotient.inductionOn q fun x => by simp [mul_assoc]
theorem leftInv_lift {X : Type*} (F : Quot Γ → X) : LeftInv Γ (lift Γ F) :=
  fun γ h g => congrArg F (mk_mul ⟨γ, h⟩ g)
theorem LeftInv.eq_of_mk_eq {X : Type*} {φ : G → X} (h : LeftInv Γ φ) {x y : G} (e : mk Γ x = mk Γ y) : φ x = φ y := by
  obtain ⟨γ, rfl⟩ := mk_eq_iff.1 e
  exact (h γ γ.2 x).symm
theorem LeftInv.descend_mk {X : Type*} {φ : G → X} (h : LeftInv Γ φ) (g : G) : descend Γ φ (mk Γ g) = φ g :=
  h.eq_of_mk_eq (Quotient.out_eq _)
theorem LeftInv.lift_descend {X : Type*} {φ : G → X} (h : LeftInv Γ φ) : lift Γ (descend Γ φ) = φ :=
  funext h.descend_mk
@[simp] theorem descend_lift {X : Type*} (F : Quot Γ → X) : descend Γ (lift Γ F) = F :=
  funext fun q => congrArg F (Quotient.out_eq q)
theorem LeftInv.mul_right {X : Type*} {φ : G → X} (h : LeftInv Γ φ) (g : G) : LeftInv Γ fun x => φ (x * g) :=
  fun γ hγ x => by simp only [mul_assoc, h γ hγ]
theorem leftInv_orbitSum (f : G → ℂ) : LeftInv Γ (orbitSum Γ f) := fun δ hδ x => by
  rw [orbitSum, orbitSum, ← (Equiv.mulRight (⟨δ, hδ⟩ : Γ)).tsum_eq fun γ : Γ => f (γ * x)]
  simp [mul_assoc]
theorem kernel_eq_orbitSum (f : G → ℂ) (x : G) : kernel Γ f x = orbitSum Γ fun y => f (x⁻¹ * y) := by
  funext y; simp only [kernel, orbitSum, mul_assoc]
@[simp] theorem starFn_starFn (f : G → ℂ) : starFn (starFn f) = f := by funext g; simp [starFn]
theorem kernel_starFn (f : G → ℂ) (x y : G) : kernel Γ (starFn f) x y = conj (kernel Γ f y x) := by
  rw [kernel, kernel, Complex.conj_tsum, ← (Equiv.inv Γ).tsum_eq]
  simp [starFn, mul_assoc]
theorem leftInv_kernel_right (f : G → ℂ) (x : G) : LeftInv Γ (kernel Γ f x) :=
  kernel_eq_orbitSum (Γ := Γ) f x ▸ leftInv_orbitSum _
theorem leftInv_kernel_left (f : G → ℂ) (y : G) : LeftInv Γ fun x => kernel Γ f x y := fun γ hγ x => by
  have h := kernel_starFn (Γ := Γ) (starFn f)
  rw [starFn_starFn] at h
  simp only [h, leftInv_kernel_right _ y γ hγ x]
@[simp] theorem kernelQ_mk (f : G → ℂ) (x y : G) : kernelQ Γ f (mk Γ x) (mk Γ y) = kernel Γ f x y :=
  ((leftInv_kernel_left f _).descend_mk x).trans ((leftInv_kernel_right f x).descend_mk y)
variable [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G] in

instance (priority := 50) countable_of_discrete [SecondCountableTopology G] [DiscreteTopology Γ] : Countable Γ :=
  TopologicalSpace.separableSpace_iff_countable.1 inferInstance
end Quotient
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
def stdDom : Set G := (GlobalTheory.FundDomDiscrete.exists_measurable_section Γ).choose
theorem measurableSet_stdDom : MeasurableSet (stdDom Γ) :=
  (GlobalTheory.FundDomDiscrete.exists_measurable_section Γ).choose_spec.1
theorem existsUnique_stdDom (x : G) : ∃! γ : Γ, (γ : G) * x ∈ stdDom Γ :=
  (GlobalTheory.FundDomDiscrete.exists_measurable_section Γ).choose_spec.2 x
theorem isFundamentalDomain_stdDom (μ : Measure G) : IsFundamentalDomain Γ (stdDom Γ) μ :=
  .mk' (measurableSet_stdDom Γ).nullMeasurableSet (existsUnique_stdDom Γ)
def sec (q : Quot Γ) : G := (existsUnique_stdDom Γ q.out).choose * q.out
def quotMeasure (μ : Measure G) : Measure (Quot Γ) := (μ.restrict (stdDom Γ)).map (mk Γ)
variable {Γ} {μ : Measure G} {𝓕 : Set G}
@[simp] theorem mk_sec (q : Quot Γ) : mk Γ (sec Γ q) = q := (mk_mul _ _).trans (Quotient.out_eq q)
theorem sec_mem (q : Quot Γ) : sec Γ q ∈ stdDom Γ := (existsUnique_stdDom Γ q.out).choose_spec.1
theorem sec_eq {q : Quot Γ} {x : G} (hx : x ∈ stdDom Γ) (e : mk Γ x = q) : sec Γ q = x := by
  obtain ⟨γ, h⟩ := mk_eq_iff.1 (e.trans (mk_sec q).symm)
  have h1 : γ = 1 := (existsUnique_stdDom Γ x).unique (h ▸ sec_mem q) (by simpa using hx)
  rw [← h, h1]
  simp
omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [DiscreteTopology Γ] in

theorem measurable_mk : Measurable (mk Γ) := measurable_quotient_mk''
theorem measurableEmbedding_sec : MeasurableEmbedding (sec Γ) where
  injective := Function.LeftInverse.injective mk_sec
  measurable := fun s hs => by
    have : mk Γ ⁻¹' (sec Γ ⁻¹' s) = ⋃ γ : Γ, (fun x => (γ : G) * x) ⁻¹' (s ∩ stdDom Γ) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      refine ⟨fun h => ?_, fun ⟨γ, h1, h2⟩ => by rwa [sec_eq h2 (mk_mul γ x)]⟩
      obtain ⟨γ, e⟩ := mk_eq_iff.1 (mk_sec (mk Γ x)).symm
      exact ⟨γ, e ▸ h, e ▸ sec_mem _⟩
    change MeasurableSet (mk Γ ⁻¹' (sec Γ ⁻¹' s))
    rw [this]
    exact .iUnion fun γ => measurable_const_mul _ (hs.inter (measurableSet_stdDom Γ))
  measurableSet_image' := fun s hs => by
    have : sec Γ '' s = mk Γ ⁻¹' s ∩ stdDom Γ := by
      ext x
      exact ⟨by rintro ⟨q, h, rfl⟩; exact ⟨by simpa using h, sec_mem q⟩, fun h => ⟨_, h.1, sec_eq h.2 rfl⟩⟩
    rw [this]
    exact (measurable_mk hs).inter (measurableSet_stdDom Γ)
theorem measurable_rmul_uncurry : Measurable fun p : Quot Γ × G => rmul Γ p.2 p.1 := by
  have : (fun p : Quot Γ × G => rmul Γ p.2 p.1) = fun p => mk Γ (sec Γ p.1 * p.2) := by
    funext p; rw [← rmul_mk, mk_sec]
  rw [this]
  exact measurable_mk.comp ((measurableEmbedding_sec.measurable.comp measurable_fst).mul measurable_snd)
theorem measurable_rmul (g : G) : Measurable (rmul Γ g) :=
  measurable_rmul_uncurry.comp (measurable_id.prodMk measurable_const)
theorem measurePreserving_sec : MeasurePreserving (sec Γ) (quotMeasure Γ μ) (μ.restrict (stdDom Γ)) :=
  ⟨measurableEmbedding_sec.measurable, by
    rw [quotMeasure, Measure.map_map measurableEmbedding_sec.measurable measurable_mk]
    exact (Measure.map_congr ((ae_restrict_mem (measurableSet_stdDom Γ)).mono fun x hx => sec_eq hx rfl)).trans
      Measure.map_id⟩
instance [SigmaFinite μ] : SigmaFinite (quotMeasure Γ μ) :=
  SigmaFinite.of_map _ measurableEmbedding_sec.measurable.aemeasurable
    (by rw [measurePreserving_sec.map_eq]; infer_instance)
variable [μ.IsMulLeftInvariant]
theorem quotMeasure_eq (h : IsFundamentalDomain Γ 𝓕 μ) : quotMeasure Γ μ = (μ.restrict 𝓕).map (mk Γ) := by
  ext s hs
  rw [quotMeasure, Measure.map_apply measurable_mk hs, Measure.map_apply measurable_mk hs,
    Measure.restrict_apply (measurable_mk hs), Measure.restrict_apply (measurable_mk hs)]
  refine (isFundamentalDomain_stdDom Γ μ).measure_set_eq h (measurable_mk hs) fun γ => ?_
  ext x
  exact iff_of_eq (congrArg (· ∈ s) (mk_mul γ x))
theorem measurePreserving_mk (h : IsFundamentalDomain Γ 𝓕 μ) :
    MeasurePreserving (mk Γ) (μ.restrict 𝓕) (quotMeasure Γ μ) := ⟨measurable_mk, (quotMeasure_eq h).symm⟩
theorem quotMeasure_univ (h : IsFundamentalDomain Γ 𝓕 μ) : quotMeasure Γ μ univ = μ 𝓕 := by
  rw [quotMeasure_eq h, Measure.map_apply measurable_mk .univ, preimage_univ, Measure.restrict_apply_univ]
instance [NeZero μ] : NeZero (quotMeasure Γ μ) :=
  ⟨Measure.measure_univ_ne_zero.1 <| by
    rw [quotMeasure_univ (isFundamentalDomain_stdDom Γ μ)]
    exact (isFundamentalDomain_stdDom Γ μ).measure_ne_zero (NeZero.ne μ)⟩
theorem ae_quotMeasure_iff {p : Quot Γ → Prop} : (∀ᵐ q ∂quotMeasure Γ μ, p q) ↔ ∀ᵐ g ∂μ, p (mk Γ g) := by
  have h : (∀ᵐ g ∂μ.restrict (stdDom Γ), p (mk Γ g)) ↔ ∀ᵐ q ∂quotMeasure Γ μ, p q := by
    rw [← measurePreserving_sec.map_eq, measurableEmbedding_sec.ae_map_iff]; simp
  refine h.symm.trans ⟨fun h' => ?_, ae_restrict_of_ae⟩
  refine (isFundamentalDomain_stdDom Γ μ).measure_zero_of_invariant _ (fun γ => ?_) ?_
  · ext x
    rw [mem_smul_set_iff_inv_smul_mem]
    exact iff_of_eq (congrArg (¬ p ·) (mk_mul γ⁻¹ x))
  · rwa [← Measure.restrict_apply' (measurableSet_stdDom Γ)]
theorem aestronglyMeasurable_quotMeasure_iff (h : IsFundamentalDomain Γ 𝓕 μ) {F : Quot Γ → ℂ} :
    AEStronglyMeasurable F (quotMeasure Γ μ) ↔ AEStronglyMeasurable (lift Γ F) (μ.restrict 𝓕) := by
  rw [h.aestronglyMeasurable_on_iff (isFundamentalDomain_stdDom Γ μ) fun γ x => congrArg F (mk_mul γ x),
    ← measurePreserving_sec.aestronglyMeasurable_comp_iff measurableEmbedding_sec]
  simp [Function.comp_def, lift]
theorem memLp_quotMeasure_iff (h : IsFundamentalDomain Γ 𝓕 μ) {F : Quot Γ → ℂ} {p : ℝ≥0∞} :
    MemLp F p (quotMeasure Γ μ) ↔ MemLp (lift Γ F) p (μ.restrict 𝓕) :=
  ⟨fun h' => h'.comp_measurePreserving (measurePreserving_mk h), fun h' => by
    have hm := (aestronglyMeasurable_quotMeasure_iff h).2 h'.1
    exact ⟨hm, (eLpNorm_comp_measurePreserving hm (measurePreserving_mk h)).symm.trans_lt h'.2⟩⟩
theorem measurePreserving_rmul [μ.IsMulRightInvariant] (g : G) :
    MeasurePreserving (rmul Γ g) (quotMeasure Γ μ) (quotMeasure Γ μ) := by
  have h := isFundamentalDomain_stdDom Γ μ
  have h' : IsFundamentalDomain Γ ((· * g) ⁻¹' stdDom Γ) μ :=
    h.preimage_of_equiv (measurePreserving_mul_right μ g).quasiMeasurePreserving Function.bijective_id
      fun γ x => mul_assoc _ _ _
  refine ⟨measurable_rmul g, ?_⟩
  conv_lhs => rw [quotMeasure_eq h', Measure.map_map (measurable_rmul g) measurable_mk]
  exact ((measurePreserving_mk h).comp ((measurePreserving_mul_right μ g).restrict_preimage
    (measurableSet_stdDom Γ))).map_eq
end Measure
section L2
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G)
abbrev L2 : Type _ := Lp ℂ 2 (quotMeasure Γ μ)
def MemL2Quotient (φ : G → ℂ) : Prop := LeftInv Γ φ ∧ MemLp (descend Γ φ) 2 (quotMeasure Γ μ)
def pet (φ ψ : G → ℂ) : ℂ := ∫ q, descend Γ φ q * conj (descend Γ ψ q) ∂quotMeasure Γ μ
def convR (f φ : G → ℂ) : G → ℂ := fun x => ∫ y, f y * φ (x * y) ∂μ
def conv (f f' : G → ℂ) : G → ℂ := fun y => ∫ x, f x * f' (x⁻¹ * y) ∂μ
variable {Γ μ} {𝓕 : Set G} {φ ψ : G → ℂ}
def MemL2Quotient.toL2 (h : MemL2Quotient Γ μ φ) : L2 Γ μ := h.2.toLp _
theorem memL2_lift (F : L2 Γ μ) : MemL2Quotient Γ μ (lift Γ F) :=
  ⟨leftInv_lift _, by rw [descend_lift]; exact Lp.memLp F⟩
@[simp] theorem toL2_lift (F : L2 Γ μ) : (memL2_lift F).toL2 = F :=
  Lp.ext ((memL2_lift F).2.coeFn_toLp.trans (by rw [descend_lift]))
theorem MemL2Quotient.coeFn_toL2 (h : MemL2Quotient Γ μ φ) : h.toL2 =ᵐ[quotMeasure Γ μ] descend Γ φ := h.2.coeFn_toLp
omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [DiscreteTopology Γ] in

theorem LeftInv.convR (h : LeftInv Γ φ) (f : G → ℂ) : LeftInv Γ (convR μ f φ) := fun γ hγ x => by
  simp only [AutomorphicL2Unitary.convR, mul_assoc, h γ hγ]
variable [μ.IsMulLeftInvariant]
theorem memL2_iff_fundamental_domain (h : IsFundamentalDomain Γ 𝓕 μ) : MemL2Quotient Γ μ φ ↔ LeftInv Γ φ ∧ MemLp φ 2 (μ.restrict 𝓕) :=
  and_congr_right fun hφ => by rw [memLp_quotMeasure_iff h, hφ.lift_descend]
theorem MemL2Quotient.lift_toL2_ae_eq (h : MemL2Quotient Γ μ φ) : lift Γ h.toL2 =ᵐ[μ] φ :=
  (ae_quotMeasure_iff.1 h.coeFn_toL2).mono fun g e => e.trans (h.1.descend_mk g)
theorem l2DiscreteQuotient_ext_iff_lift_ae_eq {F F' : L2 Γ μ} : F = F' ↔ lift Γ F =ᵐ[μ] lift Γ F' :=
  Lp.ext_iff.trans ae_quotMeasure_iff
variable [μ.IsMulRightInvariant]
variable (Γ μ) in

def R : G →* (L2 Γ μ →L[ℂ] L2 Γ μ) where
  toFun g := (Lp.compMeasurePreservingₗᵢ ℂ (rmul Γ g) (measurePreserving_rmul g)).toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun F => Lp.ext <|
    (Lp.coeFn_compMeasurePreserving F _).trans (.of_forall fun q => congrArg F (rmul_one q))
  map_mul' g h := ContinuousLinearMap.ext fun F => Lp.ext <|
    (Lp.coeFn_compMeasurePreserving F _).trans <| EventuallyEq.symm <|
      (Lp.coeFn_compMeasurePreserving _ (measurePreserving_rmul g)).trans <|
        ((measurePreserving_rmul g).quasiMeasurePreserving.ae
          (Lp.coeFn_compMeasurePreserving F (measurePreserving_rmul h))).mono fun q e =>
            e.trans (congrArg F (rmul_mul g h q).symm)
variable (Γ μ) in

abbrev Rop (f : G → ℂ) : L2 Γ μ →L[ℂ] L2 Γ μ := repOp (R Γ μ) μ f
variable (Γ μ) in

abbrev L2disc : Submodule ℂ (L2 Γ μ) := disc (R Γ μ)
variable (Γ μ) in

abbrev Rdisc : G →* (L2disc Γ μ →L[ℂ] L2disc Γ μ) := (isSubrep_disc (π := R Γ μ)).rep
theorem coeFn_R (g : G) (F : L2 Γ μ) : R Γ μ g F =ᵐ[quotMeasure Γ μ] fun q => F (rmul Γ g q) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_rmul g)
theorem lift_R (g : G) (F : L2 Γ μ) : lift Γ (R Γ μ g F) =ᵐ[μ] fun x => lift Γ F (x * g) :=
  ae_quotMeasure_iff.1 (coeFn_R g F)
theorem MemL2Quotient.mul_right (h : MemL2Quotient Γ μ φ) (g : G) : MemL2Quotient Γ μ fun x => φ (x * g) :=
  ⟨h.1.mul_right g, by
    have : descend Γ (fun x => φ (x * g)) = descend Γ φ ∘ rmul Γ g := funext fun q =>
      Quotient.inductionOn q fun x => ((h.1.mul_right g).descend_mk x).trans (h.1.descend_mk (x * g)).symm
    rw [this]
    exact h.2.comp_measurePreserving (measurePreserving_rmul g)⟩
omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in

theorem memL2_const [IsFiniteMeasure (quotMeasure Γ μ)] (c : ℂ) : MemL2Quotient Γ μ fun _ => c :=
  ⟨fun _ _ _ => rfl, memLp_const c⟩
variable [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]
variable {f f' : G → ℂ}
end L2
section Adelic
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU
instance discreteTopology_ratPts {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : DiscreteTopology (ratPts σ J) :=
  GlobalTheory.RationalDiscrete.discreteTopology_HFinIn σ J
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
instance discreteTopology_GQ : DiscreteTopology (GQ V) := GlobalTheory.RationalDiscrete.discreteTopology_GQ D V
variable (μ : Measure (GA D V))
abbrev autMeasure : Measure (AutQ V) := quotMeasure (GQ V) μ
abbrev DividedPowerChartLift : Type := L2 (GQ V) μ
abbrev kernelG (f : GA D V → ℂ) (x y : GA D V) : ℂ := kernel (GQ V) f x y
abbrev RG [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : GA D V →* (DividedPowerChartLift V μ →L[ℂ] DividedPowerChartLift V μ) := R (GQ V) μ
abbrev RopG [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (f : GA D V → ℂ) : DividedPowerChartLift V μ →L[ℂ] DividedPowerChartLift V μ := Rop (GQ V) μ f
abbrev L2discG [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : Submodule ℂ (DividedPowerChartLift V μ) := L2disc (GQ V) μ
variable {V μ}
end Adelic
example {G : Type} [Group G] (f : G → ℂ) (x y : G) : kernel ⊥ f x y = f (x⁻¹ * y) := by
  rw [kernel, tsum_eq_single 1 fun γ h => absurd (Subsingleton.elim _ _) h]
  simp
example {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G]
    [BorelSpace G] : quotMeasure (⊤ : Subgroup G) Measure.count univ = 1 := by
  rw [quotMeasure_univ (Γ := ⊤) (𝓕 := {1}) (.mk' (measurableSet_singleton 1).nullMeasurableSet fun x =>
    ⟨⟨x⁻¹, Subgroup.mem_top _⟩, inv_mul_cancel x, fun γ h => Subtype.ext (eq_inv_of_mul_eq_one_left (show (γ : G) * x = 1 from h))⟩)]
  simp
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (χ : G →* ℂ) (hχ : Continuous χ) :
    ∃ F : L2 ⊥ μ, F ≠ 0 ∧ lift ⊥ F =ᵐ[μ] χ ∧ (∀ g, R ⊥ μ g F = χ g • F) ∧ F ∈ L2disc ⊥ μ := by
  have hD : IsFundamentalDomain (⊥ : Subgroup G) (univ : Set G) μ :=
    .mk' .univ fun _ => ⟨1, trivial, fun _ _ => Subsingleton.elim _ _⟩
  have h : MemL2Quotient ⊥ μ χ := (memL2_iff_fundamental_domain hD).2 ⟨fun γ hγ g => by rw [Subgroup.mem_bot.1 hγ, one_mul],
    hχ.memLp_of_hasCompactSupport (.of_compactSpace _)⟩
  have h0 : h.toL2 ≠ 0 := fun e => by
    have h1 := h.lift_toL2_ae_eq
    rw [e] at h1
    obtain ⟨x, hx⟩ := ((ae_quotMeasure_iff.1 (Lp.coeFn_zero ℂ 2 (quotMeasure ⊥ μ))).and h1).exists
    exact ((Group.isUnit x).map χ).ne_zero (hx.2.symm.trans hx.1)
  have h2 : ∀ g, R ⊥ μ g h.toL2 = χ g • h.toL2 := fun g => l2DiscreteQuotient_ext_iff_lift_ae_eq.2 <| by
    filter_upwards [lift_R g h.toL2, (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae h.lift_toL2_ae_eq,
      ae_quotMeasure_iff.1 (Lp.coeFn_smul (χ g) h.toL2), h.lift_toL2_ae_eq] with x e1 e2 e3 e4
    rw [e1, e2, map_mul, mul_comm, ← e4]
    exact e3.symm
  exact ⟨_, h0, h.lift_toL2_ae_eq, h2,
    (isIrredSubrep_span_singleton h0 fun g => ⟨_, h2 g⟩).le_disc (Submodule.mem_span_singleton_self _)⟩
end GlobalTheory.AutomorphicL2Unitary
end


