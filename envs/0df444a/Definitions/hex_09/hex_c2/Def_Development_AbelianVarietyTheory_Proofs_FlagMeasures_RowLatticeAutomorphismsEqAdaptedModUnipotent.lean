-- Prove2me | Definitions.hex_09.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeAutomorphismsEqAdaptedModUnipotent
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeAutomorphismsEqAdaptedModUnipotent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:50:38.19755+00:00
-- url     : https://prove2.me/theorems/09c2636e-a311-5e9c-817e-8d640b0a2998
-- title:
--   Row Lattice Automorphisms Eq Adapted Mod Unipotent
-- statement:
--   Definitions and structural lemmas for Row Lattice Automorphisms Eq Adapted Mod Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeAutomorphismsEqAdaptedModUnipotent.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_c8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotentStatement
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeRepresentativeNormalisedStatement
import Definitions.hex_9d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryUnitriangularizingFlagStabilizerStatement
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ed.hex_49.Thm_GlobalTheory_SameInner_Xa_mono
import Theorems.hex_dc.hex_51.Thm_GlobalTheory_Unfold_Model_adapt_one
import Theorems.hex_d5.hex_ed.Thm_GlobalTheory_Unfold_Model_gmap_mul
import Theorems.hex_d4.hex_fb.Thm_GlobalTheory_Unfold_Model_gmap_one
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
theorem mul_apply' (a b : GV D) (x : (VS D).V) : (a * b) x = a (b x) := rfl
theorem inv_apply' (a : GV D) (x : (VS D).V) : a⁻¹ x = a.symm x := rfl
theorem Xa_mono {i j : ℕ} (h : i ≤ j) : F0.Xa i ≤ F0.Xa j :=
  Submodule.span_mono (Set.image_mono fun k (hk : k.1 < i) => lt_of_lt_of_le hk h)
theorem Xa_top : F0.Xa D.R.rS = F0.X := by
  unfold FlagG.Xa FlagG.X
  congr 1
  ext x
  simp
theorem frame_cs (i : Fin D.R.rS) : frame (lf D F0) i.castSucc = F0.e i := by
  simp [frame, FlagG.fvec]
theorem symm_mapsTo (g : GV D) (A : Submodule D.host.E (VS D).V) (h : ∀ x ∈ A, g x ∈ A) :
    ∀ x ∈ A, g.symm x ∈ A := by
  let f : A →ₗ[D.host.E] A := (g : (VS D).V →ₗ[D.host.E] (VS D).V).restrict h
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply g.injective
    simpa [f] using congrArg Subtype.val hab
  intro x hx
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨x, hx⟩
  have : g y.1 = x := by simpa [f] using congrArg Subtype.val hy
  rw [← this, LinearEquiv.symm_apply_apply]; exact y.2
theorem isom_mapsTo_perp {g : GV D} (hg : g ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) {U : Submodule D.host.E (VS D).V}
    (hU : ∀ x ∈ U, g x ∈ U) : ∀ y ∈ perpS (VS D) U, g y ∈ perpS (VS D) U := by
  have hg' : ∀ x y, (VS D).hT (g x) (g y) = (VS D).hT x y := hg
  intro y hy x hx
  have hx' := symm_mapsTo g U hU x hx
  have := hg' (g.symm x) y
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this]; exact hy _ hx'
theorem adapt_mapsTo {g : GV D} (hg : Adapt g (lf D F0) (lf D F0)) (j : ℕ) :
    ∀ x ∈ F0.Xa j, g x ∈ F0.Xa j := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => g x ∈ F0.Xa j) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    have h1 : g (F0.e i) - F0.e i ∈ F0.Xa i.1 := by simpa [frame_cs] using hg.2 i.castSucc
    have h2 : g (F0.e i) = F0.e i + (g (F0.e i) - F0.e i) := by abel
    rw [h2]
    exact add_mem (Submodule.subset_span ⟨i, hi, rfl⟩) (Xa_mono F0 (le_of_lt hi) h1)
  · simp
  · intro x y _ _ ha hb; simpa using add_mem ha hb
  · intro c x _ ha; simpa using Submodule.smul_mem _ c ha
end GlobalTheory.AutQuot
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
def A0 : Subgroup (GV D) where
  carrier := Aut0 (lf D F0) Λ
  one_mem' := ⟨GlobalTheory.Unfold.Model.adapt_one _, GlobalTheory.Unfold.Model.gmap_one Λ⟩
  mul_mem' := by
    rintro a b ⟨ha, hΛa⟩ ⟨hb, hΛb⟩
    refine ⟨⟨Subgroup.mul_mem _ ha.1 hb.1, fun k => ?_⟩, by rw [GlobalTheory.Unfold.Model.gmap_mul, hΛb, hΛa]⟩
    have e : (a * b) (frame (lf D F0) k) - frame (lf D F0) k =
        a (b (frame (lf D F0) k) - frame (lf D F0) k) + (a (frame (lf D F0) k) - frame (lf D F0) k) := by
      rw [mul_apply', map_sub]; abel
    rw [e]
    exact add_mem (adapt_mapsTo F0 ha _ _ (hb.2 k)) (ha.2 k)
  inv_mem' := by
    rintro a ⟨ha, hΛa⟩
    refine ⟨⟨Subgroup.inv_mem _ ha.1, fun k => ?_⟩, ?_⟩
    · have e : a⁻¹ (frame (lf D F0) k) - frame (lf D F0) k =
          a.symm (-(a (frame (lf D F0) k) - frame (lf D F0) k)) := by
        rw [inv_apply', map_neg, map_sub, LinearEquiv.symm_apply_apply]; abel
      rw [e]
      exact symm_mapsTo a _ (adapt_mapsTo F0 ha _) _ (neg_mem (ha.2 k))
    · conv_lhs => rw [← hΛa]
      rw [← GlobalTheory.Unfold.Model.gmap_mul, inv_mul_cancel, GlobalTheory.Unfold.Model.gmap_one]
variable {F0 Λ}
theorem adaptedLatticeAutomorphism_mapsTo_flag {a : GV D} (ha : a ∈ A0 F0 Λ) : ∀ x ∈ F0.X, a x ∈ F0.X := by
  rw [← Xa_top]; exact adapt_mapsTo F0 ha.1 _
theorem adaptedLatticeAutomorphism_mapsTo_perp {a : GV D} (ha : a ∈ A0 F0 Λ) : ∀ y ∈ perpS (VS D) F0.X, a y ∈ perpS (VS D) F0.X :=
  isom_mapsTo_perp ha.1.1 (adaptedLatticeAutomorphism_mapsTo_flag ha)
variable (F0)
def indL {a : GV D} (hP : ∀ y ∈ perpS (VS D) F0.X, a y ∈ perpS (VS D) F0.X) (hX : ∀ x ∈ F0.X, a x ∈ F0.X) :
    Module.End D.host.E (WbQ D F0) :=
  (F0.X.comap (perpS (VS D) F0.X).subtype).mapQ (F0.X.comap (perpS (VS D) F0.X).subtype)
    ((a : (VS D).V →ₗ[D.host.E] (VS D).V).restrict hP) (fun x hx => by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
      simpa using hX _ hx)
variable (Λ)
def ind : A0 F0 Λ →* Module.End D.host.E (WbQ D F0) where
  toFun a := indL F0 (adaptedLatticeAutomorphism_mapsTo_perp a.2) (adaptedLatticeAutomorphism_mapsTo_flag a.2)
  map_one' := by
    apply Submodule.linearMap_qext
    ext x
    rfl
  map_mul' a b := by
    apply Submodule.linearMap_qext
    ext x
    rfl
end GlobalTheory.AutQuot
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
variable {F0 Λ}
end GlobalTheory.AutQuot
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
def indU : A0 F0 Λ →* (Module.End D.host.E (WbQ D F0))ˣ := (ind F0 Λ).toHomUnits
def NU : Subgroup (GV D) := (indU F0 Λ).ker.map (A0 F0 Λ).subtype
def toFun' (u : (Module.End D.host.E (WbQ D F0))ˣ) : WbQ D F0 → WbQ D F0 := ⇑(u : Module.End D.host.E (WbQ D F0))
variable {F0 Λ}
end GlobalTheory.AutQuot


