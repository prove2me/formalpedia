-- Prove2me | Definitions.hex_35.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MultiplicityGExists
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MultiplicityGExists
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T20:10:21.684526+00:00
-- url     : https://prove2.me/theorems/35e9df66-7e4b-5e5a-8efc-b55b7a933323
-- title:
--   Multiplicity GExists
-- statement:
--   Definitions and structural lemmas for Multiplicity GExists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/MultiplicityGExists.lean

import Mathlib
import Definitions.hex_94.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MExistsCut
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_99.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasCore
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_72.hex_33.Thm_Formalism_FrobeniusOrbits_Discr_finrank_two
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_70.hex_93.Thm_Formalism_IndefR_Eqv_G5_af_facts
import Theorems.hex_06.hex_e7.Thm_Formalism_IndefR_Eqv_G5_af_locallyCompact
import Theorems.hex_b9.hex_02.Thm_Formalism_IndefR_Eqv_G5_af_secondCountable
import Theorems.hex_e9.hex_24.Thm_Formalism_IndefR_Eqv_G5_ainf_secondCountable
import Theorems.hex_c3.hex_c7.Thm_Formalism_IndefR_Eqv_G5_finite_adeles_t2
import Theorems.hex_72.hex_55.Thm_Formalism_IndefR_Eqv_G5_fv_locallyCompact
import Theorems.hex_08.hex_e3.Thm_Formalism_IndefR_Eqv_G5_fv_secondCountable
import Theorems.hex_26.hex_8c.Thm_Formalism_IndefR_Eqv_G5_ha_facts
import Theorems.hex_ea.hex_c8.Thm_Formalism_IndefR_Eqv_G5_t2Space_Ainf
import Theorems.hex_89.hex_cf.Thm_Formalism_IndefR_Eqv_G5_tens_facts
import Theorems.hex_44.hex_be.Thm_Formalism_L2_SG_AdBridge_tauF_tmul
import Theorems.hex_5b.hex_69.Thm_Formalism_L2_SG_AdBridge_toHA_isBridge
import Theorems.hex_68.hex_75.Thm_Formalism_L2_SG_Sub_mem_stabT
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_91.hex_61.Thm_Formalism_UG_P_incl_cT_map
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
import Theorems.hex_9b.hex_8e.Thm_PI_InvTopW_tauF_eq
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
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.Meas
open Formalism.L2.SG.Measures
section Ring
variable {F E : Type} [Field F] [Field E] [Algebra F E] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem repr_tensMap (b : Module.Basis ι F E) {R R' : Type} [CommRing R] [Algebra F R] [CommRing R']
    [Algebra F R'] (φ : R →ₐ[F] R') (y : R ⊗[F] E) (i : ι) :
    (Algebra.TensorProduct.basis R' b).repr (tensMap (E := E) φ y) i =
      φ ((Algebra.TensorProduct.basis R b).repr y i) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    simp [tensMap, Algebra.TensorProduct.basis_repr_tmul]
  | add x y hx hy => simp [map_add, hx, hy]
end Ring
section Adele
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {ι : Type} [Fintype ι]
  [DecidableEq ι]
theorem split_inj (b : Module.Basis ι F E) (y : AF F ⊗[F] E) (h1 : tensMap (E := E) (fstA F) y = 0)
    (h2 : tensMap (E := E) (sndA F) y = 0) : y = 0 := by
  apply (Algebra.TensorProduct.basis (AF F) b).repr.injective
  ext i
  have e1 := repr_tensMap b (fstA F) y i
  have e2 := repr_tensMap b (sndA F) y i
  rw [h1, map_zero, Finsupp.zero_apply] at e1
  rw [h2, map_zero, Finsupp.zero_apply] at e2
  rw [map_zero, Finsupp.zero_apply]
  exact Prod.ext e1.symm e2.symm
theorem split_surj (b : Module.Basis ι F E) (y1 : Ainf F ⊗[F] E) (y2 : Af F ⊗[F] E) :
    ∃ y : AF F ⊗[F] E, tensMap (E := E) (fstA F) y = y1 ∧ tensMap (E := E) (sndA F) y = y2 := by
  let c : ι → AF F := fun i =>
    ((Algebra.TensorProduct.basis (Ainf F) b).repr y1 i, (Algebra.TensorProduct.basis (Af F) b).repr y2 i)
  have hc : ∀ i, (Algebra.TensorProduct.basis (AF F) b).repr
      ((Algebra.TensorProduct.basis (AF F) b).equivFun.symm c) i = c i := by
    intro i
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  refine ⟨(Algebra.TensorProduct.basis (AF F) b).equivFun.symm c, ?_, ?_⟩
  · apply (Algebra.TensorProduct.basis (Ainf F) b).repr.injective
    ext i
    rw [repr_tensMap, hc]
    rfl
  · apply (Algebra.TensorProduct.basis (Af F) b).repr.injective
    ext i
    rw [repr_tensMap, hc]
    rfl
theorem mat_ext (b : Module.Basis ι F E) {m : Type} {X Y : Matrix m m (AF F ⊗[F] E)}
    (h1 : X.map (tensMap (E := E) (fstA F)) = Y.map (tensMap (E := E) (fstA F)))
    (h2 : X.map (tensMap (E := E) (sndA F)) = Y.map (tensMap (E := E) (sndA F))) : X = Y := by
  ext i j
  have a1 := congrFun (congrFun h1 i) j
  have a2 := congrFun (congrFun h2 i) j
  simp only [Matrix.map_apply] at a1 a2
  exact sub_eq_zero.mp (split_inj b _ (by rw [map_sub, a1, sub_self]) (by rw [map_sub, a2, sub_self]))
def liftM (b : Module.Basis ι F E) {m : Type} (X : Matrix m m (Ainf F ⊗[F] E)) (Y : Matrix m m (Af F ⊗[F] E)) :
    Matrix m m (AF F ⊗[F] E) :=
  fun i j => (split_surj b (X i j) (Y i j)).choose
theorem liftM_fst (b : Module.Basis ι F E) {m : Type} (X : Matrix m m (Ainf F ⊗[F] E)) (Y : Matrix m m (Af F ⊗[F] E)) :
    (liftM b X Y).map (tensMap (E := E) (fstA F)) = X := by
  ext i j
  exact (split_surj b (X i j) (Y i j)).choose_spec.1
theorem liftM_snd (b : Module.Basis ι F E) {m : Type} (X : Matrix m m (Ainf F ⊗[F] E)) (Y : Matrix m m (Af F ⊗[F] E)) :
    (liftM b X Y).map (tensMap (E := E) (sndA F)) = Y := by
  ext i j
  exact (split_surj b (X i j) (Y i j)).choose_spec.2
end Adele
section Grp
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E)
theorem ha_ext {R : Type} [CommRing R] [Algebra F R] {g h : HA R σ J}
    (e : ((HA.mat R σ J g : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E)) =
      ((HA.mat R σ J h : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E))) : g = h :=
  Subtype.ext (Units.ext e)
theorem haMap_mat {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (g : HA R σ J) :
    ((HA.mat R' σ J (haMap σ J φ g) : GL (Fin M) (R' ⊗[F] E)) : Matrix (Fin M) (Fin M) (R' ⊗[F] E)) =
      ((HA.mat R σ J g : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E)).map (tensMap φ) :=
  rfl
theorem one_mat {R : Type} [CommRing R] [Algebra F R] :
    ((HA.mat R σ J 1 : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E)) = 1 :=
  rfl
theorem JR_map {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R') :
    (JR R J).map (tensMap (E := E) φ) = JR R' J := by
  ext i j
  simp [JR, tensMap_inclR]
theorem splitA_injective {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) :
    Function.Injective (splitA (F := F) σ J) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h1 := congrArg (fun k : HA (Ainf F) σ J × HA (Af F) σ J =>
    ((HA.mat (Ainf F) σ J k.1 : GL (Fin M) (Ainf F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Ainf F ⊗[F] E))) hg
  have h2 := congrArg (fun k : HA (Ainf F) σ J × HA (Af F) σ J =>
    ((HA.mat (Af F) σ J k.2 : GL (Fin M) (Af F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Af F ⊗[F] E))) hg
  simp only [splitA, MonoidHom.prod_apply, Prod.fst_one, Prod.snd_one] at h1 h2
  rw [haMap_mat, one_mat] at h1 h2
  apply ha_ext
  rw [one_mat]
  apply mat_ext b
  · rw [h1, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [h2, Matrix.map_one _ (map_zero _) (map_one _)]
theorem splitA_surjective {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) :
    Function.Surjective (splitA (F := F) σ J) := by
  rintro ⟨a, c⟩
  let A : GL (Fin M) (Ainf F ⊗[F] E) := HA.mat _ σ J a
  let C : GL (Fin M) (Af F ⊗[F] E) := HA.mat _ σ J c
  have hmul : liftM b (A : Matrix (Fin M) (Fin M) _) (C : Matrix (Fin M) (Fin M) _) *
      liftM b ((A⁻¹ : GL (Fin M) _) : Matrix (Fin M) (Fin M) _) ((C⁻¹ : GL (Fin M) _) : Matrix (Fin M) (Fin M) _) = 1 := by
    apply mat_ext b
    · rw [Matrix.map_mul, liftM_fst, liftM_fst, Matrix.map_one _ (map_zero _) (map_one _)]
      exact A.mul_inv
    · rw [Matrix.map_mul, liftM_snd, liftM_snd, Matrix.map_one _ (map_zero _) (map_one _)]
      exact C.mul_inv
  have hmul' : liftM b ((A⁻¹ : GL (Fin M) _) : Matrix (Fin M) (Fin M) _) ((C⁻¹ : GL (Fin M) _) : Matrix (Fin M) (Fin M) _) *
      liftM b (A : Matrix (Fin M) (Fin M) _) (C : Matrix (Fin M) (Fin M) _) = 1 := by
    apply mat_ext b
    · rw [Matrix.map_mul, liftM_fst, liftM_fst, Matrix.map_one _ (map_zero _) (map_one _)]
      exact A.inv_mul
    · rw [Matrix.map_mul, liftM_snd, liftM_snd, Matrix.map_one _ (map_zero _) (map_one _)]
      exact C.inv_mul
  let u : GL (Fin M) (AF F ⊗[F] E) := ⟨_, _, hmul, hmul'⟩
  have hA : Formalism.UG.cT (sigR (Ainf F) σ) (A : Matrix (Fin M) (Fin M) _) * JR (Ainf F) J * (A : Matrix (Fin M) (Fin M) _) =
      JR (Ainf F) J := a.2
  have hC : Formalism.UG.cT (sigR (Af F) σ) (C : Matrix (Fin M) (Fin M) _) * JR (Af F) J * (C : Matrix (Fin M) (Fin M) _) =
      JR (Af F) J := c.2
  have hu : u ∈ HR (AF F) σ J := by
    show Formalism.UG.cT (sigR (AF F) σ) (u : Matrix (Fin M) (Fin M) _) * JR (AF F) J * (u : Matrix (Fin M) (Fin M) _) =
      JR (AF F) J
    apply mat_ext b
    · rw [Matrix.map_mul, Matrix.map_mul, ← Formalism.UG.P.incl_cT_map _ (sigR (Ainf F) σ) _ (tensMap_sigR _ σ),
        JR_map]
      show Formalism.UG.cT _ ((liftM b _ _).map _) * _ * (liftM b _ _).map _ = _
      rw [liftM_fst]
      exact hA
    · rw [Matrix.map_mul, Matrix.map_mul, ← Formalism.UG.P.incl_cT_map _ (sigR (Af F) σ) _ (tensMap_sigR _ σ),
        JR_map]
      show Formalism.UG.cT _ ((liftM b _ _).map _) * _ * (liftM b _ _).map _ = _
      rw [liftM_snd]
      exact hC
  refine ⟨⟨u, hu⟩, ?_⟩
  refine Prod.ext (ha_ext σ J ?_) (ha_ext σ J ?_)
  · exact liftM_fst b _ _
  · exact liftM_snd b _ _
end Grp
end Formalism.L2.SG.Pf.Meas
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.Meas
open Formalism.L2.SG.Measures
section Top
variable {F E : Type} [Field F] [Field E] [Algebra F E] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem tensMap_cont (b : Module.Basis ι F E) {R R' : Type} [CommRing R] [Algebra F R] [TopologicalSpace R]
    [IsTopologicalRing R] [CommRing R'] [Algebra F R'] [TopologicalSpace R'] [IsTopologicalRing R']
    (φ : R →ₐ[F] R') (hφ : Continuous φ) : Continuous (tensMap (E := E) φ) := by
  have : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  have : IsModuleTopology R' (R' ⊗[F] E) := ⟨rfl⟩
  have : ContinuousAdd (R ⊗[F] E) := IsModuleTopology.toContinuousAdd R (R ⊗[F] E)
  have : ContinuousAdd (R' ⊗[F] E) := IsModuleTopology.toContinuousAdd R' (R' ⊗[F] E)
  let e := (Algebra.TensorProduct.basis R b).equivFun
  let e' := (Algebra.TensorProduct.basis R' b).equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e'.symm := IsModuleTopology.continuous_of_linearMap e'.symm.toLinearMap
  have hfun : (tensMap (E := E) φ : R ⊗[F] E → R' ⊗[F] E) = e'.symm ∘ (fun c i => φ (c i)) ∘ e := by
    funext y
    apply e'.injective
    funext i
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
    simp only [e, e', Module.Basis.equivFun_apply, repr_tensMap]
  rw [hfun]
  exact he'.comp ((continuous_pi fun i => hφ.comp (continuous_apply i)).comp he)
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
theorem haMap_cont {R R' : Type} [CommRing R] [Algebra F R] [TopologicalSpace R]
    [CommRing R'] [Algebra F R'] [TopologicalSpace R'] (φ : R →ₐ[F] R') (hf : Continuous (tensMap (E := E) φ)) :
    Continuous (haMap σ J φ) := by
  have hs : Continuous (fun g : ↥(HR R σ J) => (g : GL (Fin M) (R ⊗[F] E))) := continuous_subtype_val
  have hv : Continuous (fun g : ↥(HR R σ J) =>
      ((g : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E))) :=
    Units.continuous_val.comp hs
  have hi : Continuous (fun g : ↥(HR R σ J) =>
      (((g : GL (Fin M) (R ⊗[F] E))⁻¹ : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E))) :=
    Units.continuous_coe_inv.comp hs
  have hb : Continuous (fun g : ↥(HR R σ J) => Formalism.UG.bc (tensMap (E := E) φ) (g : GL (Fin M) (R ⊗[F] E))) := by
    rw [Units.continuous_iff]
    exact ⟨hv.matrix_map hf, hi.matrix_map hf⟩
  show Continuous (fun g : ↥(HR R σ J) =>
    (⟨Formalism.UG.bc (tensMap (E := E) φ) (g : GL (Fin M) (R ⊗[F] E)), (haMap σ J φ g).2⟩ : ↥(HR R' σ J)))
  exact hb.subtype_mk _
end Top
end Formalism.L2.SG.Pf.Meas
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.Meas
open Formalism.L2.SG.Measures Formalism.IndefR.Eqv.G5
section Iso
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E)
theorem splitA_cont {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) :
    Continuous (splitA (F := F) σ J) := by
  have h1 : Continuous (fstA F) := continuous_fst
  have h2 : Continuous (sndA F) := continuous_snd
  exact (haMap_cont σ J _ (tensMap_cont b _ h1)).prodMk (haMap_cont σ J _ (tensMap_cont b _ h2))
theorem grp_facts (hE : Module.finrank F E = 2) :
    (IsTopologicalGroup (HA (AF F) σ J) ∧ T2Space (HA (AF F) σ J) ∧ LocallyCompactSpace (HA (AF F) σ J) ∧
      SecondCountableTopology (HA (AF F) σ J) ∧ BorelSpace (HA (AF F) σ J)) ∧
    (IsTopologicalGroup (HA (Ainf F) σ J) ∧ T2Space (HA (Ainf F) σ J) ∧ LocallyCompactSpace (HA (Ainf F) σ J) ∧
      SecondCountableTopology (HA (Ainf F) σ J) ∧ BorelSpace (HA (Ainf F) σ J)) ∧
    (IsTopologicalGroup (HA (Af F) σ J) ∧ T2Space (HA (Af F) σ J) ∧ LocallyCompactSpace (HA (Af F) σ J) ∧
      SecondCountableTopology (HA (Af F) σ J) ∧ BorelSpace (HA (Af F) σ J)) := by
  obtain ⟨a1, a2, a3⟩ := af_facts F
  have : T2Space (Ainf F) := t2Space_Ainf
  have : SecondCountableTopology (Ainf F) := ainf_secondCountable
  have : T2Space (Af F) := finite_adeles_t2
  have : LocallyCompactSpace (Af F) := af_locallyCompact
  have : SecondCountableTopology (Af F) := af_secondCountable
  exact ⟨ha_facts (AF F) hE σ J, ha_facts (Ainf F) hE σ J, ha_facts (Af F) hE σ J⟩
def sA (hE : Module.finrank F E = 2) : HA (AF F) σ J ≃ₜ* HA (Ainf F) σ J × HA (Af F) σ J :=
  haveI : Module.Finite F E := Module.finite_of_finrank_eq_succ hE
  let b : Module.Basis (Fin 2) F E := Module.finBasisOfFinrankEq F E hE
  { toMulEquiv := MulEquiv.ofBijective (splitA σ J) ⟨splitA_injective σ J b, splitA_surjective σ J b⟩
    continuous_toFun := splitA_cont σ J b
    continuous_invFun := by
      obtain ⟨⟨g1, g2, g3, g4, g5⟩, ⟨h1, h2, h3, h4, h5⟩, ⟨k1, k2, k3, k4, k5⟩⟩ := grp_facts σ J hE
      have ho : IsOpenMap (splitA (F := F) σ J) :=
        MonoidHom.isOpenMap_of_sigmaCompact _ (splitA_surjective σ J b) (splitA_cont σ J b)
      exact ((MulEquiv.ofBijective (splitA σ J) ⟨splitA_injective σ J b,
        splitA_surjective σ J b⟩).toEquiv.toHomeomorphOfContinuousOpen (splitA_cont σ J b) ho).symm.continuous }
end Iso
end Formalism.L2.SG.Pf.Meas
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.Meas
open Formalism.L2.SG.Measures Formalism.L2.SG.AdBridge Formalism.MainNotions.S
variable (I : AutInst)
theorem finrank_two : Module.finrank I.F I.E = 2 := by
  rw [Module.finrank_eq_card_basis (Formalism.L2.SG.Pf.bas I)]
  simp
theorem tauF_eq (y : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF I.F ⊗[I.F] I.E) :
    tauF I y = Algebra.TensorProduct.comm I.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af I.F) I.E (tensMap (E := I.E) (sndA I.F) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [tauF_tmul]
    simp [tensMap]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]
variable (hb : AdBridgeIso I)
theorem cross_fin (s : I.Ginf) : (splitA I.cm.sig I.J (toHA I hb (s, 1))).2 = 1 := by
  have hB := (toHA_isBridge I hb (s, 1)).2
  apply ha_ext
  show (hmat I (toHA I hb (s, 1))).map (tensMap (E := I.E) (sndA I.F)) = 1
  ext i j
  apply (Algebra.TensorProduct.comm I.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af I.F) I.E).injective
  have h := congrFun (congrFun hB i) j
  simp only [ofHAFin, Matrix.map_apply] at h
  rw [Matrix.map_apply, ← tauF_eq, ← h]
  show I.fmat (1 : I.Gf) i j = _
  have h1 : I.fmat (1 : I.Gf) = 1 := by simp [AutInst.fmat]
  rw [h1, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem theta_zero_fst (y : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF I.F ⊗[I.F] I.E) (h : ∀ v, thetaV I v y = 0) :
    tensMap (E := I.E) (fstA I.F) y = 0 := by
  have hc : ∀ k, fstA I.F ((Formalism.L2.SG.Pf.alg_B I).repr y k) = 0 := by
    intro k
    funext v
    have := Formalism.L2.SG.Pf.alg_inf_inj I v _ _ (by rw [← Formalism.L2.SG.Pf.alg_theta]; exact h v)
    fin_cases k
    · exact this.1
    · exact this.2
  apply (Algebra.TensorProduct.basis (Ainf I.F) (Formalism.L2.SG.Pf.bas I)).repr.injective
  ext k
  rw [repr_tensMap, map_zero, Finsupp.zero_apply]
  exact hc k
theorem cross_inf (x : I.Gf) : (splitA I.cm.sig I.J (toHA I hb (1, x))).1 = 1 := by
  apply ha_ext
  show (hmat I (toHA I hb (1, x))).map (tensMap (E := I.E) (fstA I.F)) = 1
  have hM : ∀ v, (hmat I (toHA I hb (1, x))).map (thetaV I v) = 1 := by
    intro v
    have hB := (toHA_isBridge I hb (1, x)).1 v
    have h1 : uMat ((1 : I.Ginf) v) = 1 := by simp [uMat]
    have hB' : uMat (((1, x) : I.GA).1 v) = 1 := h1
    rw [hB'] at hB
    have hP : IsUnit (I.P v).det := (Matrix.isUnit_iff_isUnit_det _).mp (I.P_unit v)
    have := congrArg (fun Q => I.P v * Q * (I.P v)⁻¹) hB
    simp only [ofHAInf] at this
    rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hP] at this
    have e : I.P v * ((I.P v)⁻¹ * (hmat I (toHA I hb (1, x))).map (thetaV I v) * I.P v) * (I.P v)⁻¹ =
        (hmat I (toHA I hb (1, x))).map (thetaV I v) := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one,
        Matrix.mul_nonsing_inv_cancel_left _ _ hP]
    exact e.symm.trans this.symm
  ext i j
  rw [Matrix.map_apply]
  have h0 : tensMap (E := I.E) (fstA I.F) (hmat I (toHA I hb (1, x)) i j - (1 : Matrix (Fin I.n) (Fin I.n) _) i j) = 0 := by
    apply theta_zero_fst
    intro v
    have := congrFun (congrFun (hM v) i) j
    rw [Matrix.map_apply] at this
    rw [map_sub, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp
end Formalism.L2.SG.Pf.Meas
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.Meas
open Formalism.L2.SG.Measures Formalism.L2.SG.AdBridge Formalism.L2.SG.MExistsCut Formalism.IndefR.Eqv.G5
variable (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I)
def Phi : I.GA ≃ₜ* HA (Ainf I.F) I.cm.sig I.J × HA (Af I.F) I.cm.sig I.J :=
  (toHA I hb).trans (sA I.cm.sig I.J (finrank_two I))
theorem Phi_apply (p : I.GA) : Phi I hb p = splitA I.cm.sig I.J (toHA I hb p) := rfl
theorem toFinI_one : toFinI I hb 1 = 1 := by
  unfold toFinI
  have : ((1 : I.Ginf), (1 : I.Gf)) = (1 : I.GA) := rfl
  rw [this, map_one, map_one]
  rfl
theorem toInfI_one : toInfI I hb 1 = 1 := by
  unfold toInfI
  have : ((1 : I.Ginf), (1 : I.Gf)) = (1 : I.GA) := rfl
  rw [this, map_one, map_one]
  rfl
theorem Phi_pair (s : I.Ginf) (x : I.Gf) : Phi I hb (s, x) = (toInfI I hb s, toFinI I hb x) := by
  have hsx : ((s, x) : I.GA) = (s, 1) * (1, x) := by simp
  rw [hsx, map_mul, Phi_apply, Phi_apply]
  refine Prod.ext ?_ ?_
  · show (splitA I.cm.sig I.J (toHA I hb (s, 1))).1 * (splitA I.cm.sig I.J (toHA I hb (1, x))).1 = _
    rw [cross_inf I hb x, mul_one]
    rfl
  · show (splitA I.cm.sig I.J (toHA I hb (s, 1))).2 * (splitA I.cm.sig I.J (toHA I hb (1, x))).2 = _
    rw [cross_fin I hb s, one_mul]
    rfl
def eInf : I.Ginf ≃ₜ* HA (Ainf I.F) I.cm.sig I.J where
  toFun := toInfI I hb
  invFun k := ((Phi I hb).symm (k, 1)).1
  left_inv s := by
    show ((Phi I hb).symm (toInfI I hb s, 1)).1 = s
    rw [← toFinI_one I hb, ← Phi_pair, ContinuousMulEquiv.symm_apply_apply]
  right_inv k := by
    show toInfI I hb ((Phi I hb).symm (k, 1)).1 = k
    have := Phi_pair I hb ((Phi I hb).symm (k, 1)).1 ((Phi I hb).symm (k, 1)).2
    rw [Prod.mk.eta, ContinuousMulEquiv.apply_symm_apply] at this
    exact (congrArg Prod.fst this).symm
  map_mul' s t := by
    show (splitA I.cm.sig I.J (toHA I hb (s * t, 1))).1 =
      (splitA I.cm.sig I.J (toHA I hb (s, 1))).1 * (splitA I.cm.sig I.J (toHA I hb (t, 1))).1
    have : ((s * t, 1) : I.GA) = (s, 1) * (t, 1) := by simp
    rw [this, map_mul, map_mul]
    rfl
  continuous_toFun := continuous_fst.comp ((Phi I hb).continuous.comp (continuous_id.prodMk continuous_const))
  continuous_invFun := continuous_fst.comp ((Phi I hb).symm.continuous.comp (continuous_id.prodMk continuous_const))
def eFin : I.Gf ≃ₜ* HA (Af I.F) I.cm.sig I.J where
  toFun := toFinI I hb
  invFun k := ((Phi I hb).symm (1, k)).2
  left_inv x := by
    show ((Phi I hb).symm (1, toFinI I hb x)).2 = x
    rw [← toInfI_one I hb, ← Phi_pair, ContinuousMulEquiv.symm_apply_apply]
  right_inv k := by
    show toFinI I hb ((Phi I hb).symm (1, k)).2 = k
    have := Phi_pair I hb ((Phi I hb).symm (1, k)).1 ((Phi I hb).symm (1, k)).2
    rw [Prod.mk.eta, ContinuousMulEquiv.apply_symm_apply] at this
    exact (congrArg Prod.snd this).symm
  map_mul' x y := by
    show (splitA I.cm.sig I.J (toHA I hb (1, x * y))).2 =
      (splitA I.cm.sig I.J (toHA I hb (1, x))).2 * (splitA I.cm.sig I.J (toHA I hb (1, y))).2
    have : ((1, x * y) : I.GA) = (1, x) * (1, y) := by simp
    rw [this, map_mul, map_mul]
    rfl
  continuous_toFun := continuous_snd.comp ((Phi I hb).continuous.comp (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_snd.comp ((Phi I hb).symm.continuous.comp (continuous_const.prodMk continuous_id))
end Formalism.L2.SG.Pf.Meas
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.Meas
open Formalism.L2.SG.Measures Formalism.L2.SG.AdBridge Formalism.L2.SG.MExistsCut Formalism.IndefR.Eqv.G5 Formalism.L2.SG.Sub
section Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E)
theorem fv_grp (hE : Module.finrank F E = 2) (v : HeightOneSpectrum (𝓞 F)) :
    IsTopologicalGroup (HA (Fv F v) σ J) ∧ T2Space (HA (Fv F v) σ J) ∧ LocallyCompactSpace (HA (Fv F v) σ J) ∧
      SecondCountableTopology (HA (Fv F v) σ J) ∧ BorelSpace (HA (Fv F v) σ J) := by
  have := fv_locallyCompact (F := F) v
  have := fv_secondCountable (F := F) v
  exact ha_facts (Fv F v) hE σ J
theorem stabT_closed (hE : Module.finrank F E = 2) {a : ℕ} (X0 : Fin a → Fin M → E) :
    IsClosed (stabT (AF F) σ J X0 : Set (HA (AF F) σ J)) := by
  obtain ⟨a1, a2, a3⟩ := af_facts F
  obtain ⟨t1, t2, -, -, -⟩ := tens_facts (E := E) (AF F) hE
  have hs : Continuous (fun g : ↥(HR (AF F) σ J) => (g : GL (Fin M) (AF F ⊗[F] E))) := continuous_subtype_val
  have hv : Continuous (fun g : HA (AF F) σ J =>
      ((HA.mat (AF F) σ J g : GL (Fin M) (AF F ⊗[F] E)) : Matrix (Fin M) (Fin M) (AF F ⊗[F] E))) :=
    Units.continuous_val.comp hs
  have hset : (stabT (AF F) σ J X0 : Set (HA (AF F) σ J)) = ⋂ b, {g : HA (AF F) σ J |
      Matrix.mulVec ((HA.mat (AF F) σ J g : GL (Fin M) (AF F ⊗[F] E)) : Matrix (Fin M) (Fin M) (AF F ⊗[F] E))
        (ratV (F := F) (AF F) (X0 b)) = ratV (F := F) (AF F) (X0 b)} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_setOf_eq]
    rw [mem_stabT]
    rfl
  rw [hset]
  exact isClosed_iInter fun b => isClosed_eq (hv.matrix_mulVec continuous_const) continuous_const
theorem stabT_facts (hE : Module.finrank F E = 2) {a : ℕ} (X0 : Fin a → Fin M → E) :
    IsTopologicalGroup (stabT (AF F) σ J X0) ∧ LocallyCompactSpace (stabT (AF F) σ J X0) ∧
      BorelSpace (stabT (AF F) σ J X0) := by
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, -, -⟩ := grp_facts σ J hE
  exact ⟨inferInstance, (stabT_closed σ J hE X0).isClosedEmbedding_subtypeVal.locallyCompactSpace, inferInstance⟩
def haarV (hE : Module.finrank F E = 2) (v : HeightOneSpectrum (𝓞 F)) : Measure (HA (Fv F v) σ J) :=
  haveI := (fv_grp σ J hE v).1
  haveI := (fv_grp σ J hE v).2.2.1
  haveI := (fv_grp σ J hE v).2.2.2.2
  Measure.haar
def haarB (hE : Module.finrank F E = 2) {a : ℕ} (X0 : Fin a → Fin M → E) : Measure (stabT (AF F) σ J X0) :=
  haveI := (stabT_facts σ J hE X0).1
  haveI := (stabT_facts σ J hE X0).2.1
  haveI := (stabT_facts σ J hE X0).2.2
  Measure.haar
end Loc
end Formalism.L2.SG.Pf.Meas
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.Meas
open Formalism.L2.SG.Measures Formalism.L2.SG.AdBridge Formalism.L2.SG.MExistsCut Formalism.IndefR.Eqv.G5
variable (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I)
def mG (μf : Measure I.Gf) [SigmaFinite μf] (r : ℕ) : MeasG I.cm.sig I.J r where
  μG := (I.muA μf).map (toHA I hb)
  μGinf := (Formalism.L2.SG.ProjRows.muInf I).map (toInfI I hb)
  μGf := μf.map (toFinI I hb)
  μGv := fun v => haarV I.cm.sig I.J (finrank_two I) v
  μB := fun X0 => haarB I.cm.sig I.J (finrank_two I) X0
section Norm
variable (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf]
end Norm
end Formalism.L2.SG.Pf.Meas
namespace Formalism.L2.SG.Pf
end Formalism.L2.SG.Pf
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.MExistsCut
namespace Formalism.L2.SG.Pf.Meas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.L2.SG.Pf.Meas
namespace Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def MWExistsStd : Prop :=
  ∀ (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I) (r : ℕ) (e f : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E)
    (T : I.F), (⟨e, f, z⟩ : Formalism.L2.SG.Sub.Frame I.E I.n r).IsStd I.cm.sig I.J T →
    ∀ (muN muH : Measure I.Ginf),
    IsHaarOnSet I (Ninf I e z) muN → IsHaarOnSet I (Hset I (Set.range e ∪ Set.range f ∪ {z})) muH →
    ∃ W : Formalism.L2.SG.Measures.MeasW I.cm.sig I.J (⟨e, f, z⟩ : Formalism.L2.SG.Sub.Frame I.E I.n r), W.IsTextNorm ∧
      Formalism.L2.SG.Measures.amb W.μNinf = muN.map (toInfI I hb) ∧ Formalism.L2.SG.Measures.amb W.μHinf = muH.map (toInfI I hb)
variable (D : D7)
end Formalism.L2.SG.Pf


