-- Prove2me | Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyGroupAlgebraCentreLatticeAction
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyGroupAlgebraCentreLatticeAction
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:38:04.106334+00:00
-- url     : https://prove2.me/theorems/cb118b8c-2c91-546a-94e3-a08e9fb74b7b
-- title:
--   Nonempty Group Algebra Centre Lattice Action
-- statement:
--   Definitions and structural lemmas for Nonempty Group Algebra Centre Lattice Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyGroupAlgebraCentreLatticeAction.lean

import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComparisonMapIntertwinesGroupAlgebraActionStatement
import Definitions.hex_2d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemHeckeEigOfImageMovedByCentreStatement
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegralStatement
import Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddValuationNonnegRingOfIntegersNumberFieldStatement
import Definitions.hex_ee.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIntegralPreservesLocalisedLatticeImageStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf Formalism.MainNotions.PairedCharacterCondition
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CenOAct
theorem mapCoef_eq {A B M : Type} [Semiring A] [Semiring B] [Monoid M] (f : A →+* B) (z : MonoidAlgebra A M) :
    mapCoef f z = MonoidAlgebra.mapRingHom M f z := by
  apply MonoidAlgebra.ext
  ext g
  simp [mapCoef, MonoidAlgebra.coeff_mapRingHom]
theorem mapCoef_mem_center {A B G : Type} [CommSemiring A] [CommSemiring B] [Group G] (f : A →+* B)
    (z : MonoidAlgebra A G) (hz : z ∈ Subalgebra.center A (MonoidAlgebra A G)) :
    mapCoef f z ∈ Subalgebra.center B (MonoidAlgebra B G) := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro b
  rw [mapCoef_eq]
  induction b using MonoidAlgebra.induction_on with
  | of k =>
    have h := congrArg (MonoidAlgebra.mapRingHom G f) (hz (MonoidAlgebra.of A G k))
    rw [map_mul, map_mul] at h
    have hs : MonoidAlgebra.mapRingHom G f (MonoidAlgebra.of A G k) = MonoidAlgebra.of B G k := by
      simp [MonoidAlgebra.of_apply]
    rwa [hs] at h
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]
variable {D : D7}
theorem onMt_of_mem (μ : D.what₂.Tup) (j : ℕ) (z : MonoidAlgebra ℂ (G0g D.nd))
    (h : z ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd))) :
    D.ntypes.onMt μ j z = D.ntypes.cenMt μ j ⟨z, h⟩ := by
  unfold Formalism.BasicNotions.NTypes.onMt
  rw [dif_pos h]
abbrev CenR (D : D7) (i : D.nd.Loc) : Subalgebra (D.nd.O i) (MonoidAlgebra (D.nd.O i) (G0g D.nd)) :=
  Subalgebra.center (D.nd.O i) (MonoidAlgebra (D.nd.O i) (G0g D.nd))
variable (D) in

def psi (i : D.nd.Loc) (z : MonoidAlgebra (D.nd.O i) (G0g D.nd)) :
    Module.End ℂ (D.what₂.Mt (D.nd.mu i) (D.nd.j i)) :=
  D.ntypes.onMt (D.nd.mu i) (D.nd.j i) (mapCoef (iotaO D.nd D.naut i) z)
theorem psi_mul (i : D.nd.Loc) (a b : MonoidAlgebra (D.nd.O i) (G0g D.nd)) (ha : a ∈ CenR D i)
    (hb : b ∈ CenR D i) : psi D i (a * b) = psi D i a * psi D i b := by
  have ha' := mapCoef_mem_center (iotaO D.nd D.naut i) a ha
  have hb' := mapCoef_mem_center (iotaO D.nd D.naut i) b hb
  unfold psi
  rw [mapCoef_eq, map_mul, ← mapCoef_eq, ← mapCoef_eq, onMt_of_mem _ _ _ (Subalgebra.mul_mem _ ha' hb'),
    onMt_of_mem _ _ _ ha', onMt_of_mem _ _ _ hb', ← map_mul]
  rfl
theorem psi_add (i : D.nd.Loc) (a b : MonoidAlgebra (D.nd.O i) (G0g D.nd)) (ha : a ∈ CenR D i)
    (hb : b ∈ CenR D i) : psi D i (a + b) = psi D i a + psi D i b := by
  have ha' := mapCoef_mem_center (iotaO D.nd D.naut i) a ha
  have hb' := mapCoef_mem_center (iotaO D.nd D.naut i) b hb
  unfold psi
  rw [mapCoef_eq, map_add, ← mapCoef_eq, ← mapCoef_eq, onMt_of_mem _ _ _ (Subalgebra.add_mem _ ha' hb'),
    onMt_of_mem _ _ _ ha', onMt_of_mem _ _ _ hb', ← map_add]
  rfl
theorem psi_smul (i : D.nd.Loc) (c : D.nd.O i) (a : MonoidAlgebra (D.nd.O i) (G0g D.nd)) (ha : a ∈ CenR D i) :
    psi D i (c • a) = iotaO D.nd D.naut i c • psi D i a := by
  have ha' := mapCoef_mem_center (iotaO D.nd D.naut i) a ha
  have hs : mapCoef (iotaO D.nd D.naut i) (c • a) = iotaO D.nd D.naut i c • mapCoef (iotaO D.nd D.naut i) a := by
    rw [mapCoef_eq, mapCoef_eq, Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.mapRingHom_single]
  unfold psi
  rw [hs, onMt_of_mem _ _ _ (Subalgebra.smul_mem _ ha' _), onMt_of_mem _ _ _ ha', ← map_smul]
  rfl
theorem psi_one (i : D.nd.Loc) : psi D i 1 = 1 := by
  unfold psi
  rw [mapCoef_eq, map_one, onMt_of_mem _ _ _ (Subalgebra.one_mem _)]
  exact map_one _
theorem psi_zero (i : D.nd.Loc) : psi D i 0 = 0 := by
  unfold psi
  rw [mapCoef_eq, map_zero, onMt_of_mem _ _ _ (Subalgebra.zero_mem _)]
  exact map_zero _
theorem psi_algebraMap (i : D.nd.Loc) (c : D.nd.O i) :
    psi D i (algebraMap (D.nd.O i) (MonoidAlgebra (D.nd.O i) (G0g D.nd)) c) = iotaO D.nd D.naut i c • 1 := by
  rw [Algebra.algebraMap_eq_smul_one, psi_smul i c 1 (Subalgebra.one_mem _), psi_one]
variable {i : D.nd.Loc}
def J (S : Sec D i) (m : D.nd.Mt i) : D.what₂.Mt (D.nd.mu i) (D.nd.j i) :=
  S.Φ ((1 : KK D.nd i) ⊗ₜ[D.nd.O i] m)
theorem J_add (S : Sec D i) (m m' : D.nd.Mt i) : J S (m + m') = J S m + J S m' := by
  simp [J, TensorProduct.tmul_add]
theorem smul_tmul_eq (S : Sec D i) (c : D.nd.O i) (v : TensorProduct (D.nd.O i) (KK D.nd i) (D.nd.Mt i)) :
    S.Φ (c • v) = iotaO D.nd D.naut i c • S.Φ v := by
  rw [← algebraMap_smul (KK D.nd i) c v, S.semi]
  rfl
theorem J_smul (S : Sec D i) (c : D.nd.O i) (m : D.nd.Mt i) : J S (c • m) = iotaO D.nd D.naut i c • J S m := by
  unfold J
  rw [TensorProduct.tmul_smul, smul_tmul_eq]
theorem mk_one_inj : Function.Injective (fun m : D.nd.Mt i => (1 : KK D.nd i) ⊗ₜ[D.nd.O i] m) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := D.nd.Mt i)
    (Algebra.linearMap (D.nd.O i) (KK D.nd i)) (IsFractionRing.injective (D.nd.O i) (KK D.nd i))
  intro m m' hm
  have e : ∀ m : D.nd.Mt i, (1 : KK D.nd i) ⊗ₜ[D.nd.O i] m =
      LinearMap.rTensor (D.nd.Mt i) (Algebra.linearMap (D.nd.O i) (KK D.nd i)) ((TensorProduct.lid (D.nd.O i) (D.nd.Mt i)).symm m) := by
    intro m
    simp
  dsimp only at hm
  rw [e, e] at hm
  exact (TensorProduct.lid (D.nd.O i) (D.nd.Mt i)).symm.injective (h hm)
theorem J_inj (S : Sec D i) : Function.Injective (J S) := fun _ _ h => mk_one_inj (S.inj h)
section Build
variable (S : Sec D i)
  (hL : ∀ z ∈ CenR D i, ∀ m : D.nd.Mt i, ∃ m' : D.nd.Mt i, J S m' = psi D i z (J S m))
def zL (z : CenR D i) : Module.End (D.nd.O i) (D.nd.Mt i) where
  toFun m := (hL z z.2 m).choose
  map_add' m m' := J_inj S (by
    have h1 := (hL z z.2 (m + m')).choose_spec
    have h2 := (hL z z.2 m).choose_spec
    have h3 := (hL z z.2 m').choose_spec
    rw [h1, J_add S m m', J_add, h2, h3, map_add])
  map_smul' c m := J_inj S (by
    have h1 := (hL z z.2 (c • m)).choose_spec
    have h2 := (hL z z.2 m).choose_spec
    simp only [RingHom.id_apply]
    rw [h1, J_smul S c m, J_smul, h2, map_smul])
theorem zL_spec (z : CenR D i) (m : D.nd.Mt i) : J S (zL S hL z m) = psi D i z (J S m) :=
  (hL z z.2 m).choose_spec
theorem end_ext (A B : Module.End (D.nd.O i) (D.nd.Mt i)) (h : ∀ m, J S (A m) = J S (B m)) : A = B :=
  LinearMap.ext fun m => J_inj S (h m)
def zA : CenR D i →ₐ[D.nd.O i] Module.End (D.nd.O i) (D.nd.Mt i) where
  toFun := zL S hL
  map_one' := end_ext S _ _ fun m => by
    rw [zL_spec]
    change psi D i 1 (J S m) = J S m
    rw [psi_one]; rfl
  map_mul' z z' := end_ext S _ _ fun m => by
    rw [zL_spec, Module.End.mul_apply, zL_spec, zL_spec]
    change psi D i ((z : MonoidAlgebra (D.nd.O i) (G0g D.nd)) * z') (J S m) = _
    rw [psi_mul i _ _ z.2 z'.2]; rfl
  map_zero' := end_ext S _ _ fun m => by
    rw [zL_spec]
    change psi D i 0 (J S m) = J S 0
    rw [psi_zero, LinearMap.zero_apply]
    simp [J]
  map_add' z z' := end_ext S _ _ fun m => by
    rw [zL_spec, LinearMap.add_apply, J_add, zL_spec, zL_spec]
    change psi D i ((z : MonoidAlgebra (D.nd.O i) (G0g D.nd)) + z') (J S m) = _
    rw [psi_add i _ _ z.2 z'.2]; rfl
  commutes' c := end_ext S _ _ fun m => by
    rw [zL_spec]
    change psi D i (algebraMap (D.nd.O i) (MonoidAlgebra (D.nd.O i) (G0g D.nd)) c) (J S m) = _
    rw [psi_algebraMap, Module.algebraMap_end_apply, J_smul]
    rfl
end Build
section Laws
variable (S : Sec D i)
  (hL : ∀ z ∈ CenR D i, ∀ m : D.nd.Mt i, ∃ m' : D.nd.Mt i, J S m' = psi D i z (J S m))
end Laws
end GlobalTheory.CenOAct
namespace GlobalTheory.CenOAct
end GlobalTheory.CenOAct


