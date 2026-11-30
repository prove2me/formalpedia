-- Prove2me | Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:06:37.595401+00:00
-- url     : https://prove2.me/theorems/5ac4686d-6efc-5fb4-8068-88526025c897
-- title:
--   Lintegral Norm Sq Eq To L2
-- statement:
--   Definitions and structural lemmas for Lintegral Norm Sq Eq To L2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralNormSqEqToL2.lean

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFourierGau
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_d4.hex_12.Thm_GlobalTheory_HeisOrtho_heisO_quasi
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_14.hex_10.Thm_GlobalTheory_OrientedHeis_compAt_mul
import Theorems.hex_32.hex_36.Thm_GlobalTheory_OrientedHeis_continuous_symplOH
import Theorems.hex_37.hex_92.Thm_GlobalTheory_OrientedHeis_heisO_quasi
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_WeilVacMove_compAt_mul
import Theorems.hex_17.hex_6e.Thm_GlobalTheory_WeilVacMove_compAt_one
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_99.hex_08.Thm_GlobalTheory_WeilVacMove_heisO_quasi
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
section Mat
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
def unvecL : ((Fin m × Fin n) × O → ℂ) →L[ℝ] (O → Fin m → Fin n → ℂ) :=
  ContinuousLinearMap.pi fun τ => ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj ((i, j), τ)
def vecL : (O → Fin m → Fin n → ℂ) →L[ℝ] ((Fin m × Fin n) × O → ℂ) :=
  ContinuousLinearMap.pi fun p => (ContinuousLinearMap.proj (φ := fun _ : Fin n => ℂ) p.1.2).comp
    ((ContinuousLinearMap.proj (φ := fun _ : Fin m => Fin n → ℂ) p.1.1).comp
      (ContinuousLinearMap.proj (φ := fun _ : O => Fin m → Fin n → ℂ) p.2))
def cpt (v : (Fin m × Fin n) × O → ℂ) (τ : O) : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => v ((i, j), τ)
def blk (b : O → Matrix (Fin m) (Fin m) ℂ) (a : O → Matrix (Fin n) (Fin n) ℂ) :
    Matrix ((Fin m × Fin n) × O) ((Fin m × Fin n) × O) ℂ :=
  blockDiagonal fun τ => b τ ⊗ₖ (a τ)ᵀ
theorem blk_mul (b b' : O → Matrix (Fin m) (Fin m) ℂ) (a a' : O → Matrix (Fin n) (Fin n) ℂ) :
    blk b a * blk b' a' = blk (fun τ => b τ * b' τ) fun τ => a' τ * a τ := by
  simp only [blk, ← blockDiagonal_mul, ← mul_kronecker_mul, transpose_mul]
omit [Fintype O] in
theorem blk_one : blk (O := O) (m := m) (n := n) (fun _ => 1) (fun _ => 1) = 1 := by
  simp only [blk, transpose_one, one_kronecker_one]
  exact blockDiagonal_one
end Mat
section Quasi
variable {X Γ : Type} [AddCommGroup X] [TopologicalSpace X] {r : Γ → X} {q : Γ → X → ℂ}
def QB (r : Γ → X) (q : Γ → X → ℂ) : Submodule ℂ (X →ᵇ ℂ) where
  carrier := {f | ∀ γ w, f (r γ + w) = q γ w * f w}
  add_mem' := fun {f g} hf hg γ w => by
    rw [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.add_apply, hf, hg, mul_add]
  zero_mem' := fun γ w => by simp
  smul_mem' := fun a f hf γ w => by
    rw [BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.smul_apply, hf, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
instance : CompleteSpace (QB r q) := by
  have : IsClosed (QB r q : Set (X →ᵇ ℂ)) := by
    show IsClosed {f : X →ᵇ ℂ | ∀ γ w, f (r γ + w) = q γ w * f w}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun γ => isClosed_iInter fun w => isClosed_eq (continuous_eval_const _)
      (continuous_const.mul (continuous_eval_const _))
  exact this.completeSpace_coe
def ev (r : Γ → X) (q : Γ → X → ℂ) (x : X) : QB r q →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp (QB r q).subtypeL
theorem norm_ev_le (x : X) (f : QB r q) : ‖f.1 x‖ ≤ ‖f‖ := f.1.norm_coe_le_norm x
theorem norm_QB_le (f : QB r q) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f.1 x‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).2 h
theorem QB_ext {f g : QB r q} (h : ∀ x, f.1 x = g.1 x) : f = g := Subtype.ext (BoundedContinuousFunction.ext h)
def mkB (f : X → ℂ) (hc : Continuous f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) (hq : ∀ γ w, f (r γ + w) = q γ w * f w) : QB r q :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hc hb.choose hb.choose_spec, hq⟩
variable [ContinuousAdd X]
def trB (b : X → ℂ) (w : X) (hb : Continuous b) (hn : ∀ x, ‖b x‖ = 1)
    (hq : ∀ f : X → ℂ, (∀ γ x, f (r γ + x) = q γ x * f x) →
      ∀ γ x, b (r γ + x) * f (r γ + x + w) = q γ x * (b x * f (x + w))) : QB r q →L[ℂ] QB r q :=
  LinearMap.mkContinuous
    { toFun := fun f => mkB (fun x => b x * f.1 (x + w)) (hb.mul (f.1.continuous.comp (continuous_add_right w)))
        ⟨‖f‖, fun x => by rw [norm_mul, hn, one_mul]; exact norm_ev_le _ f⟩ (hq f.1 f.2)
      map_add' := fun f g => QB_ext fun x => mul_add _ _ _
      map_smul' := fun a f => QB_ext fun x => mul_left_comm _ _ _ }
    1 fun f => by
      rw [one_mul]
      refine norm_QB_le _ (norm_nonneg _) fun x => ?_
      show ‖b x * f.1 (x + w)‖ ≤ _
      rw [norm_mul, hn, one_mul]; exact norm_ev_le _ f
def toL2 [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (r : Γ → X) (q : Γ → X → ℂ) (ν : Measure X)
    [IsFiniteMeasure ν] : QB r q →L[ℂ] Lp ℂ 2 ν :=
  (BoundedContinuousFunction.toLp 2 ν ℂ).comp (QB r q).subtypeL
end Quasi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
abbrev BB (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) : Submodule ℂ (WO S T →ᵇ ℂ) :=
  QB (ratW T S) fun γ w => ψ (-(symplOH S T (ratW T S γ) w))
instance : IsTopologicalAddGroup (WO S T) := (GlobalTheory.AdelicMatrixLattice.lattice D T S).1
def rhoB (hψ : IsStdChar D ψ (-1)) (w : WO S T) : BB ψ S T →L[ℂ] BB ψ S T :=
  trB (fun x => ψ (symplOH S T x w)) w (hψ.1.1.comp (continuous_symplOH continuous_id continuous_const))
    (fun _ => hψ.1.2.1 _) fun f hf => heisO_quasi w f hf
abbrev Ix (S T : HSp D) : Type := (Fin T.rank × Fin S.rank) × D.what₂.Tau
def iotaV (σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D) (S T : HSp D) (v : Ix S T → ℂ) : WO S T := iotaW σ T S (unvecL v)
open Classical in

def HM (S T : HSp D) : Matrix (Ix S T) (Ix S T) ℂ :=
  blk (fun τ => ((2 * (tauE D τ D.host.xi0).im : ℝ) : ℂ) • gramAt D T τ) fun τ => (gramAt D S τ)⁻¹
def rhoV (hψ : IsStdChar D ψ (-1)) (σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D) (S T : HSp D) (v : Ix S T → ℂ) :
    BB ψ S T →L[ℂ] BB ψ S T := rhoB hψ (iotaV σ S T v)
open Classical in

def mM (θ : InfFam D) (S T : HSp D) : GA D S × GA D T →* Matrix (Ix S T) (Ix S T) ℂ where
  toFun p := blk (fun τ => compAt θ τ (Formalism.L2.Theta.mt T p.2)) fun τ => compAt θ τ (Formalism.L2.Theta.mt S p.1⁻¹)
  map_one' := by
    simp only [Prod.snd_one, Prod.fst_one, inv_one, GlobalTheory.WeilVacMove.mt_one, GlobalTheory.WeilVacMove.compAt_one]
    exact blk_one
  map_mul' p q := by
    rw [blk_mul]
    simp only [Prod.snd_mul, Prod.fst_mul, _root_.mul_inv_rev, GlobalTheory.WeilVacMove.mt_mul, GlobalTheory.WeilVacMove.compAt_mul]
end GlobalTheory.RealWeil
end


