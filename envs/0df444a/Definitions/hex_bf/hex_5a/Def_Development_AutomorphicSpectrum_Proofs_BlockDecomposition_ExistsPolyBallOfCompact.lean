-- Prove2me | Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:10.11634+00:00
-- url     : https://prove2.me/theorems/bf5a08c1-bcff-5876-963f-0756f3418d7b
-- title:
--   Exists Poly Ball Of Compact
-- statement:
--   Definitions and structural lemmas for Exists Poly Ball Of Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPolyBallOfCompact.lean

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_19.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepsSumEqZero
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_33.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntertwinerOfEquiv
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_66.hex_61.Thm_GlobalTheory_BZMir_MirU_le_Mir
import Theorems.hex_43.hex_8e.Thm_GlobalTheory_CompanionTheory_BZFun_isOpen_addChar_eq_one
import Theorems.hex_b1.hex_54.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_ePG_false_val
import Theorems.hex_77.hex_be.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_ePG_true_val
import Theorems.hex_6a.hex_1f.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Fib_ePG_true_val
import Theorems.hex_33.hex_64.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Fib_fibre_isLocallyConstant_hasCompactSupport
import Theorems.hex_1d.hex_d0.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_mono
import Theorems.hex_c6.hex_a1.Thm_GlobalTheory_CompanionTheory_Rodier_SmIntEl_smInt_add
import Theorems.hex_ec.hex_fb.Thm_GlobalTheory_CompanionTheory_Rodier_SmIntEl_smInt_linear
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
section Abstract
variable {G Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup Z] [Module ℂ Z]
end Abstract
section Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k) in

def uEl (i t : ℕ) (c : Fin (i + 1) → k) (d : Fin (t + 1) → k) : Mir k ((i + 1) + t + 1) :=
  ⟨unip k ((i + 1) + (t + 1)) (Multiplicative.ofAdd (Fin.append c d)), MirU_le_Mir k _ ⟨_, rfl⟩⟩
theorem ePG_inj {i t : ℕ} {a b : Σ x, Two (Fin (i + 1)) (Fin t) x} : ePG i t a = ePG i t b ↔ a = b :=
  (ePG i t).injective.eq_iff
theorem ePG_true_eq (i t : ℕ) (b : Fin (t + 1)) :
    ePG (i + 1) (t + 1) ⟨true, b⟩ = Fin.castSucc (Fin.natAdd (i + 1) b) := by
  apply Fin.ext
  rw [GlobalTheory.CompanionTheory.BZPhiPG.Fib.ePG_true_val]
  simp
theorem ePG_false_eq (i t : ℕ) (a : Fin (i + 1)) :
    ePG (i + 1) (t + 1) ⟨false, Fin.castSucc a⟩ = Fin.castSucc (Fin.castAdd (t + 1) a) := by
  apply Fin.ext
  rw [GlobalTheory.CompanionTheory.BZPhiPG.Cells.ePG_false_val]
  simp
theorem uEl_val (i t : ℕ) (c : Fin (i + 1) → k) (d : Fin (t + 1) → k) :
    ((uEl k i t c d : Mir k _) : GL (Fin ((i + 1) + (t + 1) + 1)) k).val =
      1 + colMat k ((i + 1) + (t + 1)) (Fin.append c d) := rfl
theorem uEl_mem_HPG (i t : ℕ) (c : Fin (i + 1) → k) : uEl k i t c 0 ∈ HPG k (i + 1) (t + 1) := by
  show ((uEl k i t c 0 : Mir k _) : GL (Fin ((i + 1) + (t + 1) + 1)) k) ∈ parab k (ePG (i + 1) (t + 1))
  refine mem_parab_iff.2 ?_
  intro a b x y hab
  cases a <;> cases b <;> first | exact absurd hab (by decide) | skip
  rw [uEl_val, Matrix.add_apply, Matrix.one_apply_ne (fun e => by simpa using ePG_inj.1 e), zero_add, ePG_true_eq]
  by_cases hy : y = Fin.last (i + 1)
  · subst hy
    rw [ePG_false_last]
    simp only [colMat, if_true, Fin.lastCases_castSucc, Fin.append_right, Pi.zero_apply]
  · obtain ⟨y', rfl⟩ := Fin.exists_castSucc_eq.2 hy
    rw [ePG_false_eq]
    simp [colMat, Fin.castSucc_ne_last]
variable {i t : ℕ} (τ : MRep k (i + 1)) (σ : GRep k (t + 1))
def rU : Representation ℂ (Multiplicative (Fin (i + 1) → k)) (τ.V ⊗[ℂ] σ.V) :=
  (extTensor τ.ρ σ.ρ).comp ((GlobalTheory.CompanionTheory.BZPhiPhi.unipM k i).prod 1)
end Grp
section Integral
open MeasureTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl GlobalTheory.CompanionTheory.MirFourier ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
local instance instMSpi (n : ℕ) : MeasurableSpace (Fin n → k) := borel _
local instance instBSpi (n : ℕ) : BorelSpace (Fin n → k) := ⟨rfl⟩
instance muD_haar (n : ℕ) : (muD k n).IsAddHaarMeasure := by
  unfold muD
  infer_instance
def chi (ψ : AddChar k Circle) {t : ℕ} (d : Fin (t + 1) → k) : ℂ := (((Circle.toUnits (ψ (d (Fin.last t))))⁻¹ : ℂˣ) : ℂ)
theorem isLocallyConstant_chi (ψ : AddChar k Circle) (hψ : Continuous ψ) (t : ℕ) :
    IsLocallyConstant (chi ψ : (Fin (t + 1) → k) → ℂ) := by
  have hl : IsLocallyConstant (ψ : k → Circle) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun y => y - x) ⁻¹' {y : k | ψ y = 1},
      (GlobalTheory.CompanionTheory.BZFun.isOpen_addChar_eq_one k ψ hψ).preimage (by fun_prop), by simp, fun y hy => ?_⟩
    have hy' : ψ (y - x) = 1 := hy
    have : ψ y = ψ (y - x) * ψ x := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [this, hy', one_mul]
  exact (hl.comp_continuous (continuous_apply (Fin.last t))).comp
    (fun z : Circle => (((Circle.toUnits z)⁻¹ : ℂˣ) : ℂ))
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
def phi (ψ : AddChar k Circle) (w : XS τ σ) (d : Fin (t + 1) → k) : τ.V ⊗[ℂ] σ.V :=
  chi ψ d • evX w (dEmb k i t d * 1)
theorem phi_lc (ψ : AddChar k Circle) (hψ : Continuous ψ) (w : XS τ σ) : IsLocallyConstant (phi ψ w) := by
  exact (isLocallyConstant_chi ψ hψ t).comp₂
    (GlobalTheory.CompanionTheory.BZPhiPG.Fib.fibre_isLocallyConstant_hasCompactSupport k i t τ σ w 1).1 (fun a b => a • b)
theorem phi_cs (ψ : AddChar k Circle) (w : XS τ σ) : HasCompactSupport (phi ψ w) := by
  refine (GlobalTheory.CompanionTheory.BZPhiPG.Fib.fibre_isLocallyConstant_hasCompactSupport k i t τ σ w 1).2.mono ?_
  intro d hd
  intro h0
  exact hd (by
    simp only [phi]
    rw [show evX w (dEmb k i t d * 1) = 0 from h0, smul_zero])
theorem evX_add (a b : XS τ σ) (x : Mir k ((i + 1) + (t + 1))) : evX (a + b) x = evX a x + evX b x := rfl
theorem evX_smul (c : ℂ) (a : XS τ σ) (x : Mir k ((i + 1) + (t + 1))) : evX (c • a) x = c • evX a x := rfl
theorem phi_add (ψ : AddChar k Circle) (a b : XS τ σ) : phi ψ (a + b) = phi ψ a + phi ψ b := by
  funext d
  simp only [phi, Pi.add_apply]
  rw [evX_add, smul_add]
theorem phi_smul (ψ : AddChar k Circle) (c : ℂ) (a : XS τ σ) :
    phi ψ (c • a) = (c • (LinearMap.id : (τ.V ⊗[ℂ] σ.V) →ₗ[ℂ] (τ.V ⊗[ℂ] σ.V))) ∘ phi ψ a := by
  funext d
  simp only [phi, Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [evX_smul, smul_comm]
def iF (ψ : AddChar k Circle) (w : XS τ σ) : τ.V ⊗[ℂ] σ.V := smInt (muD k (t + 1)) (phi ψ w)
theorem iF_add (ψ : AddChar k Circle) (hψ : Continuous ψ) (a b : XS τ σ) : iF ψ (a + b) = iF ψ a + iF ψ b :=
  (congrArg (smInt (muD k (t + 1))) (phi_add ψ a b)).trans
    (smInt_add _ (phi_lc ψ hψ a) (phi_cs ψ a) (phi_lc ψ hψ b) (phi_cs ψ b))
theorem iF_smul (ψ : AddChar k Circle) (hψ : Continuous ψ) (c : ℂ) (a : XS τ σ) : iF ψ (c • a) = c • iF ψ a :=
  (congrArg (smInt (muD k (t + 1))) (phi_smul ψ c a)).trans
    (smInt_linear _ _ (phi_lc ψ hψ a) (phi_cs ψ a))
def iL (ψ : AddChar k Circle) (hψ : Continuous ψ) : XS τ σ →ₗ[ℂ] τ.V ⊗[ℂ] σ.V where
  toFun w := iF ψ w
  map_add' := iF_add ψ hψ
  map_smul' := iF_smul ψ hψ
end Integral
section Main
open MeasureTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl GlobalTheory.CompanionTheory.MirFourier ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] instMSpi instBSpi
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
variable (k) in

def Lball (i t : ℕ) (s : kˣ) : Subgroup (Mir k ((i + 1) + t + 1)) :=
  (polyBall ((i + 1) + t + 1) s).map (GlobalTheory.CompanionTheory.BZPhiPhi.unipM k ((i + 1) + t))
end Main
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
end


