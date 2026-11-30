-- Prove2me | Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:45:04.89653+00:00
-- url     : https://prove2.me/theorems/df23f220-7bc1-5a46-b006-2691d40c5136
-- title:
--   Plane Approx Of Quaternion Approx
-- statement:
--   Definitions and structural lemmas for Plane Approx Of Quaternion Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d7.hex_0d.Thm_GlobalTheory_CompanionTheory_PlaneSA_mul_star_eq
import Theorems.hex_a2.hex_8a.Thm_GlobalTheory_CompanionTheory_PlaneSA_star_mul_eq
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
namespace GlobalTheory.CompanionTheory.PlaneSA.TwoQ
section Gen
variable {F : Type} [Field F] {d β : F} {R T : Type} [CommRing R] [Algebra F R] [CommRing T]
  (ι : R →+* T) (h : T)
def th (x : Q d β R) : Matrix (Fin 2) (Fin 2) T :=
  !![ι x.re + ι x.imI * h, ι (algebraMap F R β) * (ι x.imJ + ι x.imK * h);
     ι x.imJ - ι x.imK * h, ι x.re - ι x.imI * h]
variable {ι h}
theorem th_mul (hh : h * h = ι (algebraMap F R d)) (x y : Q d β R) :
    th ι h (x * y) = th ι h x * th ι h y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [th, Matrix.mul_apply, Fin.sum_univ_two, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  · linear_combination (-(ι x.imI * ι y.imI) + ι (algebraMap F R β) * ι x.imK * ι y.imK) * hh
  · linear_combination (-ι (algebraMap F R β)) * (ι x.imI * ι y.imK - ι x.imK * ι y.imI) * hh
  · linear_combination (-(ι x.imI * ι y.imK - ι x.imK * ι y.imI)) * hh
  · linear_combination (-(ι x.imI * ι y.imI) + ι (algebraMap F R β) * ι x.imK * ι y.imK) * hh
theorem th_one : th ι h (1 : Q d β R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [th]
theorem th_mul_star (hh : h * h = ι (algebraMap F R d)) {x : Q d β R} (hx : qn x = 1) :
    th ι h x * th ι h (star x) = 1 := by
  rw [← th_mul hh, mul_star_eq, hx, map_one, th_one]
theorem th_star_mul (hh : h * h = ι (algebraMap F R d)) {x : Q d β R} (hx : qn x = 1) :
    th ι h (star x) * th ι h x = 1 := by
  rw [← th_mul hh, star_mul_eq, hx, map_one, th_one]
theorem th_unitary (hh : h * h = ι (algebraMap F R d)) (c : T →+* T) (hc : ∀ a, c (ι a) = ι a) (hch : c h = -h)
    {x : Q d β R} (hx : qn x = 1) :
    Formalism.UG.cT c (th ι h x) * !![1, 0; 0, -ι (algebraMap F R β)] * th ι h x =
      !![1, 0; 0, -ι (algebraMap F R β)] := by
  have hq : ι x.re ^ 2 - ι (algebraMap F R d) * ι x.imI ^ 2 - ι (algebraMap F R β) * ι x.imJ ^ 2 +
      ι (algebraMap F R d) * ι (algebraMap F R β) * ι x.imK ^ 2 = 1 := by
    have := congrArg ι hx
    simpa [qn] using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [th, Formalism.UG.cT, Matrix.mul_apply, Fin.sum_univ_two, hc, hch]
  · linear_combination hq + (-(ι x.imI) ^ 2 + ι (algebraMap F R β) * ι x.imK ^ 2) * hh
  · ring
  · ring
  · linear_combination (-ι (algebraMap F R β)) * hq +
      (-ι (algebraMap F R β)) * (-(ι x.imI) ^ 2 + ι (algebraMap F R β) * ι x.imK ^ 2) * hh
end Gen
section Coef
variable {T : Type} [CommRing T]
end Coef
section Tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d β : F} {R : Type} [CommRing R] [Algebra F R]
theorem incl_alg (t : F) :
    inclR R (algebraMap F E t) = algebraMap R (R ⊗[F] E) (algebraMap F R t) := by
  simp only [inclR]
  rw [← IsScalarTower.algebraMap_apply F R (R ⊗[F] E) t]
  exact Algebra.TensorProduct.includeRight.commutes t
theorem xh_sq {ξ : E} (hξ : ξ ^ 2 = algebraMap F E d) :
    inclR (F := F) R ξ * inclR (F := F) R ξ = algebraMap R (R ⊗[F] E) (algebraMap F R d) := by
  rw [← map_mul, ← pow_two, hξ, incl_alg]
theorem sig_alg (σ : E →ₐ[F] E) (a : R) :
    sigR R σ (algebraMap R (R ⊗[F] E) a) = algebraMap R (R ⊗[F] E) a := by
  simp [sigR, Algebra.TensorProduct.algebraMap_apply]
theorem sig_xh {σ : E →ₐ[F] E} {ξ : E} (hσ : σ ξ = -ξ) :
    sigR R σ (inclR (F := F) R ξ) = -inclR (F := F) R ξ := by
  simp [sigR, inclR, hσ, TensorProduct.tmul_neg]
theorem hermitian_plane_matrix :
    JR R (J2 E β) = !![1, 0; 0, -algebraMap R (R ⊗[F] E) (algebraMap F R β)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JR, J2, incl_alg]
abbrev thR (R : Type) [CommRing R] [Algebra F R] (E : Type) [Field E] [Algebra F E] (ξ : E) (x : Q d β R) :
    Matrix (Fin 2) (Fin 2) (R ⊗[F] E) :=
  th (algebraMap R (R ⊗[F] E)) (inclR (F := F) R ξ) x
def toHA (σ : E →ₐ[F] E) {ξ : E} (hξ : ξ ^ 2 = algebraMap F E d) (hσ : σ ξ = -ξ) (x : Q d β R) (hx : qn x = 1) :
    HA R σ (J2 E β) :=
  (⟨⟨thR R E ξ x, thR R E ξ (star x), th_mul_star (xh_sq hξ) hx, th_star_mul (xh_sq hξ) hx⟩, by
    change Formalism.UG.cT (sigR R σ) (thR R E ξ x) * JR R (J2 E β) * thR R E ξ x = JR R (J2 E β)
    rw [hermitian_plane_matrix]
    exact th_unitary (xh_sq hξ) _ (sig_alg σ) (sig_xh hσ) hx⟩ : HR R σ (J2 E β))
section Basis
variable (b : Module.Basis (Fin 2) F E) {ξ : E}
def co (R : Type) [CommRing R] [Algebra F R] (i : Fin 2) (t : R ⊗[F] E) : R :=
  (Algebra.TensorProduct.basis R b).repr t i
variable {b}
end Basis
end Tens
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d β : F}
end Adelic
end GlobalTheory.CompanionTheory.PlaneSA.TwoQ


