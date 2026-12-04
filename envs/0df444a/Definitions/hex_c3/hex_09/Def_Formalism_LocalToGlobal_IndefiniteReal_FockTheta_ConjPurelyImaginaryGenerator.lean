-- Prove2me | Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:08.974794+00:00
-- url     : https://prove2.me/theorems/c30990f5-2d19-5c5a-b1ab-70ecdb6809af
-- title:
--   Conj Purely Imaginary Generator
-- statement:
--   Definitions and structural lemmas for Conj Purely Imaginary Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_72.hex_a4.Thm_Formalism_FrobeniusOrbits_Cond_emb_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_39.hex_7e.Thm_Formalism_IndefR_Eqv_continuous_gW
import Theorems.hex_4b.hex_07.Thm_Formalism_IndefR_Eqv_continuous_preA
import Theorems.hex_50.hex_13.Thm_Formalism_IndefR_Eqv_splitEquiv_symm
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
namespace Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Alg
variable (D)
theorem infPart_tmul (a : AF D.host.F) (e : D.host.E) :
    infPart D (a ⊗ₜ[D.host.F] e) = fstA D.host.F a ⊗ₜ[D.host.F] e := rfl
theorem finPart_tmul (a : AF D.host.F) (e : D.host.E) :
    finPart D (a ⊗ₜ[D.host.F] e) = sndA D.host.F a ⊗ₜ[D.host.F] e := rfl
theorem AF_ext {p q : AF D.host.F} (h1 : fstA D.host.F p = fstA D.host.F q) (h2 : sndA D.host.F p = sndA D.host.F q) :
    p = q := Prod.ext h1 h2
def basR (R : Type) [CommRing R] [Algebra D.host.F R] : Module.Basis (Fin 2) R (R ⊗[D.host.F] D.host.E) :=
  Algebra.TensorProduct.basis R (Eqv.basE D)
theorem decR {R : Type} [CommRing R] [Algebra D.host.F R] (x : R ⊗[D.host.F] D.host.E) :
    x = (basR D R).repr x 0 ⊗ₜ[D.host.F] (1 : D.host.E) + (basR D R).repr x 1 ⊗ₜ[D.host.F] Eqv.alphaE D := by
  have h0 : Eqv.basE D 0 = 1 := by
    first
    | exact Eqv.basE_zero D
    | exact Eqv.basE_zero
    | simp [Eqv.basE]
  conv_lhs => rw [← (basR D R).sum_repr x]
  simp [Fin.sum_univ_two, basR, Algebra.TensorProduct.basis_apply, h0, Eqv.basE_one, TensorProduct.smul_tmul']
theorem pair_eq_zero (R : Type) [CommRing R] [Algebra D.host.F R] (x y : R)
    (h : x ⊗ₜ[D.host.F] (1 : D.host.E) + y ⊗ₜ[D.host.F] Eqv.alphaE D = 0) : x = 0 ∧ y = 0 := by
  have h0 : Eqv.basE D 0 = 1 := by
    first
    | exact Eqv.basE_zero D
    | exact Eqv.basE_zero
    | simp [Eqv.basE]
  have e0 : x ⊗ₜ[D.host.F] (1 : D.host.E) = x • basR D R 0 := by
    simp [basR, Algebra.TensorProduct.basis_apply, h0, TensorProduct.smul_tmul']
  have e1 : y ⊗ₜ[D.host.F] Eqv.alphaE D = y • basR D R 1 := by
    simp [basR, Algebra.TensorProduct.basis_apply, Eqv.basE_one, TensorProduct.smul_tmul']
  rw [e0, e1] at h
  have h' := congrArg (basR D R).repr h
  simp only [map_add, map_smul, Module.Basis.repr_self, map_zero] at h'
  constructor
  · simpa using congrArg (fun f => f 0) h'
  · simpa using congrArg (fun f => f 1) h'
theorem infPart_dec (c : AE D) :
    infPart D c = fstA D.host.F ((basR D (AF D.host.F)).repr c 0) ⊗ₜ[D.host.F] (1 : D.host.E) +
      fstA D.host.F ((basR D (AF D.host.F)).repr c 1) ⊗ₜ[D.host.F] Eqv.alphaE D := by
  conv_lhs => rw [decR D c]
  rw [map_add, infPart_tmul, infPart_tmul]
theorem finPart_dec (c : AE D) :
    finPart D c = sndA D.host.F ((basR D (AF D.host.F)).repr c 0) ⊗ₜ[D.host.F] (1 : D.host.E) +
      sndA D.host.F ((basR D (AF D.host.F)).repr c 1) ⊗ₜ[D.host.F] Eqv.alphaE D := by
  conv_lhs => rw [decR D c]
  rw [map_add, finPart_tmul, finPart_tmul]
theorem fin_coord_zero (c : AE D) (h : finPart D c = 0) :
    sndA D.host.F ((basR D (AF D.host.F)).repr c 0) = 0 ∧ sndA D.host.F ((basR D (AF D.host.F)).repr c 1) = 0 := by
  rw [finPart_dec] at h
  exact pair_eq_zero D (Af D.host.F) _ _ h
theorem eq_zero_of_parts (c : AE D) (h1 : infPart D c = 0) (h2 : finPart D c = 0) : c = 0 := by
  have h1' := h1
  rw [infPart_dec] at h1'
  have hi := pair_eq_zero D (Ainf D.host.F) _ _ h1'
  have hf := fin_coord_zero D c h2
  have e0 : (basR D (AF D.host.F)).repr c 0 = 0 :=
    AF_ext D (by rw [hi.1, map_zero]) (by rw [hf.1, map_zero])
  have e1 : (basR D (AF D.host.F)).repr c 1 = 0 :=
    AF_ext D (by rw [hi.2, map_zero]) (by rw [hf.2, map_zero])
  rw [decR D c, e0, e1, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
theorem thC_dec (ρ : D.what₂.Tau) (c : AE D) :
    Eqv.thetaC D ρ (infPart D c) = Eqv.gW D (Eqv.plW D ρ) (fstA D.host.F ((basR D (AF D.host.F)).repr c 0)) +
      Eqv.gW D (Eqv.plW D ρ) (fstA D.host.F ((basR D (AF D.host.F)).repr c 1)) * Eqv.betaT D ρ := by
  rw [infPart_dec, map_add, Eqv.thetaC_tmul, Eqv.thetaC_tmul, map_one, mul_one]
  try rfl
theorem continuous_coord (k : Fin 2) : Continuous fun c : AE D => (basR D (AF D.host.F)).repr c k :=
  IsModuleTopology.continuous_of_linearMap ((basR D (AF D.host.F)).coord k)
theorem continuous_thC (ρ : D.what₂.Tau) : Continuous fun c : AE D => Eqv.thetaC D ρ (infPart D c) := by
  have hf : Continuous (fstA D.host.F) := continuous_fst
  have e : (fun c : AE D => Eqv.thetaC D ρ (infPart D c)) = fun c =>
      Eqv.gW D (Eqv.plW D ρ) (fstA D.host.F ((basR D (AF D.host.F)).repr c 0)) +
        Eqv.gW D (Eqv.plW D ρ) (fstA D.host.F ((basR D (AF D.host.F)).repr c 1)) * Eqv.betaT D ρ := by
    funext c; exact thC_dec D ρ c
  rw [e]
  exact ((Eqv.continuous_gW D _).comp (hf.comp (continuous_coord D 0))).add
    (((Eqv.continuous_gW D _).comp (hf.comp (continuous_coord D 1))).mul continuous_const)
end Alg
section Chart
variable {m n : ℕ}
abbrev V (D : D7) (m n : ℕ) : Type := D.what₂.Tau → Fin m → Fin n → ℂ
def emb (y : D.what₂.Tau → ℂ) : AE D :=
  pairA D.host.F (Eqv.preA D y 0) 0 ⊗ₜ[D.host.F] (1 : D.host.E) +
    pairA D.host.F (Eqv.preA D y 1) 0 ⊗ₜ[D.host.F] Eqv.alphaE D
theorem infPart_emb (y : D.what₂.Tau → ℂ) : infPart D (emb y) = Eqv.splitInv D y := by
  simp only [emb, map_add, infPart_tmul]
  rfl
theorem finPart_emb (y : D.what₂.Tau → ℂ) : finPart D (emb y) = 0 := by
  rw [emb, map_add, finPart_tmul, finPart_tmul]
  show (0 : Af D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E) + (0 : Af D.host.F) ⊗ₜ[D.host.F] Eqv.alphaE D = 0
  rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
theorem emb_add (y y' : D.what₂.Tau → ℂ) : emb (y + y') = emb y + emb y' := by
  rw [← sub_eq_zero]
  apply eq_zero_of_parts D
  · rw [map_sub, map_add, infPart_emb, infPart_emb, infPart_emb, ← Eqv.splitEquiv_symm, map_add, sub_self]
  · rw [map_sub, map_add, finPart_emb, finPart_emb, finPart_emb, add_zero, sub_self]
theorem emb_zero : emb (0 : D.what₂.Tau → ℂ) = 0 := by
  simpa using emb_add (D := D) 0 0
theorem continuous_emb : Continuous (emb (D := D)) := by
  have e : (emb (D := D)) = fun y => pairA D.host.F (Eqv.preA D y 0) 0 • ((1 : AF D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) +
      pairA D.host.F (Eqv.preA D y 1) 0 • ((1 : AF D.host.F) ⊗ₜ[D.host.F] Eqv.alphaE D) := by
    funext y; simp only [emb, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e]
  have hp : ∀ k, Continuous fun y : D.what₂.Tau → ℂ => pairA D.host.F (Eqv.preA D y k) 0 := by
    intro k
    unfold pairA
    exact (Eqv.continuous_preA D k).prodMk continuous_const
  have : ContinuousAdd (AE D) := IsModuleTopology.toContinuousAdd (AF D.host.F) _
  have : ContinuousSMul (AF D.host.F) (AE D) := IsModuleTopology.toContinuousSMul (AF D.host.F) _
  have c1 : Continuous fun _ : D.what₂.Tau → ℂ => ((1 : AF D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E) : AE D) := continuous_const
  have c2 : Continuous fun _ : D.what₂.Tau → ℂ => ((1 : AF D.host.F) ⊗ₜ[D.host.F] Eqv.alphaE D : AE D) := continuous_const
  exact ((hp 0).smul c1).add ((hp 1).smul c2)
def Lb (D : D7) (m n : ℕ) : V D m n →+ Mx D m n where
  toFun u := Matrix.of fun i j => emb fun ρ => u ρ i j
  map_zero' := by
    ext i j
    exact emb_zero
  map_add' u u' := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    rw [← emb_add]
    rfl
theorem continuous_Lb : Continuous (Lb D m n) := by
  refine continuous_matrix fun i j => ?_
  show Continuous fun u : V D m n => emb (D := D) fun ρ => u ρ i j
  exact continuous_emb.comp (by fun_prop)
def sigH (D : D7) (m n : ℕ) : Mx D m n →+ V D m n where
  toFun c ρ i j := Eqv.thetaC D ρ (infPart D (c i j))
  map_zero' := by
    funext ρ i j
    show Eqv.thetaC D ρ (infPart D 0) = 0
    rw [(infPart D).map_zero, (Eqv.thetaC D ρ).map_zero]
  map_add' c c' := by
    funext ρ i j
    show Eqv.thetaC D ρ (infPart D (c i j + c' i j)) = _
    rw [(infPart D).map_add, (Eqv.thetaC D ρ).map_add]
    rfl
open Classical in

def sg (τ : D.what₂.Tau) (z : Matrix (Fin m) (Fin n) ℂ) : V D m n := fun ρ i j => if ρ = τ then z i j else 0
end Chart
section EM
variable {m n : ℕ} (GS : Matrix (Fin n) (Fin n) ℂ) (GT : Matrix (Fin m) (Fin m) ℂ) (ξ : ℂ)
theorem eM_add_left (x x' w : Matrix (Fin m) (Fin n) ℂ) : eM GS GT ξ (x + x') w = eM GS GT ξ x w + eM GS GT ξ x' w := by
  simp only [eM, Matrix.mul_add, Matrix.trace_add, mul_add, Complex.add_re]
theorem continuous_eM_left (w : Matrix (Fin m) (Fin n) ℂ) : Continuous fun z : Matrix (Fin m) (Fin n) ℂ => eM GS GT ξ z w := by
  unfold eM
  exact continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
    (Continuous.matrix_trace (continuous_const.matrix_mul continuous_id))))
end EM
section Phase
variable (S T : HSp D)
def eR (ρ : D.what₂.Tau) (x y : Matrix (Fin T.rank) (Fin S.rank) ℂ) : ℝ :=
  eM (gramAt D S ρ) (gramAt D T ρ) (tauE D ρ D.host.xi0) x y
def phR (a : WO S T) (u : V D T.rank S.rank) : ℝ :=
  ∑ ρ, eR S T ρ (compAt (Eqv.thetaC D) ρ a) (Matrix.of (u ρ))
theorem compAt_add {m n : ℕ} (ρ : D.what₂.Tau) (a a' : Mx D m n) :
    compAt (Eqv.thetaC D) ρ (a + a') = compAt (Eqv.thetaC D) ρ a + compAt (Eqv.thetaC D) ρ a' := by
  ext i j
  simp [compAt, map_add]
theorem phR_add_left (a a' : WO S T) (u : V D T.rank S.rank) : phR S T (a + a') u = phR S T a u + phR S T a' u := by
  unfold phR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [compAt_add]
  exact eM_add_left _ _ _ _ _ _
end Phase
section Calc
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
def G (f : WO S T → ℂ) (x : WO S T) : V D T.rank S.rank → ℂ := fun u => f (x + Lb D _ _ u)
theorem continuous_compAt {m n : ℕ} (ρ : D.what₂.Tau) : Continuous fun x : Mx D m n => compAt (Eqv.thetaC D) ρ x := by
  refine continuous_matrix fun i j => ?_
  simp only [compAt, Matrix.of_apply, Matrix.map_apply]
  exact (continuous_thC D ρ).comp (continuous_id.matrix_elem i j)
theorem continuous_phR (v : V D T.rank S.rank) : Continuous fun x : WO S T => phR S T x v := by
  unfold phR
  exact continuous_finset_sum _ fun ρ _ => (continuous_eM_left _ _ _ _).comp (continuous_compAt ρ)
variable (S T) in

def lH (v : V D T.rank S.rank) : V D T.rank S.rank →+ ℝ where
  toFun u := phR S T (Lb D _ _ u) v
  map_zero' := by
    rw [map_zero]
    have h := phR_add_left S T 0 0 v
    rw [add_zero] at h
    linarith
  map_add' u u' := by
    rw [map_add, phR_add_left]
variable (S T) in

def lCL (v : V D T.rank S.rank) : V D T.rank S.rank →L[ℝ] ℝ :=
  (lH S T v).toRealLinearMap ((continuous_phR v).comp continuous_Lb)
end Calc
end Formalism.IndefR.Fock.DRho
end


