-- Prove2me | Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:57:50.369337+00:00
-- url     : https://prove2.me/theorems/056558d9-fa72-5741-8e08-ee3a527a4c69
-- title:
--   Unip Basis
-- statement:
--   Definitions and structural lemmas for Unip Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical
namespace Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D)
abbrev hE (x y : Fin X.B.I.n → X.B.I.E) : X.B.I.E := Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J x y
theorem hE_add_right (x y z : Fin X.B.I.n → X.B.I.E) : hE X x (y + z) = hE X x y + hE X x z := by
  simp only [hE, Formalism.UG.hform, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem hE_smul_right (x y : Fin X.B.I.n → X.B.I.E) (c : X.B.I.E) : hE X x (c • y) = c * hE X x y := by
  simp only [hE, Formalism.UG.hform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem hE_sub_right (x y z : Fin X.B.I.n → X.B.I.E) : hE X x (y - z) = hE X x y - hE X x z := by
  simp only [hE, Formalism.UG.hform, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem hE_zero_right (x : Fin X.B.I.n → X.B.I.E) : hE X x 0 = 0 := by
  simp only [hE, Formalism.UG.hform, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
theorem hE_sum_right {α : Type*} (s : Finset α) (x : Fin X.B.I.n → X.B.I.E) (y : α → Fin X.B.I.n → X.B.I.E) :
    hE X x (∑ a ∈ s, y a) = ∑ a ∈ s, hE X x (y a) := by
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, hE_zero_right]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hE_add_right, ih]
theorem J_star (i j : Fin X.B.I.n) : star (X.B.I.J i j) = X.B.I.J j i := by
  have h := congrFun (congrFun X.B.I.J_herm j) i
  simpa [Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply, starRingEnd_apply] using h
theorem hE_symm (x y : Fin X.B.I.n → X.B.I.E) : hE X x y = star (hE X y x) := by
  simp only [hE, Formalism.UG.hform, star_sum, star_mul', starRingEnd_apply, star_star, J_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem star_host_apply {D : D7} (x : D.host.E) :
    (letI := D.host.cmStar; star x) = D.host.conj x := by
  let _ := D.host.cmStar
  have := D.host.isCMField_hostE
  apply D.host.φ₀.injective
  rw [D.host.conjE_apply]
  exact NumberField.IsCMField.complexEmbedding_complexConj D.host.E D.host.φ₀ x
theorem hE_crd (v w : (VS D).V) : hE X (X.crd v) (X.crd w) = X.ιE.symm ((VS D).hT v w) := by
  apply X.ιE.injective
  rw [RingEquiv.apply_symm_apply]
  conv_rhs => rw [← X.bas.sum_repr v, ← X.bas.sum_repr w]
  simp only [hE, Formalism.UG.P.hform_eq_dot, dotProduct, mulVec, Function.comp_apply, map_sum, map_mul,
    LinearMap.sum_apply, LinearMap.map_smulₛₗ₂, LinearMap.map_smul, smul_eq_mul,
    starRingEnd_apply, X.ιE_conj, X.J_eq, HidaSetting.crd, crdOf, RingEquiv.apply_symm_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_host_apply]
  ring
variable (u : D.what₂.Word)
theorem hE_ee (a b : Fin D.R.rS) : hE X (X.eR a) (X.eR b) = 0 := by
  simp only [HidaSetting.eR]
  rw [hE_crd, X.ee, map_zero]
theorem hE_ff (a b : Fin D.R.rS) : hE X (X.fR a) (X.fR b) = 0 := by
  simp only [HidaSetting.fR]
  rw [hE_crd, X.ff, map_zero]
theorem hE_ef (a b : Fin D.R.rS) : hE X (X.eR a) (X.fR b) = if a = b then 1 else 0 := by
  simp only [HidaSetting.eR, HidaSetting.fR]
  rw [hE_crd, X.ef]
  split_ifs <;> simp
theorem hE_fe (a b : Fin D.R.rS) : hE X (X.fR a) (X.eR b) = if a = b then 1 else 0 := by
  rw [hE_symm, hE_ef]
  by_cases h : a = b
  · subst h
    simp
  · simp [h, Ne.symm h]
def Wsub : Submodule X.B.I.E (Fin X.B.I.n → X.B.I.E) where
  carrier := {x | ∀ a, hE X (X.eR a) x = 0 ∧ hE X (X.fR a) x = 0}
  add_mem' := by
    intro x y hx hy a
    rw [hE_add_right, hE_add_right, (hx a).1, (hx a).2, (hy a).1, (hy a).2]
    simp
  zero_mem' := by
    intro a
    simp [hE_zero_right]
  smul_mem' := by
    intro c x hx a
    rw [hE_smul_right, hE_smul_right, (hx a).1, (hx a).2]
    simp
abbrev mW : ℕ := Module.finrank X.B.I.E (Wsub X)
def wb : Module.Basis (Fin (mW X)) X.B.I.E (Wsub X) := Module.finBasis X.B.I.E (Wsub X)
abbrev Kap : Type := Fin D.R.rS ⊕ Fin (mW X) ⊕ Fin D.R.rS
def bv : Kap X → Fin X.B.I.n → X.B.I.E :=
  Sum.elim X.eR (Sum.elim (fun i => ((wb X i : Wsub X) : Fin X.B.I.n → X.B.I.E)) X.fR)
def lvk : Kap X → ℕ :=
  Sum.elim (fun a => a.1 + 1) (Sum.elim (fun _ => D.R.rS + 1) (fun a => 2 * D.R.rS + 1 - a.1))
def pW (x : Fin X.B.I.n → X.B.I.E) : Fin X.B.I.n → X.B.I.E :=
  x - ∑ a, hE X (X.fR a) x • X.eR a - ∑ a, hE X (X.eR a) x • X.fR a
theorem pW_mem (x : Fin X.B.I.n → X.B.I.E) : pW X x ∈ Wsub X := by
  show ∀ a, hE X (X.eR a) (pW X x) = 0 ∧ hE X (X.fR a) (pW X x) = 0
  intro a
  constructor
  · simp [pW, hE_sub_right, hE_sum_right, hE_smul_right, hE_ee, hE_ef, mul_boole, Finset.sum_ite_eq]
  · simp [pW, hE_sub_right, hE_sum_right, hE_smul_right, hE_ff, hE_fe, mul_boole, Finset.sum_ite_eq]
theorem pW_add (x y : Fin X.B.I.n → X.B.I.E) : pW X (x + y) = pW X x + pW X y := by
  simp only [pW, hE_add_right, add_smul, Finset.sum_add_distrib]
  abel
theorem pW_smul (c : X.B.I.E) (x : Fin X.B.I.n → X.B.I.E) : pW X (c • x) = c • pW X x := by
  simp only [pW, hE_smul_right, smul_sub, Finset.smul_sum, mul_smul]
def cE : (Fin X.B.I.n → X.B.I.E) →ₗ[X.B.I.E] (Kap X → X.B.I.E) where
  toFun x := Sum.elim (fun a => hE X (X.fR a) x)
    (Sum.elim (fun i => (wb X).repr ⟨pW X x, pW_mem X x⟩ i) (fun a => hE X (X.eR a) x))
  map_add' x y := by
    funext k
    rcases k with a | i | a
    · simp [hE_add_right]
    · have : (⟨pW X (x + y), pW_mem X (x + y)⟩ : Wsub X) = ⟨pW X x, pW_mem X x⟩ + ⟨pW X y, pW_mem X y⟩ :=
        Subtype.ext (pW_add X x y)
      show (wb X).repr ⟨pW X (x + y), pW_mem X (x + y)⟩ i =
        (wb X).repr ⟨pW X x, pW_mem X x⟩ i + (wb X).repr ⟨pW X y, pW_mem X y⟩ i
      rw [this, map_add]
      rfl
    · simp [hE_add_right]
  map_smul' c x := by
    funext k
    rcases k with a | i | a
    · simp [hE_smul_right]
    · have : (⟨pW X (c • x), pW_mem X (c • x)⟩ : Wsub X) = c • ⟨pW X x, pW_mem X x⟩ :=
        Subtype.ext (pW_smul X c x)
      show (wb X).repr ⟨pW X (c • x), pW_mem X (c • x)⟩ i = c * (wb X).repr ⟨pW X x, pW_mem X x⟩ i
      rw [this, map_smul]
      rfl
    · simp [hE_smul_right]
def Bm : Matrix (Fin X.B.I.n) (Kap X) X.B.I.E := Matrix.of fun i k => bv X k i
def Bm' : Matrix (Kap X) (Fin X.B.I.n) X.B.I.E := Matrix.of fun k i => cE X (Pi.single i 1) k
def JB : Matrix (Kap X) (Kap X) X.B.I.E := Matrix.of fun k k' => hE X (bv X k) (bv X k')
def JB' : Matrix (Kap X) (Kap X) X.B.I.E := Bm' X * (X.B.I.J)⁻¹ * (Bm' X)ᴴ
section Half
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K] [StarRing K]
end Half
section Real
variable (v : InfinitePlace X.B.I.F)
def Bv : Matrix (Fin X.B.I.n) (Kap X) ℂ := (X.B.I.P v)⁻¹ * (Bm X).map (X.B.I.φ v)
def Bv' : Matrix (Kap X) (Fin X.B.I.n) ℂ := (Bm' X).map (X.B.I.φ v) * X.B.I.P v
def JBv : Matrix (Kap X) (Kap X) ℂ := (JB X).map (X.B.I.φ v)
def JBv' : Matrix (Kap X) (Kap X) ℂ := (JB' X).map (X.B.I.φ v)
def Mv (s : X.B.I.Ginf) : Matrix (Kap X) (Kap X) ℂ := Bv' X v * uMat (s v) * Bv X v
end Real
end Formalism.L2.SG.Pf.UnipB


