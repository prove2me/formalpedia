-- Prove2me | Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T16:18:29.116742+00:00
-- url     : https://prove2.me/theorems/239f05be-c4c5-503e-9e60-bcb1029ceb99
-- title:
--   NZLev J
-- statement:
--   Definitions and structural lemmas for NZLev J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean

import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bc.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__NZ_det_lowT_0653c8ed1aac
import Theorems.hex_67.hex_1c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gPos_diag_4032a2ff6310
import Theorems.hex_77.hex_fb.Thm_P2M_Formalism_BasicNotions_Examples__NZ_hermite_032dc7ca396f
import Theorems.hex_f9.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_natAct_inv_lowT_108c9e2ede16
import Theorems.hex_42.hex_97.Thm_P2M_Formalism_MainNotions_G_Inhab_map_colSpan__20236f61806d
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MvPolynomial
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
theorem exists_trans (L : P.Tup) (hL : P.IsLatTup L) : ∃ γ : ↥(Γsub P hp), (levB P hp).smul γ (standardTuple P) = L := by
  classical
  have key : ∀ v, ∃ A : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v), ∃ n : Fin (P.m + 1) → ℤ,
      LowT A ∧ (∀ a, A a a = (p : P.Qq v) ^ (n a)) ∧ L v = colSpan (P.W v) A := by
    intro v
    haveI := (P.setting v).frac_alt
    obtain ⟨A, n, h1, h2, h3⟩ := hermite (Q := P.Qq v) (p : P.W v) (P.setting v).p_unif (L v) (hL v)
    exact ⟨A, n, h1, fun a => by rw [h2 a, map_natCast], h3⟩
  choose A n hlow hdiag hLA using key
  have hp0 : ∀ v, (p : P.Qq v) ≠ 0 := fun v => by
    haveI := (P.setting v).frac_alt
    rw [← map_natCast (algebraMap (P.W v) (P.Qq v))]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (P.setting v).p_unif.ne_zero
  have hdet : ∀ v, (A v).det ≠ 0 := by
    intro v; rw [det_lowT _ (hlow v)]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by rw [hdiag]; exact zpow_ne_zero _ (hp0 v)
  let Ag : ∀ v, GL (Fin (P.m + 1)) (P.Qq v) := fun v => Matrix.GeneralLinearGroup.mkOfDetNeZero (A v) (hdet v)
  obtain ⟨c, ⟨z, rfl⟩, hc⟩ := natAct_inv_lowT P (p : Kf) hp Ag hlow (fun v s a => ⟨n v a, by
    rw [gPos_diag]
    show P.ι v ((P.σ v ^ s.val) (A v a a)) = _
    rw [hdiag, map_zpow₀, map_zpow₀, map_natCast, map_natCast]⟩)
  have hmem : (Ag⁻¹, (1 : Oˣ)) ∈ Γsub P hp := ⟨z, by rw [hc]; simp⟩
  have hmem' : (Ag, (1 : Oˣ)) ∈ Γsub P hp := by
    have := (Γsub P hp).inv_mem hmem
    simpa using this
  refine ⟨⟨(Ag, 1), hmem'⟩, ?_⟩
  funext v
  show (L0 P v).map ((Matrix.mulVecLin (A v)).restrictScalars (P.W v)) = L v
  rw [hLA v]
  unfold L0
  rw [Formalism.MainNotions.G.Inhab.map_colSpan', Matrix.mul_one]
def gOf (L : P.Tup) (hL : P.IsLatTup L) : (levB P hp).Γ := (exists_trans P hp L hL).choose
variable (v0 : Fin P.nV)
open Classical in

def valE (L : P.Tup) : P.Xsp :=
  if hL : P.IsLatTup L then ((levB P hp).χ (gOf P hp L hL) : O) • (levB P hp).actX (gOf P hp L hL) (EV P) else 0
end Formalism.BasicNotions.Examples₂.NZ


