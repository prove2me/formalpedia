-- Prove2me | solution 1 for GlobalTheory.TorsionAbscissa.multiples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:28:58.682002+00:00
-- url     : https://prove2.me/submissions/903475f8-c2ce-435b-86c0-7ec4e472f66b

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionAbscissa
open IsLocalRing
namespace GlobalTheory.TorsionAbscissa
theorem _root_.solution {K : Type*} [Field K] (O : ValuationSubring K) (W : WeierstrassCurve K)
    (h2 : W.b₂ ∈ O) (h4 : W.b₄ ∈ O) (h6 : W.b₆ ∈ O) (h8 : W.b₈ ∈ O) (X Z : ℕ → K)
    (hne : ∀ k, X k = 0 → Z k ≠ 0) (hZ : Z 0 = 0)
    (hrel : ∀ k, (X (k + 2) * Z k + X k * Z (k + 2)) * prodF W (X (k + 1)) (Z (k + 1)) (X 1) (Z 1) =
      X (k + 2) * X k * sumF W (X (k + 1)) (Z (k + 1)) (X 1) (Z 1))
    (s : O) (hs : Z 1 = s * X 1) (hs0 : residue O s = 0) (k : ℕ) :
    (∃ a : O, residue O a = (k : ResidueField O) ^ 2 ∧ Z k = a * s * X k) ∧
    (∃ a : O, residue O a = ((k + 1 : ℕ) : ResidueField O) ^ 2 ∧ Z (k + 1) = a * s * X (k + 1)) := by
  induction k with
  | zero => exact ⟨⟨0, by simp, by simp [hZ]⟩, ⟨1, by simp, by simp [hs]⟩⟩
  | succ k ih =>
    obtain ⟨⟨b, hb, rb⟩, ⟨a, ha, ra⟩⟩ := ih
    refine ⟨⟨a, ha, ra⟩, ?_⟩
    have x0 : X k ≠ 0 := fun h => hne _ h (by rw [rb, h, mul_zero])
    have x1 : X (k + 1) ≠ 0 := fun h => hne _ h (by rw [ra, h, mul_zero])
    have x2 : X 1 ≠ 0 := fun h => hne _ h (by rw [hs, h, mul_zero])
    let b2 : O := ⟨_, h2⟩
    let b4 : O := ⟨_, h4⟩
    let b6 : O := ⟨_, h6⟩
    let b8 : O := ⟨_, h8⟩
    let D : O := 1 - b4 * a * s ^ 2 - b6 * (1 + a) * a * s ^ 3 - b8 * a ^ 2 * s ^ 4
    let N : O := 2 * (1 + a) + b2 * a * s + b4 * (1 + a) * a * s ^ 2 + b6 * a ^ 2 * s ^ 3
    have hD1 : residue O D = 1 := by simp [D, hs0]
    have hN1 : residue O N = 2 * (1 + residue O a) := by simp [N, hs0, map_ofNat]
    have hDu : IsUnit D := (residue_ne_zero_iff_isUnit D).1 (by rw [hD1]; exact one_ne_zero)
    obtain ⟨d, hd⟩ := hDu.exists_right_inv
    have hd1 : residue O d = 1 := by
      have := congrArg (residue O) hd
      rwa [map_mul, hD1, one_mul, map_one] at this
    have hdC : (D : K) * d = 1 := by exact_mod_cast congrArg (fun x : O => (x : K)) hd
    have c2 : ((2 : O) : K) = 2 := rfl
    have eD : prodF W (X (k + 1)) (Z (k + 1)) (X 1) (Z 1) = X (k + 1) ^ 2 * X 1 ^ 2 * (D : K) := by
      rw [ra, hs]; simp [D, prodF, b4, b6, b8]; ring
    have eN : sumF W (X (k + 1)) (Z (k + 1)) (X 1) (Z 1) = X (k + 1) ^ 2 * X 1 ^ 2 * ((N : K) * s) := by
      rw [ra, hs]; simp [N, sumF, b2, b4, b6, c2]; ring
    have key := hrel k
    rw [eD, eN, rb] at key
    refine ⟨N * d - b, ?_, ?_⟩
    · rw [map_sub, map_mul, hN1, hd1, ha, hb]; push_cast; ring
    · apply mul_left_cancel₀ (mul_ne_zero x0 (mul_ne_zero (pow_ne_zero 2 x1) (pow_ne_zero 2 x2)))
      push_cast
      linear_combination (d : K) * key - (X (k + 2) * (b * s * X k) + X k * Z (k + 2)) *
        X (k + 1) ^ 2 * X 1 ^ 2 * hdC
end GlobalTheory.TorsionAbscissa
