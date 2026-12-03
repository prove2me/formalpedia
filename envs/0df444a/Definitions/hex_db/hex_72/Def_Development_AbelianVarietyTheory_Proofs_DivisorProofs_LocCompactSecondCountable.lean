-- Prove2me | Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T00:51:27.187055+00:00
-- url     : https://prove2.me/theorems/db728458-c4ee-5f6b-a546-129ddec75b85
-- title:
--   Loc Compact Second Countable
-- statement:
--   Definitions and structural lemmas for Loc Compact Second Countable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCompactSecondCountable.lean

import Mathlib
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_fa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DistribHaarCharTransport
import Definitions.hex_5e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedAction
import Definitions.hex_a8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexMulMeasure
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_0b.Thm_GlobalTheory_BorelUMod_isInducing_GU_val
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_38.hex_98.Thm_GlobalTheory_LGrp_mem_lineParU_U
import Theorems.hex_f3.hex_02.Thm_GlobalTheory_LGrp_row_eq_zero_of_col
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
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
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open MeasureTheory GlobalTheory.PRep GlobalTheory.LGrp Formalism.UG Matrix GlobalTheory.BorelUMod
open scoped NNReal Pointwise
noncomputable section
namespace GlobalTheory.LineUMod
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
abbrev fixK (σ : L →+* L) : Subfield L := σ.eqLocusField (RingHom.id L)
instance (σ : L →+* L) : IsTopologicalRing (fixK σ) := inferInstanceAs (IsTopologicalRing (fixK σ).toSubring)
instance (σ : L →+* L) [SecondCountableTopology L] : SecondCountableTopology (fixK σ) :=
  TopologicalSpace.Subtype.secondCountableTopology (fixK σ : Set L)
def basisEquiv {σ : L →+* L} (hσ : ∀ x, σ (σ x) = x) (hc : Continuous σ) {θ d : L} (hθ : θ + σ θ = 1) (hd : σ d = -d)
    (hd0 : d ≠ 0) : (Fin 2 → fixK σ) ≃ₜ+ L where
  toFun x := θ * x 0 + d * x 1
  invFun z := ![⟨z + σ z, by show σ _ = _; simp [hσ, add_comm]⟩, ⟨d⁻¹ * (z - θ * (z + σ z)), by
    show σ _ = d⁻¹ * (z - θ * (z + σ z))
    simp only [map_mul, map_inv₀, map_sub, map_add, hσ, hd, inv_neg]
    linear_combination d⁻¹ * (z + σ z) * hθ⟩]
  left_inv x := by
    have h0 : σ (x 0) = x 0 := (x 0).2
    have h1 : σ (x 1) = x 1 := (x 1).2
    have h2 : θ * x 0 + d * x 1 + σ (θ * x 0 + d * x 1) = x 0 := by
      simp only [map_mul, map_add, h0, h1, hd]
      linear_combination (x 0 : L) * hθ
    funext i
    fin_cases i
    · exact Subtype.ext h2
    · refine Subtype.ext ?_
      show d⁻¹ * (θ * x 0 + d * x 1 - θ * (θ * x 0 + d * x 1 + σ (θ * x 0 + d * x 1))) = x 1
      rw [h2]; field_simp; ring
  right_inv z := by
    show θ * (z + σ z) + d * (d⁻¹ * (z - θ * (z + σ z))) = z
    field_simp; ring
  map_add' x y := by simp only [Pi.add_apply, Subfield.coe_add]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun i => by
    fin_cases i
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact Continuous.subtype_mk (by fun_prop) _
section Mat
omit [Valued L (WithZero (Multiplicative ℤ))]
def nMat (x y : Fin n → L) (z : L) : Matrix (Fin (n + 2)) (Fin (n + 2)) L :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun j' => Fin.lastCases z x j') j) (fun i' => Fin.cases 0 (fun j' =>
    Fin.lastCases (Fin.lastCases 1 y i')
      (fun j'' => Fin.lastCases 0 (fun i'' => (1 : Matrix (Fin n) (Fin n) L) i'' j'') i') j') j) i
variable (x y : Fin n → L) (z : L)
@[simp] theorem nMat_zero_zero : nMat x y z 0 0 = 1 := rfl
@[simp] theorem nMat_zero_mid (j : Fin n) : nMat x y z 0 (midIdx j) = x j := by simp [nMat, midIdx]
@[simp] theorem nMat_zero_last : nMat x y z 0 (Fin.last (n + 1)) = z := by simp [nMat, ← Fin.succ_last]
@[simp] theorem nMat_mid_zero (i : Fin n) : nMat x y z (midIdx i) 0 = 0 := rfl
@[simp] theorem nMat_mid_mid (i j : Fin n) :
    nMat x y z (midIdx i) (midIdx j) = (1 : Matrix (Fin n) (Fin n) L) i j := by simp [nMat, midIdx]
@[simp] theorem nMat_mid_last (i : Fin n) : nMat x y z (midIdx i) (Fin.last (n + 1)) = y i := by
  simp [nMat, midIdx, ← Fin.succ_last]
@[simp] theorem nMat_last_zero : nMat x y z (Fin.last (n + 1)) 0 = 0 := rfl
@[simp] theorem nMat_last_mid (j : Fin n) : nMat x y z (Fin.last (n + 1)) (midIdx j) = 0 := by
  simp [nMat, midIdx, ← Fin.succ_last]
@[simp] theorem nMat_last_last : nMat x y z (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
  simp [nMat, ← Fin.succ_last]
theorem nMat_mul (x' y' : Fin n → L) (z' : L) :
    nMat x y z * nMat x' y' z' = nMat (x + x') (y + y') (z + x ⬝ᵥ y' + z') := by
  ext i j
  induction i using lineCases <;> induction j using lineCases <;>
    simp [mul_apply, sum_line, Matrix.one_apply, dotProduct] <;> ring
theorem nMat_zero : nMat (0 : Fin n → L) 0 0 = 1 := by
  ext i j
  induction i using lineCases <;> induction j using lineCases <;> simp [Matrix.one_apply]
theorem adjJ_nMat (σ : L →+* L) :
    adjJ σ (nMat x y z) = nMat (fun j => σ (y j.rev)) (fun i => σ (x i.rev)) (σ z) := by
  ext i j
  induction i using lineCases <;> induction j using lineCases <;> simp [adjJ, Matrix.one_apply, eq_comm]
end Mat
variable {σ : L →+* L} (hσ : ∀ x, σ (σ x) = x) (hc : Continuous σ)
def rowOf (σ : L →+* L) (y : Fin n → L) : Fin n → L := fun j => -σ (y j.rev)
theorem val_eq_nMat (g : (lineParU σ hσ hc n).U) :
    g.1.1.val = nMat (rowOf σ fun i => g.1.1.val (midIdx i) (Fin.last _)) (fun i => g.1.1.val (midIdx i) (Fin.last _))
      (g.1.1.val 0 (Fin.last _)) ∧
    g.1.1.val 0 (Fin.last _) + σ (g.1.1.val 0 (Fin.last _)) =
      (rowOf σ fun i => g.1.1.val (midIdx i) (Fin.last _)) ⬝ᵥ fun i => g.1.1.val (midIdx i) (Fin.last _) := by
  obtain ⟨h1, h2, h3⟩ := (mem_lineParU_U σ hσ hc g.1).1 g.2
  have h4 := row_eq_zero_of_col σ g.1 0 h1
  rw [Fin.rev_zero] at h4
  have h5 : adjJ σ g.1.1.val * g.1.1.val = 1 := by rw [← (mem_GU_iff_adjJ σ _).1 g.1.2, Units.inv_mul]
  generalize g.1.1.val = X at *
  have h6 : X (Fin.last _) (Fin.last _) = 1 := by
    have := congrFun (congrFun h5 (Fin.last _)) (Fin.last _)
    simpa [mul_apply, sum_line, adjJ, h1, h2] using this
  have e : X = nMat (fun j => X 0 (midIdx j)) (fun i => X (midIdx i) (Fin.last _)) (X 0 (Fin.last _)) := by
    ext i j
    induction i using lineCases <;> induction j using lineCases <;> simp [h1, h2, h3, h4, h6]
  rw [e, adjJ_nMat, nMat_mul] at h5
  have h7 : (fun j => X 0 (midIdx j)) = rowOf σ fun i => X (midIdx i) (Fin.last _) := funext fun j => by
    have := congrFun (congrFun h5 0) (midIdx j)
    simp only [nMat_zero_mid, Pi.add_apply, Matrix.one_apply_ne (zero_ne_midIdx j)] at this
    exact eq_neg_of_add_eq_zero_right this
  refine ⟨h7 ▸ e, ?_⟩
  have := congrFun (congrFun h5 0) (Fin.last _)
  simp only [nMat_zero_last, Matrix.one_apply_ne zero_ne_lastIdx] at this
  simp only [dotProduct, rowOf, neg_mul, Finset.sum_neg_distrib] at this ⊢
  linear_combination this
omit [Valued L (WithZero (Multiplicative ℤ))] in
include hσ in
theorem adjJ_mul_nMat (y : Fin n → L) (z : L) (hz : z + σ z = rowOf σ y ⬝ᵥ y) :
    adjJ σ (nMat (rowOf σ y) y z) * nMat (rowOf σ y) y z = 1 := by
  rw [adjJ_nMat, nMat_mul, ← nMat_zero]
  congr 1
  · funext j; simp [rowOf]
  · funext j; simp [rowOf, hσ]
  · simp only [dotProduct, rowOf, neg_mul, Finset.sum_neg_distrib] at hz ⊢
    linear_combination hz
def nElt (y : Fin n → L) (z : L) (hz : z + σ z = rowOf σ y ⬝ᵥ y) : (lineParU σ hσ hc n).U :=
  ⟨⟨⟨nMat (rowOf σ y) y z, adjJ σ (nMat (rowOf σ y) y z), mul_eq_one_comm.1 (adjJ_mul_nMat hσ y z hz),
    adjJ_mul_nMat hσ y z hz⟩, (mem_GU_iff_adjJ σ _).2 rfl⟩, (mem_lineParU_U σ hσ hc _).2 ⟨fun i hi => by
      induction i using lineCases
      · exact absurd rfl hi
      · rfl
      · rfl, rfl, fun i j => nMat_mid_mid _ _ _ i j⟩⟩
omit [Valued L (WithZero (Multiplicative ℤ))] in
include hσ in
theorem map_rowOf_dot (y : Fin n → L) : σ (rowOf σ y ⬝ᵥ y) = rowOf σ y ⬝ᵥ y := by
  simp only [dotProduct, rowOf, map_sum, map_mul, map_neg, hσ]
  rw [← Equiv.sum_comp Fin.revPerm]
  simp [mul_comm]
variable {θ d : L} (hθ : θ + σ θ = 1) (hd : σ d = -d) (hd0 : d ≠ 0)
def skewPart (z : L) : fixK σ := (basisEquiv hσ hc hθ hd hd0).symm z 1
theorem skewPart_coe (z : L) : (skewPart hσ hc hθ hd hd0 z : L) = d⁻¹ * (z - θ * (z + σ z)) := rfl
theorem continuous_skewPart : Continuous (skewPart hσ hc hθ hd hd0) :=
  (continuous_apply 1).comp (basisEquiv hσ hc hθ hd hd0).symm.continuous
omit [Valued L (WithZero (Multiplicative ℤ))] in
include hσ hθ hd in
theorem trace_corner (y : Fin n → L) (c : fixK σ) :
    θ * (rowOf σ y ⬝ᵥ y) + d * c + σ (θ * (rowOf σ y ⬝ᵥ y) + d * c) = rowOf σ y ⬝ᵥ y := by
  have h1 : σ c = c := c.2
  rw [map_add, map_mul, map_mul, map_rowOf_dot hσ, hd, h1]
  linear_combination (rowOf σ y ⬝ᵥ y) * hθ
def coord (n : ℕ) : (lineParU σ hσ hc n).U ≃ₜ (Fin n → L) × fixK σ where
  toFun g := (fun i => g.1.1.val (midIdx i) (Fin.last _), skewPart hσ hc hθ hd hd0 (g.1.1.val 0 (Fin.last _)))
  invFun p := nElt hσ hc p.1 _ (trace_corner hσ hθ hd p.1 p.2)
  left_inv g := by
    obtain ⟨h1, h2⟩ := val_eq_nMat hσ hc g
    refine Subtype.ext (Subtype.ext (Units.ext (Eq.trans ?_ h1.symm)))
    show nMat _ _ _ = _
    congr 1
    rw [← h2, skewPart_coe, mul_inv_cancel_left₀ hd0, add_sub_cancel]
  right_inv p := by
    refine Prod.ext (funext fun i => nMat_mid_last _ _ _ i) (Subtype.ext ?_)
    show (skewPart hσ hc hθ hd hd0 (nMat _ _ _ 0 (Fin.last _)) : L) = _
    rw [nMat_zero_last, skewPart_coe, trace_corner hσ hθ hd, add_sub_cancel_left, inv_mul_cancel_left₀ hd0]
  continuous_toFun := by
    have h : ∀ i j, Continuous fun g : (lineParU σ hσ hc n).U => g.1.1.val i j := fun i j =>
      (continuous_entry i j).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (continuous_pi fun i => h _ _).prodMk ((continuous_skewPart hσ hc hθ hd hd0).comp (h _ _))
  continuous_invFun := by
    refine Continuous.subtype_mk ((isInducing_GU_val hc _).continuous_iff.2 (continuous_matrix fun i j => ?_)) _
    show Continuous fun p : (Fin n → L) × fixK σ => nMat (rowOf σ p.1) p.1 (θ * (rowOf σ p.1 ⬝ᵥ p.1) + d * p.2) i j
    induction i using lineCases <;> induction j using lineCases <;>
      simp only [nMat_zero_zero, nMat_zero_mid, nMat_zero_last, nMat_mid_zero, nMat_mid_mid, nMat_mid_last,
        nMat_last_zero, nMat_last_mid, nMat_last_last, rowOf, dotProduct] <;> fun_prop
include hσ in

def normUnit (u : Lˣ) : (fixK σ)ˣ :=
  Units.mk0 ⟨u * σ u, by show σ _ = _; simp [hσ, mul_comm]⟩ fun e => by simpa using congrArg Subtype.val e
end GlobalTheory.LineUMod


