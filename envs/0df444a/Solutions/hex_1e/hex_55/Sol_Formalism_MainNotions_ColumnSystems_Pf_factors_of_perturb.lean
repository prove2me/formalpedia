-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.factors_of_perturb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:03:19.586329+00:00
-- url     : https://prove2.me/submissions/0774f7a7-24ab-4470-944a-c12bcf025a38

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Theorems.hex_18.hex_3e.Thm_Formalism_MainNotions_ColumnSystems_Pf_vLEO_iff
import Theorems.hex_15.hex_63.Thm_Formalism_MainNotions_ColumnSystems_Pf_eq_unit_pow
import Theorems.hex_3a.hex_fc.Thm_Formalism_MainNotions_ColumnSystems_Pf_isUnit_one_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {Kf V V' : Type} [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module O V]
    [AddCommGroup V'] [Module O V'] {p : ℕ} {w : O} (hw : Irreducible w) (h2 : w ^ 2 = (p : O))
    (be : V → V' → Kf) (A : Submodule O V) (A' : Submodule O V') (n c : ℕ) (D : ℝ) (hD : 4 * D < (c : ℝ))
    (x : Fin n → V) (y : Fin n → V') (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A') (δ : Fin n → O)
    (hδ : ∀ i, δ i ≠ 0 ∧ vLEO p (δ i) D) (ν : Fin n → Fin n → O)
    (hT : ∀ i j, be (x i) (y j) = algebraMap O Kf ((if i = j then δ i else 0) + w ^ c * ν i j)) :
    FactorsLE p be A A' n D := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact Or.inl hn
  right
  refine ⟨x, y, hx, hy, ?_⟩
  choose u hu using fun i => eq_unit_pow hw (hδ i).1
  obtain ⟨k, hkdef⟩ : ∃ k : Fin n → ℕ, ∀ i, k i = dvrOrderNat (δ i) := ⟨_, fun _ => rfl⟩
  have hu' : ∀ i, δ i = (u i : O) * w ^ k i := fun i => by rw [hkdef]; exact hu i
  have hk : ∀ i, k i < c := by
    intro i
    have h := (vLEO_iff hw h2 (hδ i).1 D).mp (hδ i).2
    rw [← hkdef] at h
    have h0 : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
    have : (k i : ℝ) < c := by linarith
    exact_mod_cast this
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ k ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨N, hNdef⟩ : ∃ N : Matrix (Fin n) (Fin n) O,
      ∀ i j, N i j = (((u i)⁻¹ : Oˣ) : O) * w ^ (c - k i - 1) * ν i j :=
    ⟨Matrix.of fun i j => (((u i)⁻¹ : Oˣ) : O) * w ^ (c - k i - 1) * ν i j, fun _ _ => rfl⟩
  obtain ⟨zl, hzdef⟩ : ∃ zl : Fin n → O, ∀ l, zl l = (u i0 : O) * (((u l)⁻¹ : Oˣ) : O) * w ^ (k i0 - k l) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin n) (Fin n) O, (1 + w • N) * Q = 1 := by
    obtain ⟨U, hU⟩ := isUnit_one_add hw N
    exact ⟨↑U⁻¹, by rw [← hU]; exact U.mul_inv⟩
  have hzl : ∀ l, δ l * zl l = δ i0 := by
    intro l
    have hle : k l ≤ k i0 := hi0 l (Finset.mem_univ _)
    rw [hu' l, hu' i0, hzdef]
    have hb : w ^ k i0 = w ^ k l * w ^ (k i0 - k l) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hb]
    have hu1 : (u l : O) * (((u l)⁻¹ : Oˣ) : O) = 1 := Units.mul_inv (u l)
    linear_combination (u i0 : O) * w ^ k l * w ^ (k i0 - k l) * hu1
  have hD1 : ∀ i j, δ i * (w * N i j) = w ^ c * ν i j := by
    intro i j
    have hc : w ^ c = w ^ k i * w * w ^ (c - k i - 1) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      have := hk i
      omega
    have hu1 : (u i : O) * (((u i)⁻¹ : Oˣ) : O) = 1 := Units.mul_inv (u i)
    rw [hNdef, hu' i, hc]
    linear_combination (w ^ k i * w * w ^ (c - k i - 1) * ν i j) * hu1
  have hB : ∀ i l, (if i = l then δ i else 0) + w ^ c * ν i l = δ i * (1 + w • N) i l := by
    intro i l
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, hD1 i l, Matrix.one_apply, mul_ite, mul_one,
      mul_zero]
  refine ⟨δ i0, Q * Matrix.diagonal zl, (hδ i0).1, (hδ i0).2, fun i j => ?_⟩
  have hBM : ∑ l, δ i * (1 + w • N) i l * (Q * Matrix.diagonal zl) l j = if i = j then δ i0 else 0 := by
    have hmul : ∑ l, (1 + w • N) i l * (Q * Matrix.diagonal zl) l j =
        ((1 + w • N) * (Q * Matrix.diagonal zl)) i j := by
      rw [Matrix.mul_apply]
    simp_rw [mul_assoc (δ i)]
    rw [← Finset.mul_sum, hmul, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.diagonal_apply]
    split_ifs with hij
    · exact hzl i
    · exact mul_zero _
  calc ∑ l, be (x i) (y l) * algebraMap O Kf ((Q * Matrix.diagonal zl) l j)
      = algebraMap O Kf (∑ l, δ i * (1 + w • N) i l * (Q * Matrix.diagonal zl) l j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hT, hB]
        simp only [map_mul]
    _ = if i = j then algebraMap O Kf (δ i0) else 0 := by
        rw [hBM]
        split_ifs <;> simp
end Formalism.MainNotions.ColumnSystems.Pf
