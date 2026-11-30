-- Prove2me | solution 1 for UpperTheory.kvalGe_of_norm_mfact_mul_coeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:11:02.324802+00:00
-- url     : https://prove2.me/submissions/1cd8c119-a401-4c1c-9c90-51a654716b96

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_75.hex_5a.Def_Formalism_GaussJetBounds_Statement
import Definitions.hex_19.hex_46.Def_Development_AutomorphicArithmetic_OrbitLabellings_KvalGeOfNormMfactMulCoeffLe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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


section
open scoped BigOperators
namespace UpperTheory.ColumnLengthWeights
open Formalism.MainNotions.product_zeroth_first_parts
private theorem card_eq_sum_colLen (μ : YoungDiagram) :
    μ.cells.card = ∑ c : Fin (μ.rowLen 0), μ.colLen c := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range (μ.rowLen 0))]
  · rw [← Fin.sum_univ_eq_sum_range (fun j => (μ.cells.filter fun c => c.2 = j).card)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [YoungDiagram.colLen_eq_card]
    rfl
  · rintro ⟨i, j⟩ h
    rw [Finset.mem_coe, Finset.mem_range]
    have h0 : (0, j) ∈ μ := μ.up_left_mem (Nat.zero_le i) le_rfl (Finset.mem_coe.mp h)
    exact YoungDiagram.mem_iff_lt_rowLen.mp h0
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N0 N1 : ℕ) (a : Lt → ℕ)
omit [Fintype Lt] [DecidableEq Lt] in
private theorem minorXZ_hom (s : Lt) (p : ℕ) (I : Fin p ↪o Fin N1) :
    MvPolynomial.IsWeightedHomogeneous (wt N0 N1 a) (minorXZ N0 N1 s p I) (p • a s) := by
  have hent : ∀ i k : Fin p, MvPolynomial.IsWeightedHomogeneous (wt N0 N1 a)
      (∑ b : Fin N0, MvPolynomial.X (Sum.inl (s, (i : ℕ), b)) * MvPolynomial.X (Sum.inr (s, b, I k)) :
        MvPolynomial (XZ Lt N0 N1) ℤ) (a s) := by
    intro i k
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun b _ => ?_
    have := (MvPolynomial.isWeightedHomogeneous_X ℤ (wt N0 N1 a) (Sum.inl (s, (i : ℕ), b))).mul
      (MvPolynomial.isWeightedHomogeneous_X ℤ (wt N0 N1 a) (Sum.inr (s, b, I k)))
    simpa only [wt, Sum.elim_inl, Sum.elim_inr, zero_add] using this
  unfold minorXZ
  rw [Matrix.det_apply]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def]
  apply Submodule.smul_mem (MvPolynomial.weightedHomogeneousSubmodule ℤ (wt N0 N1 a) _)
  have := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ (fun _ => a s)
    (fun i _ => hent (σ i) i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
  exact this
omit [DecidableEq Lt] in
private theorem Gxz_hom (nu : Lt → YoungDiagram) (I : ColChoice N1 nu) :
    MvPolynomial.IsWeightedHomogeneous (wt N0 N1 a) (Gxz N0 N1 nu I)
      (∑ s, (nu s).cells.card • a s) := by
  unfold Gxz
  have h := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
    (fun s => ∏ c : Fin ((nu s).rowLen 0), minorXZ N0 N1 s ((nu s).colLen (c : ℕ)) (I s c))
    (fun s => ∑ c : Fin ((nu s).rowLen 0), (nu s).colLen (c : ℕ) • a s)
    (fun s _ => MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ _
      (fun c _ => minorXZ_hom N0 N1 a s _ (I s c)))
  convert h using 2 with s
  rw [← Finset.sum_smul, card_eq_sum_colLen]
private theorem deg_of_mem_support (nu : Lt → YoungDiagram) (I : ColChoice N1 nu) (μ : XZ Lt N0 N1 →₀ ℕ)
    (hμ : μ ∈ (Gxz N0 N1 nu I).support) (t : Lt) :
    ∑ ab : Fin N0 × Fin N1, (Finsupp.sumFinsuppEquivProdFinsupp μ).2 (t, ab) = (nu t).cells.card := by
  classical
  set a : Lt → ℕ := fun z => if z = t then 1 else 0 with ha
  have hw := Gxz_hom N0 N1 a nu I (MvPolynomial.mem_support_iff.mp hμ)
  have hr : ∑ s, (nu s).cells.card • a s = (nu t).cells.card := by
    rw [Finset.sum_eq_single t]
    · simp [ha]
    · intro b _ hb
      simp [ha, hb]
    · simp
  set T : Finset (XZ Lt N0 N1) := Finset.univ.map
    ⟨fun ab : Fin N0 × Fin N1 => (Sum.inr (t, ab) : XZ Lt N0 N1), fun x y h => by simpa using h⟩ with hT
  have hwt : Finsupp.weight (wt N0 N1 a) μ = ∑ ab : Fin N0 × Fin N1, μ (Sum.inr (t, ab)) := by
    rw [Finsupp.weight_apply,
      Finsupp.sum_of_support_subset μ (Finset.subset_union_left (s₂ := T)) _ (by simp)]
    rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := μ.support) (s₂ := T))]
    · rw [hT, Finset.sum_map]
      refine Finset.sum_congr rfl fun ab _ => ?_
      change μ (Sum.inr (t, ab)) • wt N0 N1 a (Sum.inr (t, ab)) = μ (Sum.inr (t, ab))
      simp [wt, ha]
    · intro x _ hx
      cases x with
      | inl y => simp [wt]
      | inr z =>
        obtain ⟨t', ab⟩ := z
        have hne : t' ≠ t := by
          rintro rfl
          exact hx (Finset.mem_map.mpr ⟨ab, Finset.mem_univ _, rfl⟩)
        simp [wt, ha, hne]
  simp only [Finsupp.snd_sumFinsuppEquivProdFinsupp]
  rw [← hwt, hw, hr]
end UpperTheory.ColumnLengthWeights
end

set_option autoImplicit false
open scoped BigOperators
open UpperTheory.ColumnLengthWeights
namespace UpperTheory
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (Lt : Type) [Fintype Lt] [DecidableEq Lt] (N0 N1 : ℕ) (nu : Lt → YoungDiagram)
    (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (B : ℝ),
    (∀ κ : Lt × Fin N0 × Fin N1 →₀ ℕ, (∀ t, ∑ ab : Fin N0 × Fin N1, κ (t, ab) = (nu t).cells.card) →
      ‖((Formalism.DworkPowerSeriesWeights.mfact κ : ℕ) : ℂ_[l]) * MvPowerSeries.coeff κ Th‖ ≤ (l : ℝ) ^ (-B)) →
    Formalism.MainNotions.product_zeroth_first_parts.KvalGe N0 N1 l nu Th B := by
  intro l _ Lt _ _ N0 N1 nu Th B h I m
  classical
  have hpos : (0 : ℝ) ≤ (l : ℝ) ^ (-B) := Real.rpow_nonneg (Nat.cast_nonneg l) _
  unfold Formalism.MainNotions.product_zeroth_first_parts.applyAt0
  rw [MvPolynomial.coeff_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpos fun μ hμ => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with hm
  · have h1 := h _ (deg_of_mem_support N0 N1 nu I μ hμ)
    have h2 : ((Finsupp.sumFinsuppEquivProdFinsupp μ).2.prod fun _ n => (n.factorial : ℂ_[l])) =
        ((Formalism.DworkPowerSeriesWeights.mfact (Finsupp.sumFinsuppEquivProdFinsupp μ).2 : ℕ) : ℂ_[l]) := by
      unfold Formalism.DworkPowerSeriesWeights.mfact Finsupp.prod
      rw [Nat.cast_prod]
    rw [h2, mul_assoc, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans h1
  · rw [norm_zero]; exact hpos
end UpperTheory
