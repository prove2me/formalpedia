-- Prove2me | solution 1 for GlobalTheory.MeanOne.one_term_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:25:35.353935+00:00
-- url     : https://prove2.me/submissions/af75682c-d912-400d-97f0-f53ee0295021

import Mathlib
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfInputs
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
import Definitions.hex_10.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyChangeFormula
import Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundFromExactAsymptotic
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
import Definitions.hex_4f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMean
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_cd.hex_7c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistCoverDesign_IsCoverHalf_dvd
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9d.hex_49.Thm_GlobalTheory_LatChange_collapse_tagDR
import Theorems.hex_93.hex_b5.Thm_GlobalTheory_LatChange_le_dim
import Theorems.hex_8b.hex_20.Thm_GlobalTheory_LatChange_tagDR_whom
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory.CovHt (DeRhamMinusHodgeTateGoodPrimesAt DeRhamHodgeTateDifferenceKilledAt)
noncomputable section
open GlobalTheory GlobalTheory.MeanOne
open GlobalTheory.LatChange
namespace GlobalTheory.MeanOne
theorem _root_.solution (D : D7) (Y : ShimX D.what₂.Tau) (h3 : DeRhamMinusHodgeTateGoodPrimesAt Y) (ht : DeRhamHodgeTateDifferenceKilledAt Y) (Sx : Finset ℕ) (R : ℝ) (p : ℕ) (hp : p.Prime)
    (hd : ¬ p ∣ 2 * dE D) (hl : p ∉ Y.lev) (τ : D.what₂.Tau) (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ Y.N)
    (Q : Pol D.what₂.Tau Y.N) (hQ : Q.IsHomogeneous (dimY Y + 1 - k)) :
    Y.arDeg (Sx.erase p) R (pSum τ k * Q) - Y.arDeg (insert p Sx) R (pSum τ k * Q) =
      Real.log p * ((Nat.factorial k : ℝ) * ∑' n : ℕ, ((p : ℝ) ^ k)⁻¹ ^ (n + 1) *
          Y.chern (chLie Y.j (k - 1) (frobEmb D p (n + 1) (Sum.inl τ)) * Q)) -
        Real.log p / ((p : ℝ) - 1) * ((k : ℝ) * Y.chern (pLow Y.j τ (k - 1) * Q)) := by
  have hp2 : p ≠ 2 := by rintro rfl; exact hd (dvd_mul_right _ _)
  have hu : UnramE D p := fun h => hd (Dvd.dvd.mul_left h 2)
  have hm : dimY Y + 1 - k + k = dimFl D.what₂.Tau Y.N + 1 :=
    Nat.sub_add_cancel (le_dim _ τ _ _ hkN)
  have e1 := h3 Sx R p hp hp2 hu hl τ k hk _ hm _ (tagDR_whom _ _ _ Q hQ)
  have e2 := ht Sx R p hp τ k hk Q
  rw [collapse_tagDR] at e1
  have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hf' : (Nat.factorial (k - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hfk : (Nat.factorial k : ℝ) = k * (Nat.factorial (k - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  rw [← Y.arMix_DR, ← Y.arMix_HT, ← map_sub]
  have key : tagDR D.what₂.Tau Y.N (pSum τ k * Q) - tagHT D.what₂.Tau Y.N (pSum τ k * Q) =
      (Nat.factorial k : ℝ) • ((tagDR D.what₂.Tau _ (C ((Nat.factorial k : ℝ)⁻¹) * pk D _ τ k) -
          tagHT D.what₂.Tau _ (C ((Nat.factorial k : ℝ)⁻¹) * pk D _ τ k)) * tagDR D.what₂.Tau _ Q) +
        tagHT D.what₂.Tau _ (pk D _ τ k) * (tagDR D.what₂.Tau _ Q - tagHT D.what₂.Tau _ Q) := by
    rw [← smul_eq_C_mul, map_smul, map_smul, ← smul_sub, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hf, one_smul,
      map_mul, map_mul]
    change tagDR _ _ (pk D _ τ k) * _ - tagHT _ _ (pk D _ τ k) * _ = _
    ring
  rw [key, map_add, map_smul, e1, e2, add_zero]
  have e3 : Y.chern (chLie Y.j (k - 1) (Sum.inl τ) * Q) =
      (Nat.factorial (k - 1) : ℝ)⁻¹ * Y.chern (pLow Y.j τ (k - 1) * Q) := by
    rw [← smul_eq_mul (Nat.factorial (k - 1) : ℝ)⁻¹, ← map_smul, smul_eq_C_mul, ← mul_assoc]
    rfl
  rw [e3, smul_eq_mul]
  generalize (∑' n : ℕ, ((p : ℝ) ^ k)⁻¹ ^ (n + 1) *
          Y.chern (chLie Y.j (k - 1) (frobEmb D p (n + 1) (Sum.inl τ)) * Q)) = T
  rw [hfk]
  have : (Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k - 1) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hf'
  linear_combination (-(Real.log p / ((p : ℝ) - 1) * k *
    Y.chern (pLow Y.j τ (k - 1) * Q))) * this
end GlobalTheory.MeanOne
