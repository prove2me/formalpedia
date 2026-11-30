-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.model_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:50:59.151082+00:00
-- url     : https://prove2.me/submissions/5294384f-2903-4ac9-a5d3-9cb37fb3ecbe

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Theorems.hex_3e.hex_d5.Thm_Formalism_LFunctionChainParameters_LChain2_modLat_cancel
import Theorems.hex_15.hex_5d.Thm_Formalism_LFunctionChainParameters_LChain2_oneInputS
import Theorems.hex_98.hex_bc.Thm_Formalism_LFunctionChainParameters_LChain2_ball_entry
import Theorems.hex_ea.hex_ed.Thm_Formalism_LFunctionChainParameters_LChain2_model_card
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg
import Theorems.hex_b5.hex_35.Thm_Formalism_LFunctionChainParameters_ProjectiveLineModels_inclusion_matrix_isometry
import Theorems.hex_16.hex_34.Thm_Formalism_LFunctionChainParameters_ProjectiveLineModels_standard_lattice_fg
import Theorems.hex_3d.hex_83.Thm_Formalism_LFunctionChainParameters_ProjectiveLineModels_standard_lattice_span_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
open Formalism.LFunctionChainParameters.ProjectiveLineModels (stdLat inclMat)
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
variable (v : InfinitePlace K) (m f T p₁ t₁ Mw : ℕ) (hb : ℝ)
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution (sg : ℝ) (hT : 4 ≤ T) (hsg : 0 < sg) (hsg20 : sg ≤ 1 / 20) (hMw : 1 / sg ≤ (Mw : ℝ)) :
    (modelFam K v m f T p₁ t₁ Mw hb).LatHyp sg := by
  obtain ⟨ha, hab, hcard⟩ := model_card f T hT
  have hMpos : 0 < Mw := by
    have : (0 : ℝ) < (Mw : ℝ) := lt_of_lt_of_le (by positivity) hMw
    exact_mod_cast this
  have hbpos : (0 : ℝ) < (((T - 1) ^ f : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le ha hab
  have hN' : ∀ u, (modelFam K v m f T p₁ t₁ Mw hb).N' u = stdLat K (Fin ((T - 2) ^ f)) :=
    fun u => modLat_cancel K (tau0 K p₁ t₁) (stdLat K (Fin ((T - 2) ^ f)))
  have hRs : MatrixLatticeEstimates.RsG (modelFam K v m f T p₁ t₁ Mw hb).ιf = (Mw : ℝ) * (((T - 1) ^ f : ℕ) : ℝ) := by
    show ∑ _i : Fin Mw, ((Fintype.card (Fin ((T - 2) ^ f) ⊕ Fin ((T - 1) ^ f - (T - 2) ^ f)) : ℕ) : ℝ) = _
    rw [hcard]
    simp
  have hdel : (modelFam K v m f T p₁ t₁ Mw hb).del
      = 1 - (((T - 2) ^ f : ℕ) : ℝ) / (((T - 1) ^ f : ℕ) : ℝ) := by
    show 1 - ((Fintype.card (Fin ((T - 2) ^ f)) : ℕ) : ℝ)
      / ((Fintype.card (Fin ((T - 2) ^ f) ⊕ Fin ((T - 1) ^ f - (T - 2) ^ f)) : ℕ) : ℝ) = _
    rw [hcard, Fintype.card_fin]
  have hapos : (0 : ℝ) < (((T - 2) ^ f : ℕ) : ℝ) := by exact_mod_cast ha
  have hable : (((T - 2) ^ f : ℕ) : ℝ) ≤ (((T - 1) ^ f : ℕ) : ℝ) := by exact_mod_cast hab
  refine ⟨⟨?_, ?_, ?_, ?_, ProjectiveLineModels.standard_lattice_fg K _, ProjectiveLineModels.standard_lattice_span_eq_top K _, ?_, ?_, ?_, ?_,
    fun _ _ => le_max_left _ _, ?_, ?_, ?_, ?_⟩, fun _ => one_pos, ?_, fun _ => ProjectiveLineModels.inclusion_matrix_isometry _ _, hbpos, hsg,
    hsg20, ?_, by show (-1 : ℝ) ≤ 0; norm_num, by show (0 : ℝ) ≤ sg / 2; positivity, by show (0 : ℝ) ≤ sg / 2; positivity, le_rfl, ?_, ?_⟩
  · intro w
    show IsUnit (1 : Matrix (Fin ((T - 2) ^ f)) (Fin ((T - 2) ^ f)) ℂ).det
    simp
  · intro i w
    show IsUnit ((((Real.exp (-(dT f T) / 2) : ℝ) : ℂ)) • (1 : Matrix (Fin ((T - 2) ^ f)) (Fin ((T - 2) ^ f)) ℂ)).det
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (IsUnit.mk0 _ (by exact_mod_cast (Real.exp_pos _).ne')).pow _
  · intro i
    show IsUnit (1 : Matrix (Fin ((T - 2) ^ f)) (Fin ((T - 2) ^ f)) ℂ).det
    simp
  · show IsUnit (1 : Matrix (Fin ((T - 2) ^ f)) (Fin ((T - 2) ^ f)) ℂ).det
    simp
  · intro i
    rw [hN']
    exact ProjectiveLineModels.standard_lattice_fg K _
  · intro i
    rw [hN']
    exact ProjectiveLineModels.standard_lattice_span_eq_top K _
  · show 0 < ∑ _i : Fin Mw, Fintype.card (Fin ((T - 2) ^ f))
    simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_pos hMpos ha
  · intro i
    rw [hN']
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · rw [hdel, sub_nonneg, div_le_one hbpos]
    exact hable
  · rw [hdel]
    have : 0 < (((T - 2) ^ f : ℕ) : ℝ) / (((T - 1) ^ f : ℕ) : ℝ) := div_pos hapos hbpos
    linarith
  · rw [hdel]
    show _ * ((Fintype.card (Fin ((T - 2) ^ f) ⊕ Fin ((T - 1) ^ f - (T - 2) ^ f)) : ℕ) : ℝ)
      ≤ ((Fintype.card (Fin ((T - 2) ^ f)) : ℕ) : ℝ)
    rw [hcard, Fintype.card_fin]
    have : (1 - (1 - (((T - 2) ^ f : ℕ) : ℝ) / (((T - 1) ^ f : ℕ) : ℝ))) * (((T - 1) ^ f : ℕ) : ℝ)
        = (((T - 2) ^ f : ℕ) : ℝ) := by
      field_simp
      ring
    rw [this]
  · intro i k j
    exact ball_entry K _ _ v k j
  · intro i
    exact (Matrix.one_mul (inclMat (Fin ((T - 2) ^ f)) (Fin ((T - 1) ^ f - (T - 2) ^ f)))).symm
  · rw [hRs]
    show (((T - 1) ^ f : ℕ) : ℝ) / sg ≤ _
    calc (((T - 1) ^ f : ℕ) : ℝ) / sg = 1 / sg * (((T - 1) ^ f : ℕ) : ℝ) := by ring
      _ ≤ (Mw : ℝ) * (((T - 1) ^ f : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hMw hbpos.le
  · show Real.sqrt 0 ≤ sg / 2
    rw [Real.sqrt_zero]
    positivity
  · have := oneInputS (Fin Mw) (Fin ((T - 2) ^ f) ⊕ Fin ((T - 1) ^ f - (T - 2) ^ f))
    rw [hcard] at this
    exact this
end Formalism.LFunctionChainParameters.LChain2
