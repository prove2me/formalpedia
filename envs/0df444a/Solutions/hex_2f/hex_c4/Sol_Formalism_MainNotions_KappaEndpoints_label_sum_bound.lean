-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.label_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:36:46.576929+00:00
-- url     : https://prove2.me/submissions/9ab90c7d-6ba0-4725-bb6c-3340159221aa

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_95.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_two_rank_add_two_eq_m
import Theorems.hex_3b.hex_f0.Thm_Formalism_MainNotions_KappaEndpoints_label_real_inequality
import Theorems.hex_34.hex_ef.Thm_Formalism_MainNotions_KappaEndpoints_one_le_sigma_product
import Theorems.hex_91.hex_02.Thm_Formalism_MainNotions_KappaEndpoints_one_le_height_bound
import Theorems.hex_1b.hex_9c.Thm_Formalism_MainNotions_KappaEndpoints_minor_norm_le_height
import Theorems.hex_28.hex_bf.Thm_Formalism_MainNotions_KappaEndpoints_minor_norm_pos
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ} {CH Cs C Ch Cp Cc : ℝ} (hC : 0 ≤ C) (hCp : 0 ≤ Ch)
    (hCs : Cp + 4 ≤ Cs) (h2 : LatticeIndexAndWeightTheory.T2 D large₂ X om CH Cs C) (h3 : LatticeIndexAndWeightTheory.LatticeIndicesFiniteBound D X) {u : D.what₂.Word} (hT : LatticeIndexAndWeightTheory.TieOK X u)
    (hc : MinorCosetSum large₂ X u CH Cc) (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.rS) (T : Finset (ℕ → D.host.E))
    (hTm : ∀ δ ∈ T, ∃ t : D.s.Term u u, LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t ∧ LatticeIndexAndWeightTheory.jOf X t = j ∧ k2lab X t = δ) :
    ∑ δ ∈ T, k2a large₂ CH Cs C j δ * k2e large₂ CH Ch Cp j δ ≤ k2A1 large₂ C Ch Cc j := by
  set Q := (C / (D.R.k : ℝ)) ^ ((j : ℝ) * ((D.R.k : ℝ) - 1 - j) * D.R.f) with hQ
  set G1 := Hb large₂.sc.b C D.R.m D.R.f ^ (C * (D.R.rS : ℝ) ^ 4) with hG1
  set G2 := Hb large₂.sc.b Ch D.R.m D.R.f ^ (Ch * (D.R.rS : ℝ) ^ 4) with hG2
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by positivity) _
  have hH := one_le_height_bound large₂ hC (D := D)
  have hHp := one_le_height_bound large₂ hCp (D := D)
  have hG10 : 0 ≤ G1 := Real.rpow_nonneg (by linarith) _
  have hG20 : 0 ≤ G2 := Real.rpow_nonneg (by linarith) _
  have hjr : j ≤ D.R.rS := (Finset.mem_Icc.1 hj).2
  have hrk : (D.R.rS : ℝ) + 1 ≤ D.R.k := by
    have h1 := two_rank_add_two_eq_m D; have h2 := D.R.m_add_three_le_k
    exact_mod_cast (by omega : D.R.rS + 1 ≤ D.R.k)
  have hexp : ((j : ℝ) + 1) + Cp * D.R.k + 3 * (D.R.rS : ℝ) ≤ Cs * D.R.k := by
    have hj' : (j : ℝ) ≤ D.R.rS := by exact_mod_cast hjr
    have hk0 : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
    have : (Cp + 4) * (D.R.k : ℝ) ≤ Cs * D.R.k := mul_le_mul_of_nonneg_right hCs hk0
    have hr0 : (0 : ℝ) ≤ D.R.rS := Nat.cast_nonneg _
    nlinarith
  have each : ∀ δ ∈ T, k2a large₂ CH Cs C j δ * k2e large₂ CH Ch Cp j δ ≤
      Q * G1 * G2 * Hb large₂.sc.b C D.R.m D.R.f ^ (((j : ℝ) + 1) / 2) *
        k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j δ ^ (-(3 * (D.R.rS : ℝ))) := by
    intro δ hδ
    obtain ⟨t, hG, rfl, rfl⟩ := hTm δ hδ
    exact label_real_inequality D.R.k (LatticeIndexAndWeightTheory.jOf X t) Q _ _ _ G1 G2 Cs Cp (3 * (D.R.rS : ℝ)) hQ0 (minor_norm_pos X h3 hT t hG)
      (minor_norm_le_height large₂ X h2 hT t hG) hH (one_le_sigma_product _ _ _) hG10 hG20 hexp
  calc ∑ δ ∈ T, k2a large₂ CH Cs C j δ * k2e large₂ CH Ch Cp j δ
      ≤ ∑ δ ∈ T, Q * G1 * G2 * Hb large₂.sc.b C D.R.m D.R.f ^ (((j : ℝ) + 1) / 2) *
        k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j δ ^ (-(3 * (D.R.rS : ℝ))) := Finset.sum_le_sum each
    _ = Q * G1 * G2 * Hb large₂.sc.b C D.R.m D.R.f ^ (((j : ℝ) + 1) / 2) *
        ∑ δ ∈ T, k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j δ ^ (-(3 * (D.R.rS : ℝ))) := by rw [Finset.mul_sum]
    _ ≤ Q * G1 * G2 * Hb large₂.sc.b C D.R.m D.R.f ^ (((j : ℝ) + 1) / 2) *
        Hb large₂.sc.b Cc D.R.m D.R.f ^ (Cc * (D.R.rS : ℝ)) :=
        mul_le_mul_of_nonneg_left (hc j hj T hTm)
          (mul_nonneg (mul_nonneg (mul_nonneg hQ0 hG10) hG20) (Real.rpow_nonneg (by linarith) _))
    _ = k2A1 large₂ C Ch Cc j := rfl
end Formalism.MainNotions.KappaEndpoints
