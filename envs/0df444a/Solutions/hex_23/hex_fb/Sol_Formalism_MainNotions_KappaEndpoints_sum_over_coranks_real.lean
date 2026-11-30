-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.sum_over_coranks_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:27:56.528123+00:00
-- url     : https://prove2.me/submissions/fc791eab-fceb-4641-be65-051a1255540f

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
import Theorems.hex_0d.hex_e5.Thm_Formalism_HermitianLatticeCounting_Final_S6_pairsLoss
import Theorems.hex_90.hex_bd.Thm_Formalism_HermitianLatticeCounting_Final_S6_ratioBound
import Theorems.hex_4e.hex_d7.Thm_Formalism_HermitianLatticeCounting_Final_S6_ratioSum
import Theorems.hex_0e.hex_15.Thm_Formalism_HermitianLatticeCounting_Final_S6_sEqKClose
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (N Cn k r f : ℕ) (b g NT D' D'' S' S'' : ℝ) (hN3 : 3 * Cn ≤ N) (hN : 11 ≤ N) (hb : 2 ≤ b) (hf : 1 ≤ f)
    (hlf : Real.log f ≤ (r : ℝ) ^ 2) (hk : k2R0 N * (2 * r + 2) ^ 2 ≤ k) (hg0 : 0 < g) (hg : ((k : ℝ) * b) ^ 8 ≤ g)
    (hS' : 1 ≤ S') (hS'' : 1 ≤ S'') (hD' : 0 ≤ D') (hD'' : 0 ≤ D'') (hNT : 0 ≤ NT)
    (hDH' : D' ≤ b ^ (N * (2 * r + 2) ^ 2 * f) * S' ^ 2) (hDH'' : D'' ≤ b ^ (N * (2 * r + 2) ^ 2 * f) * S'' ^ 2)
    (hNTH : NT ≤ b ^ (N * (2 * r + 2) ^ 2 * f)) :
    1 + ∑ s ∈ Finset.Icc 1 (k - 1), ((Cn : ℝ) / g) ^ (s * k * f) * (D' * D'' * NT) ^ (Cn * s) *
          ((Cn * s * f : ℕ) : ℝ) ^ (4 * s * f) +
        (2 / g) ^ (k * k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * k * f) * NT ^ k *
          ((b ^ (N * (2 * r + 2) ^ 2 * f)) ^ (10 * k) * (S' * S'') ^ (10 * k)) ≤
      3 * (S' * S'') ^ ((2 * Cn + 10) * k) := by
  set Hn := b ^ (N * (2 * r + 2) ^ 2 * f) with hHn
  have hN1 : 1 ≤ N := by omega
  have hH1 : 1 ≤ Hn := one_le_pow₀ (by linarith)
  have hSS : 1 ≤ S' * S'' := by nlinarith
  have hratio : ((N : ℝ) / g) ^ (k * f) * Hn ^ N * ((N * k * f : ℕ) : ℝ) ^ (4 * f) ≤ 1 / 2 := by
    have h := (Formalism.HermitianLatticeCounting.Final.S6.ratioBound N hN1).choose_spec k r f b g hb hf hlf
    unfold k2R0 at hk
    rw [dif_pos hN1] at hk
    exact h hk hg
  have hmid : ∑ s ∈ Finset.Icc 1 (k - 1), ((Cn : ℝ) / g) ^ (s * k * f) * (D' * D'' * NT) ^ (Cn * s) *
      ((Cn * s * f : ℕ) : ℝ) ^ (4 * s * f) ≤ (S' * S'') ^ (2 * Cn * k) := by
    have hsum := Formalism.HermitianLatticeCounting.Final.S6.ratioSum N k f g Hn hg0 hH1 hratio
    calc _ ≤ ∑ s ∈ Finset.Icc 1 (k - 1), (((N : ℝ) / g) ^ (s * k * f) * Hn ^ (N * s) *
          ((N * s * f : ℕ) : ℝ) ^ (4 * s * f)) * (S' * S'') ^ (2 * Cn * k) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsk : s ≤ k := by have := (Finset.mem_Icc.1 hs).2; omega
          have h1 := Formalism.HermitianLatticeCounting.Final.S6.pairsLoss Cn s k D' D'' NT Hn S' S'' hsk hH1 hS' hS'' hD' hD'' hNT hDH' hDH'' hNTH
          have h2 : Hn ^ (3 * Cn * s) ≤ Hn ^ (N * s) := pow_le_pow_right₀ hH1 (Nat.mul_le_mul_right s hN3)
          have hCN : (Cn : ℝ) ≤ N := by exact_mod_cast (by omega : Cn ≤ N)
          have h3 : ((Cn : ℝ) / g) ^ (s * k * f) ≤ ((N : ℝ) / g) ^ (s * k * f) :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hCN hg0.le) _
          have h4 : ((Cn * s * f : ℕ) : ℝ) ^ (4 * s * f) ≤ ((N * s * f : ℕ) : ℝ) ^ (4 * s * f) := by
            refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
            exact_mod_cast Nat.mul_le_mul_right f (Nat.mul_le_mul_right s (by omega : Cn ≤ N))
          have h5 : (D' * D'' * NT) ^ (Cn * s) ≤ Hn ^ (N * s) * (S' * S'') ^ (2 * Cn * k) :=
            le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
          calc ((Cn : ℝ) / g) ^ (s * k * f) * (D' * D'' * NT) ^ (Cn * s) * ((Cn * s * f : ℕ) : ℝ) ^ (4 * s * f)
              ≤ ((N : ℝ) / g) ^ (s * k * f) * (Hn ^ (N * s) * (S' * S'') ^ (2 * Cn * k)) * ((N * s * f : ℕ) : ℝ) ^ (4 * s * f) :=
                mul_le_mul (mul_le_mul h3 h5 (by positivity) (by positivity)) h4 (by positivity) (by positivity)
            _ = _ := by ring
      _ = (∑ s ∈ Finset.Icc 1 (k - 1), ((N : ℝ) / g) ^ (s * k * f) * Hn ^ (N * s) *
          ((N * s * f : ℕ) : ℝ) ^ (4 * s * f)) * (S' * S'') ^ (2 * Cn * k) := by rw [Finset.sum_mul]
      _ ≤ 1 * (S' * S'') ^ (2 * Cn * k) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := one_mul _
  have hlast : (2 / g) ^ (k * k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * k * f) * NT ^ k * (Hn ^ (10 * k) * (S' * S'') ^ (10 * k)) ≤
      (S' * S'') ^ (10 * k) := by
    have h := Formalism.HermitianLatticeCounting.Final.S6.sEqKClose N k f g Hn NT (by omega) hg0 hH1 hNT hNTH hratio
    have h2 : Hn ^ (10 * k) ≤ Hn ^ ((N - 1) * k) := pow_le_pow_right₀ hH1 (Nat.mul_le_mul_right k (by omega))
    have h0 : 0 ≤ (2 / g) ^ (k * k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * k * f) * NT ^ k := by positivity
    calc _ = ((2 / g) ^ (k * k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * k * f) * NT ^ k * Hn ^ (10 * k)) * (S' * S'') ^ (10 * k) := by ring
      _ ≤ ((2 / g) ^ (k * k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * k * f) * NT ^ k * Hn ^ ((N - 1) * k)) * (S' * S'') ^ (10 * k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h0) (by positivity)
      _ ≤ 1 * (S' * S'') ^ (10 * k) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := one_mul _
  have e1 : (1 : ℝ) ≤ (S' * S'') ^ ((2 * Cn + 10) * k) := one_le_pow₀ hSS
  have e2 : (S' * S'') ^ (2 * Cn * k) ≤ (S' * S'') ^ ((2 * Cn + 10) * k) :=
    pow_le_pow_right₀ hSS (Nat.mul_le_mul_right k (by omega))
  have e3 : (S' * S'') ^ (10 * k) ≤ (S' * S'') ^ ((2 * Cn + 10) * k) :=
    pow_le_pow_right₀ hSS (Nat.mul_le_mul_right k (by omega))
  linarith
end Formalism.MainNotions.KappaEndpoints
