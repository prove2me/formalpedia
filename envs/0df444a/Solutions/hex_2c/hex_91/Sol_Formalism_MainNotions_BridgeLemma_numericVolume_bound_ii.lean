-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.numericVolume_bound_ii
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:36:05.00416+00:00
-- url     : https://prove2.me/submissions/2f1cd4a8-dde8-4bbd-9c46-0b65c02552c3

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_02.hex_65.Thm_Formalism_MainNotions_BridgeLemma_product_le_enlarged_losses
import Theorems.hex_59.hex_8b.Thm_Formalism_HermitianLatticeCounting_P_minBoundSecondZero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k r : ℕ) (C A G T T' g v t la lc pa pc hs dim : ℝ)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hA : A ≤ C) (hG : 0 < G) (hT : 0 < T) (hT' : 0 < T') (hg : 1 ≤ g) (hv : 0 < v)
    (ht : 0 < t) (hla : 0 ≤ la) (hlac : la ≤ lc) (hpa : 1 ≤ pa) (hpac : pa ≤ pc) (hhs : 0 ≤ hs) (hdim : 0 < dim)
    (hTA : T' / T ≤ A) (hlow : (k : ℝ) ^ (3 * r) ≤ g⁻¹ ^ (2 * r + 2) * T' * t)
    (hL2 : nv k r G T g v * hs / dim ≤ la * t⁻¹ ^ k) :
    nv k r G T g v * hs * T⁻¹ ^ k / dim ≤ lc * pc ^ 2 * (C / k) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hg0 : 0 < g := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hTA
  have h := Formalism.HermitianLatticeCounting.P.minBoundSecondZero k r A G T T' g v t la (Real.sqrt hs) dim hr hk hG hT hT' hg hv ht hla hdim hTA hlow
    (by rw [Real.sq_sqrt hhs]; exact hL2)
  rw [Real.sq_sqrt hhs] at h
  refine h.trans ?_
  have hbase : A / (k * g ^ (2 * r + 2)) ≤ C / k := by
    have hgp : (1 : ℝ) ≤ g ^ (2 * r + 2) := one_le_pow₀ hg
    rw [div_le_div_iff₀ (by positivity) hk0]
    have : A ≤ C * g ^ (2 * r + 2) := by nlinarith
    nlinarith
  have hb0 : 0 ≤ A / (k * g ^ (2 * r + 2)) := by positivity
  have h1 : (A / (k * g ^ (2 * r + 2))) ^ k ≤ (C / k) ^ k := pow_le_pow_left₀ hb0 hbase k
  refine (mul_le_mul_of_nonneg_left h1 hla).trans ?_
  have hC0 : 0 ≤ C := hA0.le.trans hA
  exact product_le_enlarged_losses la lc pa pc _ hla hlac hpa hpac (by positivity)
end Formalism.MainNotions.BridgeLemma
