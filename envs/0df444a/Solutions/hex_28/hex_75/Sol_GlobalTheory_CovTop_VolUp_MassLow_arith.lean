-- Prove2me | solution 1 for GlobalTheory.CovTop.VolUp.MassLow.arith
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:26:47.625577+00:00
-- url     : https://prove2.me/submissions/9ab27a5c-8c9f-491a-82ef-2f081869d8fd

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Definitions.hex_a5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceConjMemArithmeticGroup
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_01.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupMeasureDecomposition
import Definitions.hex_ea.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMeasureUnitaryDetOneFactorNearIdentityStatement
import Definitions.hex_d1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarFrameBallLeStatement
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMassProductLowerBoundUnitaryPq
import Theorems.hex_4a.hex_94.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_arith
import Theorems.hex_88.hex_41.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_arith
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_9b.Thm_Formalism_G0_TypeIIUpP_arith
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.MassLow
theorem solution (f r : ℕ) (ε : ℝ) (hr : 1 ≤ r) (hε : 0 < ε) :
    (1 / 16 : ℝ) ^ (f * r ^ 2) * (8 * ε) ^ (f * (r ^ 2 - 1)) ≤ (ε ^ (r ^ 2 - 1) / (r : ℝ) ^ (r - 1)) ^ f := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn : r ^ (r - 1) ≤ 2 ^ (r ^ 2) := by
    calc r ^ (r - 1) ≤ (2 ^ r) ^ (r - 1) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (r * (r - 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (r ^ 2) := Nat.pow_le_pow_right (by norm_num) (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h1 : (r:ℝ) ^ (r - 1) ≤ 2 ^ (r ^ 2) := by exact_mod_cast hn
  have h2 : (8:ℝ) ^ (r ^ 2 - 1) ≤ 8 ^ (r ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have key : (1/16:ℝ) ^ (r ^ 2) * 8 ^ (r ^ 2 - 1) * (r:ℝ) ^ (r - 1) ≤ 1 := by
    calc (1/16:ℝ) ^ (r ^ 2) * 8 ^ (r ^ 2 - 1) * (r:ℝ) ^ (r - 1)
        ≤ (1/16:ℝ) ^ (r ^ 2) * 8 ^ (r ^ 2) * 2 ^ (r ^ 2) := by gcongr
      _ = 1 := by rw [← mul_pow, ← mul_pow]; norm_num
  have base : (1/16:ℝ) ^ (r ^ 2) * (8 * ε) ^ (r ^ 2 - 1) ≤ ε ^ (r ^ 2 - 1) / (r:ℝ) ^ (r - 1) := by
    rw [le_div_iff₀ (by positivity), mul_pow]
    have := mul_le_mul_of_nonneg_right key (le_of_lt (pow_pos hε (r ^ 2 - 1)))
    calc (1/16:ℝ) ^ (r ^ 2) * (8 ^ (r ^ 2 - 1) * ε ^ (r ^ 2 - 1)) * (r:ℝ) ^ (r - 1)
        = ((1/16:ℝ) ^ (r ^ 2) * 8 ^ (r ^ 2 - 1) * (r:ℝ) ^ (r - 1)) * ε ^ (r ^ 2 - 1) := by ring
      _ ≤ 1 * ε ^ (r ^ 2 - 1) := this
      _ = ε ^ (r ^ 2 - 1) := one_mul _
  rw [show f * r ^ 2 = r ^ 2 * f by ring, show f * (r ^ 2 - 1) = (r ^ 2 - 1) * f by ring,
    pow_mul, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) base f
