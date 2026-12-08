-- Prove2me | solution 1 for GlobalTheory.Mass.PrimMeanRow.num_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:40:15.416834+00:00
-- url     : https://prove2.me/submissions/e1dc5ce0-fd2f-446d-8630-e95a56d6a6ce

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_5b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMass
import Definitions.hex_40.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticesMoveWithIsometries
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBound
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_e0.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumMonoSubadditive
import Definitions.hex_1a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatInIsLattice
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_76.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLatticeOfUnimodularLandherrStatement
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StdLatIsOrthoLatticeAndMassProperties
import Definitions.hex_f5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeMassRatioStatement
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRowLatticeOrthogonalSplitPrimeStatement
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanCountPrimitiveSublatticesOverGenus
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.PrimMeanRow
namespace GlobalTheory.Mass.PrimMeanRow
theorem _root_.solution (a b mk M de N C f : ℝ) (j s : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hmk : 0 < mk) (hde : 1 ≤ de)
    (hN : 1 ≤ N) (hC : 16 ≤ C) (hf : 1 ≤ f) (hs : 2 ≤ s) (hM : mk * N ^ (j + s - 1) ≤ M) :
    a * b * (de ^ 2) ^ ((j : ℝ) / 2) * (de ^ 2 * N ^ 2) ^ ((9 * (s : ℝ) + 8 + 4 * Real.logb 2 (2 * f)) / 2) ≤
      M * ((de / N) ^ (j + s) * (de * N) ^ (C * s + C * Real.log f) * (b * a / mk)) := by
  have hd0 : 0 < de := by linarith
  have hN0 : 0 < N := by linarith
  have hx : 1 ≤ de * N := by nlinarith
  have hx0 : 0 < de * N := by linarith
  have e1 : (de ^ 2) ^ ((j : ℝ) / 2) = de ^ j := by
    rw [← Real.rpow_natCast de 2, ← Real.rpow_mul hd0.le, ← Real.rpow_natCast de j]
    congr 1; push_cast; ring
  have e2 : ∀ E : ℝ, (de ^ 2 * N ^ 2) ^ (E / 2) = (de * N) ^ E := fun E => by
    rw [← mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx0.le]
    congr 1; push_cast; ring
  have hl : 0 ≤ Real.log f := Real.log_nonneg hf
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hlb : Real.logb 2 (2 * f) ≤ 1 + 2 * Real.log f := by
    have h2 := Real.log_two_gt_d9
    rw [Real.logb, Real.log_mul (by norm_num) (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  have hE : (9 * (s : ℝ) + 8 + 4 * Real.logb 2 (2 * f)) + 1 ≤ C * s + C * Real.log f := by nlinarith
  have h3 := Real.rpow_le_rpow_of_exponent_le hx hE
  rw [Real.rpow_add_one hx0.ne'] at h3
  rw [e1, e2]
  set X := (de * N) ^ (9 * (s : ℝ) + 8 + 4 * Real.logb 2 (2 * f))
  set Y := (de * N) ^ (C * s + C * Real.log f)
  have hX : 0 ≤ X := Real.rpow_nonneg hx0.le _
  have hY : 0 ≤ Y := Real.rpow_nonneg hx0.le _
  have h4 : X * N ≤ Y := le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hX) h3
  have h5 : de ^ j ≤ de ^ (j + s) := pow_le_pow_right₀ hde (by omega)
  have e3 : N ^ (j + s) = N ^ (j + s - 1) * N := by rw [← pow_succ]; congr 1; omega
  calc a * b * de ^ j * X ≤ a * b * de ^ (j + s) * (Y / N) := by
        have : X ≤ Y / N := (le_div_iff₀ hN0).2 h4
        gcongr
    _ = (mk * N ^ (j + s - 1)) * ((de / N) ^ (j + s) * Y * (b * a / mk)) := by
        rw [div_pow, e3]; field_simp
    _ ≤ _ := by gcongr
end GlobalTheory.Mass.PrimMeanRow
