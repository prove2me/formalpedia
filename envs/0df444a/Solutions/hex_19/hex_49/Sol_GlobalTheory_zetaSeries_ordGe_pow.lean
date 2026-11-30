-- Prove2me | solution 1 for GlobalTheory.zetaSeries_ordGe_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T01:22:27.12286+00:00
-- url     : https://prove2.me/submissions/20e949ec-beb4-41b6-9b25-55d258818f90

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_75.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChainLemmaMultivariatePowerSeriesCoordinateFormStatement
import Definitions.hex_e1.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightedOrderGePrimePowOfSumPurePowersAddStatement
import Definitions.hex_cc.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ZetaSeriesCoeffMulLe
import Theorems.hex_e7.hex_d3.Thm_GlobalTheory_zetaSeries_ordGe_mono
import Theorems.hex_df.hex_08.Thm_GlobalTheory_zetaSeries_ordGe_one
import Theorems.hex_75.hex_02.Thm_GlobalTheory_zetaSeries_ordGe_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
open GlobalTheory
open MvPowerSeries
variable {C : Type*} [Field C] (v : AddValuation C (WithTop ℝ)) {M : ℕ} (ρ : Fin M → ℝ)
namespace GlobalTheory
theorem _root_.solution {f : MvPowerSeries (Fin M) C} {r : ℝ} (hf : OrdGe v ρ f r) (n : ℕ) :
    OrdGe v ρ (f ^ n) (n * r) := by
  induction n with
  | zero => simpa using zetaSeries_ordGe_one v ρ
  | succ n ih =>
    rw [pow_succ]
    exact zetaSeries_ordGe_mono v ρ (zetaSeries_ordGe_mul v ρ ih hf) (by push_cast; linarith)
end GlobalTheory
