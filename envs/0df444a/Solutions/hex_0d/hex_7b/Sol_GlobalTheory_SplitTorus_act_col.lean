-- Prove2me | solution 1 for GlobalTheory.SplitTorus.act_col
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:13:10.079251+00:00
-- url     : https://prove2.me/submissions/3507f802-31df-450f-80c0-89b2c74d2fae

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (d : Fin n → ℂ) (b : Fin n) :
    (P * diagonal d * P⁻¹) *ᵥ (P *ᵥ Pi.single b 1) = d b • (P *ᵥ Pi.single b 1) := by
  have hPiP : P⁻¹ * P = 1 := nonsing_inv_mul P ((isUnit_iff_isUnit_det P).1 hP)
  rw [mulVec_mulVec, Matrix.mul_assoc, hPiP, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  funext a
  simp only [mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring
