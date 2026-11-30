-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_smul_0b6d3ed1c7e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:04:29.738073+00:00
-- url     : https://prove2.me/submissions/781bd6e7-66ed-4bcb-b930-1cfb0d6c575a

import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_fd.hex_75.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegIsFdegCayley

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory
open scoped InnerProductSpace ENNReal Matrix
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (c : NNReal) (hc : 0 < c)
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H) :
    fdegOf (Formalism.REAL.muG ε) σ v = (c : ℝ) * fdegOf (((c : NNReal) : ℝ≥0∞) • Formalism.REAL.muG ε) σ v := by
  unfold fdegOf
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ hc']
end Formalism.MainNotions.BridgeLemma₂
