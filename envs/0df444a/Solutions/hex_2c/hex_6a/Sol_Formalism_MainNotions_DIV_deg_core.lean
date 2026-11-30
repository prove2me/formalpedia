-- Prove2me | solution 1 for Formalism.MainNotions.DIV.deg_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:50.77529+00:00
-- url     : https://prove2.me/submissions/aee101de-5a8b-41e5-a832-3465d71fdd7c

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.BasicNotions.DV
variable {D : D7}
namespace Formalism.MainNotions.DIV
theorem _root_.solution {A B W f S0 S1 kN kT T b1 P Q : ℝ} (hA : |A| ≤ W + f * (P * S1) + T * (P * b1))
    (hB : |B| ≤ Q * f * (S0 + (kN + kT))) (hW : 0 ≤ W) (hf : 0 ≤ f) (hS0 : 0 ≤ S0) (hS : S0 ≤ S1) (hkN : 0 ≤ kN)
    (hkT : kT ≤ kN) (hT : 0 ≤ T) (hb : 0 ≤ b1) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    |A - B| ≤ 2 * W + (P + 2 * Q) * (f * (S1 + kN) + T * b1) := by
  obtain ⟨a1, a2⟩ := abs_le.1 hA
  obtain ⟨c1, c2⟩ := abs_le.1 hB
  have h2 : Q * f * (S0 + (kN + kT)) ≤ Q * f * (S1 + 2 * kN) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hQ hf)
  have h5 : 0 ≤ Q * f * S1 := mul_nonneg (mul_nonneg hQ hf) (hS0.trans hS)
  have h3 : 0 ≤ P * (f * kN) := mul_nonneg hP (mul_nonneg hf hkN)
  have h4 : 0 ≤ Q * (T * b1) := mul_nonneg hQ (mul_nonneg hT hb)
  rw [abs_le]
  constructor <;> nlinarith
end Formalism.MainNotions.DIV
