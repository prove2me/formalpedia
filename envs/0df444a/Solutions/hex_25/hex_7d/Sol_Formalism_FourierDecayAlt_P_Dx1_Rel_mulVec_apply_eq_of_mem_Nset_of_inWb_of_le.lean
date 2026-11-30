-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.Rel.mulVec_apply_eq_of_mem_Nset_of_inWb_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:58:00.688518+00:00
-- url     : https://prove2.me/submissions/0378efb6-d68e-4f3c-97f3-a54ff2cf6acc

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx1.Rel
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z)
    (ρ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hρ : ρ ∈ Nset k r)
    (j : Fin (2 * r + k + 1)) (hj : r ≤ j.val) : (ρ *ᵥ z) j = z j := by
  obtain ⟨-, hN2, hN3⟩ := hρ
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · by_cases hjk : j.val ≤ r + k
    · rw [hN3 j j hj hjk hj, if_pos rfl, one_mul]
    · rw [hz j (Or.inr (by omega)), mul_zero]
  · intro i _ hij
    by_cases hi : i.val < r ∨ r + k < i.val
    · rw [hz i hi, mul_zero]
    · push_neg at hi
      rw [hN3 j i hi.1 hi.2 hj, if_neg (Ne.symm hij), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h
end Formalism.FourierDecayAlt.P.Dx1.Rel
