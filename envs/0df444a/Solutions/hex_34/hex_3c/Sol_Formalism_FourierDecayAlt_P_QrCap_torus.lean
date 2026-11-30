-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:10.763551+00:00
-- url     : https://prove2.me/submissions/f74f2e57-e703-4ff8-aa58-5006c71670e6

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_3b.hex_87.Thm_Formalism_FourierDecayAlt_P_QrCap_unitB_fr
import Theorems.hex_80.hex_fe.Thm_Formalism_FourierDecayAlt_P_QrCap_sum_single
import Theorems.hex_55.hex_2e.Thm_Formalism_FourierDecayAlt_P_QrCap_diag_exp_blockW
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution {g : Mx k r} (hgU : g ∈ UH (Hpk k r)) (θ : Fin k → ℝ) :
    NormedSpace.exp (∑ c : Fin k, ((θ c : ℂ) * Complex.I) • unitB (Hpk k r) (fr k r g) c c) =
      g * PI.UpqRep.blockW k r (Dg θ) * g⁻¹ := by
  have hu : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).2 (WeylGroupFacts.isUnit_of_uh hgU)
  have hs : ∑ c : Fin k, ((θ c : ℂ) * Complex.I) • unitB (Hpk k r) (fr k r g) c c =
      g * Matrix.diagonal (dθ k r θ) * g⁻¹ := by
    simp_rw [unitB_fr hgU]
    rw [← sum_single (r := r) θ, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hs, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, diag_exp_blockW]
end Formalism.FourierDecayAlt.P.QrCap
