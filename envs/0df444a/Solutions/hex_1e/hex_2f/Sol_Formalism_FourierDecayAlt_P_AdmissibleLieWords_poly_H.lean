-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.AdmissibleLieWords.poly_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:06:44.638628+00:00
-- url     : https://prove2.me/submissions/543524a6-231f-47c6-8eff-3adf80a45b58

import Definitions.hex_1a.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordLengthLe
import Definitions.hex_c4.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZinvBound
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_5c.hex_64.Thm_Formalism_FourierDecayAlt_P_poly_adm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexConjugate ContDiff Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.AdmissibleLieWords
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.AdmissibleLieWords
theorem _root_.solution {d : ℕ} {P : Mat k r → ℂ} (hP : U.IsPolyDeg d P) (n : ℕ) :
    ∃ M : ℝ, ∀ w, admitted n w → w ≠ [] → ∀ g ∈ GV k r, ‖Dw w P g‖ ≤ M * gN g ^ (d * w.length) := by
  obtain ⟨-, C, hC, hb⟩ := Formalism.FourierDecayAlt.P.poly_adm (n := n) hP
  refine ⟨C, fun w hw hne g hg => le_trans (hb w hw g hg) (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have hl : 1 ≤ w.length := List.length_pos_iff.2 hne
  exact pow_le_pow_right₀ (gN_ge_one hg) (Nat.le_mul_of_pos_right d hl)
end Formalism.FourierDecayAlt.P.AdmissibleLieWords
