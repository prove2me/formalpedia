-- Prove2me | solution 1 for Formalism.FourierDecayAlt.Q.EabGlW.out_of_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:56:28.711873+00:00
-- url     : https://prove2.me/submissions/e4f5239c-aab7-4f1c-9527-a31cc8c11817

import Definitions.hex_ec.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GeneralLinearLevel_ExpMulVecFix
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_7d.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GeneralLinearLevel_HpartUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Q.EabGlW
open Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.Q.EabGlW
theorem _root_.solution {i : Fin (r + 1)} {q v : Fin (2 * r + k + 1)} (hq : Out k r i q)
    (hv : q = GBasic.sig k r v) : Out k r i v := by
  subst hv
  have := i.isLt
  have := v.isLt
  unfold Out at hq ⊢
  unfold GBasic.sig at hq
  split_ifs at hq with h
  · rcases hq with hq | hq <;> (try simp only [Fin.val_mk] at hq) <;> omega
  · exact hq
end Formalism.FourierDecayAlt.Q.EabGlW
