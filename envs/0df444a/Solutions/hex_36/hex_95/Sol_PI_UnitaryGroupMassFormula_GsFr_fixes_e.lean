-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.fixes_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:33:30.534356+00:00
-- url     : https://prove2.me/submissions/d2503993-80b2-438a-8852-c84d3db478dc

import Definitions.hex_dc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermXGen
import Definitions.hex_5c.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PartEq
import Theorems.hex_5a.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_fvec_lt
import Theorems.hex_da.hex_4f.Thm_PI_UnitaryGroupMassFormula_GsFr_fvec_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {s : B.Mat k r} {z : Fin (2 * r + k + 1) → ℂ} (hs : ∀ a, s *ᵥ fvec k r z a = fvec k r z a) :
    ∀ a : Fin r, s *ᵥ bvec (eI k r a) = bvec (eI k r a) := by
  intro a
  have := hs ⟨a.val, by omega⟩
  rwa [fvec_lt] at this
end PI.UnitaryGroupMassFormula.GsFr
