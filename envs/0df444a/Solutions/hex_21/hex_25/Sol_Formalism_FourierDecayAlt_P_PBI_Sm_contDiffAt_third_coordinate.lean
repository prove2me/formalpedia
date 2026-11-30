-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.contDiffAt_third_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:42:25.537668+00:00
-- url     : https://prove2.me/submissions/115ca921-06c8-4e0b-b26d-23d1436e0e88

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution {c : E → Co r} (hc : ContDiffAt ℝ ∞' c x) : ContDiffAt ℝ ∞' (fun y => (c y).2.2.1) x := hc.snd.snd.fst
end Formalism.FourierDecayAlt.P.PBI.Sm
