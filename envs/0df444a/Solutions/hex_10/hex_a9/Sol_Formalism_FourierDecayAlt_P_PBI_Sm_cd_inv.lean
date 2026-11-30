-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:03:26.666579+00:00
-- url     : https://prove2.me/submissions/4078e183-7793-4d90-963a-73af28278b6c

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution {f : E → ℂ} (hf : ContDiffAt ℝ ∞' f x) (h0 : f x ≠ 0) :
    ContDiffAt ℝ ∞' (fun y => (f y)⁻¹) x := hf.inv h0
end Formalism.FourierDecayAlt.P.PBI.Sm
