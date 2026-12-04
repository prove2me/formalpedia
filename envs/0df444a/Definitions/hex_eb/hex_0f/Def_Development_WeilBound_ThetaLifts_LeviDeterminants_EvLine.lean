-- Prove2me | Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvLine
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_EvLine
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:33:55.796384+00:00
-- url     : https://prove2.me/theorems/eb0fb8d4-d101-5292-b5a0-45ed12064b3f
-- title:
--   Ev Line
-- statement:
--   Definitions and structural lemmas for Ev Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvLine.lean

import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
import Definitions.hex_80.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoundMulTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct SchwartzMap LineDeriv
namespace PositivityTheory.ThKF0.Line
open PositivityTheory.ThKF0.Lib
section LineProof
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def chirp (c : ℝ) (q : V → ℝ) (x : V) : ℂ := Complex.exp (Complex.I * ((-(2 * Real.pi) * c * q x : ℝ) : ℂ))
end LineProof
end PositivityTheory.ThKF0.Line


