-- Prove2me | Definitions.hex_16.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuFacts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuFacts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:59:24.709861+00:00
-- url     : https://prove2.me/theorems/16c76ed6-d935-56bb-bb74-ec63a37379b4
-- title:
--   Cut Jmu Facts
-- statement:
--   Definitions and structural lemmas for Cut Jmu Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuFacts.lean

import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
import Definitions.hex_5c.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPfKFin
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [CompleteSpace Wp] [CompleteSpace Wq]
variable {Bs : B.RealPlaceData k r Wp Wq} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {h : ℝ}
  {u u' : Fin k → ℝ} {νq νq' : Measure (Formalism.QuantumDeterminants.Mt k r)} {A : JDat k r Wp Wq}
end
end Formalism.FourierDecayAlt.P.CutBP.Jmu


