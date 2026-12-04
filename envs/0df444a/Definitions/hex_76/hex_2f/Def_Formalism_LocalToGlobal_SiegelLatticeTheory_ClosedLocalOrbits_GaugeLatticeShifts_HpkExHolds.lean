-- Prove2me | Definitions.hex_76.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HpkExHolds
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HpkExHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:29:03.931286+00:00
-- url     : https://prove2.me/theorems/762fc797-afc7-5d5e-b390-058a58b17707
-- title:
--   Hpk Ex Holds
-- statement:
--   Definitions and structural lemmas for Hpk Ex Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HpkExHolds.lean

import Mathlib
import Definitions.hex_60.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacLocOfHpk
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_f4.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SigmaFiniteRestrictSubgroup
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HaarTranslationMeasurability
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
def Cm (g : Mt k r) (p : SS k r) : Mt k r := mulM (mulM (mulM (mulM (p.1.1, p.1.2), g), p.2.2), p.2.1)
def Tm (g : Mt k r) (p : Mt k r × Mt k r) : Mt k r := mulM (mulM (p.1, g), invM p.2)
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HaarTranslationMeasurability
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 HaarTranslationMeasurability
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL


