-- Prove2me | Definitions.hex_43.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_IntegrableGNRpowOfLintegralLtTop
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_IntegrableGNRpowOfLintegralLtTop
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:11:29.025896+00:00
-- url     : https://prove2.me/theorems/43373647-e85e-5c6d-97de-2c6346417596
-- title:
--   Integrable GNRpow Of Lintegral Lt Top
-- statement:
--   Definitions and structural lemmas for Integrable GNRpow Of Lintegral Lt Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/IntegrableGNRpowOfLintegralLtTop.lean

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants
end Formalism.FourierDecayAlt.P


