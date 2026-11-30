-- Prove2me | Definitions.hex_76.hex_e8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_DDFormC
-- name    : CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_DDFormC
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T02:51:18.218062+00:00
-- url     : https://prove2.me/theorems/76e80489-77db-5c0e-96b8-54fab65c120f
-- title:
--   DDForm C
-- statement:
--   Definitions and structural lemmas for DDForm C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/DDFormC.lean

import Definitions.hex_2a.hex_27.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_AtFormAdmOneOfSteps
import Definitions.hex_09.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L2NormScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
namespace Formalism.FourierDecayAlt.P.DDSmoothness
open Formalism.FourierDecayAlt.ThreeDimData
namespace GC
end GC
end Formalism.FourierDecayAlt.P.DDSmoothness
end


