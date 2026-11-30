-- Prove2me | Definitions.hex_20.hex_97.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_PhiReg
-- name    : CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_PhiReg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T03:06:37.015108+00:00
-- url     : https://prove2.me/theorems/209760b3-acfb-58f4-a9fb-f52c067ff092
-- title:
--   Phi Reg
-- statement:
--   Definitions and structural lemmas for Phi Reg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/PhiReg.lean

import Definitions.hex_0d.hex_14.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingReduction
import Definitions.hex_f8.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiRegOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
namespace Formalism.FourierDecayAlt.P.S3dx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
namespace G
end G
end Formalism.FourierDecayAlt.P.S3dx4
end


