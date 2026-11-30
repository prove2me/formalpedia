-- Prove2me | Definitions.hex_8b.hex_f6.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_DoubleCosetDecomposition
-- name    : CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_DoubleCosetDecomposition
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:24.347851+00:00
-- url     : https://prove2.me/theorems/8bf6106a-65ae-4320-b611-07dcf80091cb
-- title:
--   Double Coset Decomposition
-- statement:
--   Definitions and structural lemmas for Double Coset Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/DoubleCosetDecomposition.lean

import Definitions.hex_0d.hex_14.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingReduction
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_DoubleCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants
namespace G
end G
end Formalism.FourierDecayAlt.P
end


