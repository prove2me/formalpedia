-- Prove2me | Definitions.hex_e6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionEqScalarSqNormalisedBesselTorusCon
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionEqScalarSqNormalisedBesselTorusCon
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:04:51.297296+00:00
-- url     : https://prove2.me/theorems/e6dc00e8-105f-5716-bdf8-de869f70f159
-- title:
--   Bessel Function Eq Scalar Sq Normalised Bessel Torus Con
-- statement:
--   Definitions and structural lemmas for Bessel Function Eq Scalar Sq Normalised Bessel Torus Con, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionEqScalarSqNormalisedBesselTorusCon.lean

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_3e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementPropertiesStatement
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConjStatement
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.ThA
end GlobalTheory.ThA


