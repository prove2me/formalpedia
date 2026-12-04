-- Prove2me | Definitions.hex_00.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AppellHumbertMeanSquareEqOfProportionalSections
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_AppellHumbertMeanSquareEqOfProportionalSections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T17:46:15.076235+00:00
-- url     : https://prove2.me/theorems/00e456fc-06cf-5cfd-bb0e-bac635aa6ed8
-- title:
--   Appell Humbert Mean Square Eq Of Proportional Sections
-- statement:
--   Definitions and structural lemmas for Appell Humbert Mean Square Eq Of Proportional Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/AppellHumbertMeanSquareEqOfProportionalSections.lean

import Mathlib
import Definitions.hex_d1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RigFrame
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm
open scoped Matrix nonZeroDivisors
namespace GlobalTheory.FrameNorm
end GlobalTheory.FrameNorm


