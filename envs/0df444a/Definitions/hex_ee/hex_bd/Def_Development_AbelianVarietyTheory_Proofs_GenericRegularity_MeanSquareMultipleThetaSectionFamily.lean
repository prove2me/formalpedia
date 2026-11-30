-- Prove2me | Definitions.hex_ee.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MeanSquareMultipleThetaSectionFamily
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_MeanSquareMultipleThetaSectionFamily
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:10.167088+00:00
-- url     : https://prove2.me/theorems/eebd5b29-8b74-57d2-93c4-ee41c0fe2b40
-- title:
--   Mean Square Multiple Theta Section Family
-- statement:
--   Definitions and structural lemmas for Mean Square Multiple Theta Section Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/MeanSquareMultipleThetaSectionFamily.lean

import Mathlib
import Definitions.hex_d1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RigFrame
import Definitions.hex_ac.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NormalisedPointsSatisfySingleFrame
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


