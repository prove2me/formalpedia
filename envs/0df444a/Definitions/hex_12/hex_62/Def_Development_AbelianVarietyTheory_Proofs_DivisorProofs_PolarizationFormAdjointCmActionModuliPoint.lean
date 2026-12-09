-- Prove2me | Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFormAdjointCmActionModuliPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFormAdjointCmActionModuliPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T00:17:25.175468+00:00
-- url     : https://prove2.me/theorems/1262c60f-4cb6-545a-9bf4-86fdfdae9f0d
-- title:
--   Polarization Form Adjoint Cm Action Moduli Point
-- statement:
--   Definitions and structural lemmas for Polarization Form Adjoint Cm Action Moduli Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationFormAdjointCmActionModuliPoint.lean

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_60.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationCrystalFormAdjointConjAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory GlobalTheory.DeRham GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PolAdjointRing
end GlobalTheory.PolAdjointRing


