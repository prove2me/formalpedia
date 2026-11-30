-- Prove2me | Definitions.hex_a2.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoOfAsymptoticBoundsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoOfAsymptoticBoundsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:21:35.498212+00:00
-- url     : https://prove2.me/theorems/a2f4bb7f-3914-5e67-a2dd-efdfc3806a8e
-- title:
--   Tendsto Of Asymptotic Bounds Statement
-- statement:
--   Definitions and structural lemmas for Tendsto Of Asymptotic Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoOfAsymptoticBoundsStatement.lean

import Mathlib
import Definitions.hex_17.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoOfAsymptoticBounds
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology


