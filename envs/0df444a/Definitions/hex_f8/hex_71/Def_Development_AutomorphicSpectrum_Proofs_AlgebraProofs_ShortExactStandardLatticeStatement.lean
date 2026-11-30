-- Prove2me | Definitions.hex_f8.hex_71.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactStandardLatticeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactStandardLatticeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:04:01.744547+00:00
-- url     : https://prove2.me/theorems/f871f279-2945-5718-887d-82cbf103b893
-- title:
--   Short Exact Standard Lattice Statement
-- statement:
--   Definitions and structural lemmas for Short Exact Standard Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ShortExactStandardLatticeStatement.lean

import Mathlib
import Definitions.hex_d8.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactStandardLattice
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num NumberField


