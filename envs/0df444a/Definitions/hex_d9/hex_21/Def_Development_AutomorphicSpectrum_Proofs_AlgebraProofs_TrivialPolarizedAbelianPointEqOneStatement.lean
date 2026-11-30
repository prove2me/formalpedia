-- Prove2me | Definitions.hex_d9.hex_21.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TrivialPolarizedAbelianPointEqOneStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TrivialPolarizedAbelianPointEqOneStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:57:28.040247+00:00
-- url     : https://prove2.me/theorems/d921a939-f9b2-4739-9097-e845db857be7
-- title:
--   Trivial Polarized Abelian Point Eq One Statement
-- statement:
--   Definitions and structural lemmas for Trivial Polarized Abelian Point Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TrivialPolarizedAbelianPointEqOneStatement.lean

import Mathlib
import Definitions.hex_e2.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TrivialPolarizedAbelianPointEqOne
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory


