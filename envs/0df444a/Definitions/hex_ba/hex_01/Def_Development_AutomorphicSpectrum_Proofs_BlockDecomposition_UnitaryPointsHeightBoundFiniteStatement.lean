-- Prove2me | Definitions.hex_ba.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundFiniteStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundFiniteStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:30:42.260952+00:00
-- url     : https://prove2.me/theorems/ba01dc9b-e8ea-50b6-b3a7-6add4d1d964d
-- title:
--   Unitary Points Height Bound Finite Statement
-- statement:
--   Definitions and structural lemmas for Unitary Points Height Bound Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryPointsHeightBoundFiniteStatement.lean

import Mathlib
import Definitions.hex_5b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundFinite
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal NumberField.AdeleRing
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor isTopologicalRing_tensor


