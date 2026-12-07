-- Prove2me | Definitions.hex_d6.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleBoundOfJointAnisotropicStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleBoundOfJointAnisotropicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:34:13.830243+00:00
-- url     : https://prove2.me/theorems/d689f9f5-5101-5f87-88e0-ac17bdbbdba6
-- title:
--   Idele Bound Of Joint Anisotropic Statement
-- statement:
--   Definitions and structural lemmas for Idele Bound Of Joint Anisotropic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleBoundOfJointAnisotropicStatement.lean

import Mathlib
import Definitions.hex_3a.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleBoundOfJointAnisotropic
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal


