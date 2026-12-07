-- Prove2me | Definitions.hex_74.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallHeightVectorIsotropicStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallHeightVectorIsotropicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:32:16.84428+00:00
-- url     : https://prove2.me/theorems/7409b4a3-0a11-575d-9f69-769b13f22134
-- title:
--   Small Height Vector Isotropic Statement
-- statement:
--   Definitions and structural lemmas for Small Height Vector Isotropic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmallHeightVectorIsotropicStatement.lean

import Mathlib
import Definitions.hex_43.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallHeightVectorIsotropic
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal


