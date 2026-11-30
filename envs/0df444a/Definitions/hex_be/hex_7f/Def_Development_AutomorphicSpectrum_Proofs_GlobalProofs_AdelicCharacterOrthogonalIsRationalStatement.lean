-- Prove2me | Definitions.hex_be.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterOrthogonalIsRationalStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterOrthogonalIsRationalStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:11.912701+00:00
-- url     : https://prove2.me/theorems/be7f227b-ca3d-5551-a266-c115f126dd19
-- title:
--   Adelic Character Orthogonal Is Rational Statement
-- statement:
--   Definitions and structural lemmas for Adelic Character Orthogonal Is Rational Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicCharacterOrthogonalIsRationalStatement.lean

import Mathlib
import Definitions.hex_43.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterOrthogonalIsRational
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Matrix


