-- Prove2me | Definitions.hex_3c.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdeleHaarProductDecompositionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdeleHaarProductDecompositionStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:31:27.768963+00:00
-- url     : https://prove2.me/theorems/3c6d08d3-f7af-563e-b8a9-f6ddfa04f2f7
-- title:
--   Adele Haar Product Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Adele Haar Product Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdeleHaarProductDecompositionStatement.lean

import Mathlib
import Definitions.hex_01.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdeleHaarProductDecomposition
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


