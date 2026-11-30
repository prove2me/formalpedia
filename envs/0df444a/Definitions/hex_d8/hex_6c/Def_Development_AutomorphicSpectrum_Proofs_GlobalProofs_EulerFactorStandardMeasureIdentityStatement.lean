-- Prove2me | Definitions.hex_d8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentityStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentityStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:45:18.682927+00:00
-- url     : https://prove2.me/theorems/d86cd101-878e-5554-a619-aa9652a9e719
-- title:
--   Euler Factor Standard Measure Identity Statement
-- statement:
--   Definitions and structural lemmas for Euler Factor Standard Measure Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EulerFactorStandardMeasureIdentityStatement.lean

import Mathlib
import Definitions.hex_a1.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentity
import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal


