-- Prove2me | Definitions.hex_64.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanFourierApproximateIdentityStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanFourierApproximateIdentityStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:03.321059+00:00
-- url     : https://prove2.me/theorems/64047348-ff7d-589c-8359-d1674ef0ea3a
-- title:
--   Archimedean Fourier Approximate Identity Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Fourier Approximate Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanFourierApproximateIdentityStatement.lean

import Mathlib
import Definitions.hex_cb.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanFourierApproximateIdentity
import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
open scoped TensorProduct ENNReal NNReal


