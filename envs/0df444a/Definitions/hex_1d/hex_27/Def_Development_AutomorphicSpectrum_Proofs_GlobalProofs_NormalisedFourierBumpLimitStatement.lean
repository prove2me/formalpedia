-- Prove2me | Definitions.hex_1d.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NormalisedFourierBumpLimitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_NormalisedFourierBumpLimitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:11.077341+00:00
-- url     : https://prove2.me/theorems/1d275944-97e4-5676-845a-c715f14351da
-- title:
--   Normalised Fourier Bump Limit Statement
-- statement:
--   Definitions and structural lemmas for Normalised Fourier Bump Limit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NormalisedFourierBumpLimitStatement.lean

import Mathlib
import Definitions.hex_f6.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NormalisedFourierBumpLimit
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


