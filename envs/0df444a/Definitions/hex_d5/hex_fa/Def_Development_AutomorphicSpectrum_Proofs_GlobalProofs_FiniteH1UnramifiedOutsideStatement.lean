-- Prove2me | Definitions.hex_d5.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1UnramifiedOutsideStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1UnramifiedOutsideStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:21:54.634045+00:00
-- url     : https://prove2.me/theorems/d5fa01ca-e368-5eb9-8a4d-d0ab80b699f3
-- title:
--   Finite H1 Unramified Outside Statement
-- statement:
--   Definitions and structural lemmas for Finite H1 Unramified Outside Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteH1UnramifiedOutsideStatement.lean

import Mathlib
import Definitions.hex_2a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1UnramifiedOutside
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual


