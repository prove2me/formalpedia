-- Prove2me | Definitions.hex_2a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1UnramifiedOutside
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1UnramifiedOutside
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:39:30.18517+00:00
-- url     : https://prove2.me/theorems/2a015be1-ddab-5029-8632-03184241aa22
-- title:
--   Finite H1 Unramified Outside
-- statement:
--   Definitions and structural lemmas for Finite H1 Unramified Outside, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteH1UnramifiedOutside.lean

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_03.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermiteFinitelyManyUnramifiedExtensionsStatement
import Definitions.hex_85.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FinitelyManyOpenSubgroupsBoundedIndexStatement
import Definitions.hex_6e.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteContinuousCrossedHomomorphismsStatement
import Definitions.hex_73.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHomsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
namespace GlobalTheory.CompanionTheory.GSFin
end GlobalTheory.CompanionTheory.GSFin


