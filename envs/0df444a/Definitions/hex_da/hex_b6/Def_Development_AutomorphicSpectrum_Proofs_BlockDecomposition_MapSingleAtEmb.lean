-- Prove2me | Definitions.hex_da.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapSingleAtEmb
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapSingleAtEmb
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:26:42.454132+00:00
-- url     : https://prove2.me/theorems/dab677c8-e65e-57c1-a705-01a69f4c38a0
-- title:
--   Map Single At Emb
-- statement:
--   Definitions and structural lemmas for Map Single At Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapSingleAtEmb.lean

import Mathlib
import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL PositivityTheory.Rg.Cz
open scoped Classical
namespace GlobalTheory.CompanionTheory.FrameCasimir
end GlobalTheory.CompanionTheory.FrameCasimir


