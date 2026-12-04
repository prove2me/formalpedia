-- Prove2me | Definitions.hex_ca.hex_dd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LevelWeightSumBoundStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LevelWeightSumBoundStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:09:15.169222+00:00
-- url     : https://prove2.me/theorems/cadd3cd5-c6cd-5cab-ae79-dbd69a20e7a3
-- title:
--   Level Weight Sum Bound Statement
-- statement:
--   Definitions and structural lemmas for Level Weight Sum Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LevelWeightSumBoundStatement.lean

import Mathlib
import Definitions.hex_24.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LevelWeightSumBound
import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock


