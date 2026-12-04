-- Prove2me | Definitions.hex_76.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CapelliPolynomialPermutationMatchStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CapelliPolynomialPermutationMatchStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:51:56.775099+00:00
-- url     : https://prove2.me/theorems/76de93bf-c288-5a2e-bb6b-c44eaaf6a24b
-- title:
--   Capelli Polynomial Permutation Match Statement
-- statement:
--   Definitions and structural lemmas for Capelli Polynomial Permutation Match Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CapelliPolynomialPermutationMatchStatement.lean

import Mathlib
import Definitions.hex_13.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CapelliPolynomialPermutationMatch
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


