-- Prove2me | Definitions.hex_c4.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteTypeAlgebraCommonEigencharacter
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteTypeAlgebraCommonEigencharacter
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:17:01.262504+00:00
-- url     : https://prove2.me/theorems/c460564b-c292-5adb-9f69-abd9ae9a018f
-- title:
--   Finite Type Algebra Common Eigencharacter
-- statement:
--   Definitions and structural lemmas for Finite Type Algebra Common Eigencharacter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteTypeAlgebraCommonEigencharacter.lean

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
namespace GlobalTheory.CompanionTheory.RgCOBlock
end GlobalTheory.CompanionTheory.RgCOBlock


