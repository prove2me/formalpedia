-- Prove2me | Definitions.hex_1e.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericHasGenericIrreducibleSubquotient
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericHasGenericIrreducibleSubquotient
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T06:33:49.909236+00:00
-- url     : https://prove2.me/theorems/1e00133a-746a-5a72-bff4-615cef7b8a03
-- title:
--   Generic Has Generic Irreducible Subquotient
-- statement:
--   Definitions and structural lemmas for Generic Has Generic Irreducible Subquotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericHasGenericIrreducibleSubquotient.lean

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.GenExists
section General
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
end General
end GlobalTheory.CompanionTheory.GenExists
end


