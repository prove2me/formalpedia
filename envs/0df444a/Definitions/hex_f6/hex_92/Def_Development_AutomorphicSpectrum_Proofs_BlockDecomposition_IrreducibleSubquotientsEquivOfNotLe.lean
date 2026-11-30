-- Prove2me | Definitions.hex_f6.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientsEquivOfNotLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientsEquivOfNotLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T06:33:51.188411+00:00
-- url     : https://prove2.me/theorems/f6927fd0-f329-5407-b27d-4cc9a892a111
-- title:
--   Irreducible Subquotients Equiv Of Not Le
-- statement:
--   Definitions and structural lemmas for Irreducible Subquotients Equiv Of Not Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSubquotientsEquivOfNotLe.lean

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.GenCore
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
end GlobalTheory.CompanionTheory.GenCore


