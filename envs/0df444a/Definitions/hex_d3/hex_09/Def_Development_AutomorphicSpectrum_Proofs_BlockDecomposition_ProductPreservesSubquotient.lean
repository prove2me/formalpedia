-- Prove2me | Definitions.hex_d3.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductPreservesSubquotient
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductPreservesSubquotient
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:56:53.427796+00:00
-- url     : https://prove2.me/theorems/d309e12f-0192-5517-bbad-48e8ca865d49
-- title:
--   Product Preserves Subquotient
-- statement:
--   Definitions and structural lemmas for Product Preserves Subquotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductPreservesSubquotient.lean

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PiExteriorTensorIsSubquotientOfForall
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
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
namespace GlobalTheory.CompanionTheory.GenMulti
end GlobalTheory.CompanionTheory.GenMulti


