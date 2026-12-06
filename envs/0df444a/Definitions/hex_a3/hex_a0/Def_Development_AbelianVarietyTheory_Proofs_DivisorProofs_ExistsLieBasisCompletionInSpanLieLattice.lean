-- Prove2me | Definitions.hex_a3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieBasisCompletionInSpanLieLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieBasisCompletionInSpanLieLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:52:46.957551+00:00
-- url     : https://prove2.me/theorems/a3a08c0e-7b71-5ecc-b94c-7637b3813c99
-- title:
--   Exists Lie Basis Completion In Span Lie Lattice
-- statement:
--   Definitions and structural lemmas for Exists Lie Basis Completion In Span Lie Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLieBasisCompletionInSpanLieLattice.lean

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_5c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescriptionStatement
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebraStatement
import Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieBasisLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.Frames
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.LieSpan
end GlobalTheory.LieSpan


