-- Prove2me | Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumPairsAboveEqAffineHyperplane
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumPairsAboveEqAffineHyperplane
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T19:11:39.913151+00:00
-- url     : https://prove2.me/theorems/23f5a10c-bc5c-5ab1-a520-907a8d92471c
-- title:
--   Finsum Pairs Above Eq Affine Hyperplane
-- statement:
--   Definitions and structural lemmas for Finsum Pairs Above Eq Affine Hyperplane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumPairsAboveEqAffineHyperplane.lean

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
namespace GlobalTheory.LevelHecke.AboveSum
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
end GlobalTheory.LevelHecke.AboveSum


