-- Prove2me | Definitions.hex_bf.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHom
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:25.226843+00:00
-- url     : https://prove2.me/theorems/bf1c50a2-f010-4862-a0ed-22a1f9606f76
-- title:
--   Gl Free Algebra To Special Linear Emb Injective Hom
-- statement:
--   Definitions and structural lemmas for Gl Free Algebra To Special Linear Emb Injective Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
namespace GlobalTheory.ClassFin.EmbHom
variable {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A)
end GlobalTheory.ClassFin.EmbHom


