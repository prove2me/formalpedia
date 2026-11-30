-- Prove2me | Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T10:25:08.97657+00:00
-- url     : https://prove2.me/theorems/3484bd86-3c5b-4b33-a1c9-9b227b772578
-- title:
--   PBw Loc Elim
-- statement:
--   Definitions and structural lemmas for PBw Loc Elim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
section Gen
variable (O : Subring ℂ)
def bwE_Int {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) : Prop := ∀ a b, M a b ∈ O
def bwE_Loc : Prop :=
  ∀ (r : ℕ) (s : Finset (Fin r)) (c m : Fin r → ℂ), (∀ i, c i ∈ O) → (∀ i, m i ∈ O) → ∑ i ∈ s, c i * m i = 1 →
    ∃ i ∈ s, ∃ y ∈ O, m i * y = 1
variable {O} {r : ℕ}
end Gen
section Spec
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
end Spec
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases


