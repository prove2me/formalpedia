-- Prove2me | Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:39:16.098876+00:00
-- url     : https://prove2.me/theorems/444c99ac-35ce-4f10-9a4b-d70c990439c6
-- title:
--   PBw Decomp
-- statement:
--   Definitions and structural lemmas for PBw Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
def bwD_Int {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) : Prop := ∀ a b, M a b ∈ O
def bwD_Loc : Prop :=
  ∀ (r : ℕ) (s : Finset (Fin r)) (c m : Fin r → ℂ), (∀ i, c i ∈ O) → (∀ i, m i ∈ O) → ∑ i ∈ s, c i * m i = 1 →
    ∃ i ∈ s, ∃ y ∈ O, m i * y = 1
variable {O} {r : ℕ}
end Gen
section Spec
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
def BwLcInt : Prop :=
  ∀ i (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i), clsCrd D u i hi c ≤ Ld D u i hi c
end Spec
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases


