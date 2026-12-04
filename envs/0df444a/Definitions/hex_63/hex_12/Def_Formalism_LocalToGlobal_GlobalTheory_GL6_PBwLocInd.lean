-- Prove2me | Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:36:09.579091+00:00
-- url     : https://prove2.me/theorems/6312ed93-e855-5a7c-9d7f-bc85d4c65887
-- title:
--   PBw Loc Ind
-- statement:
--   Definitions and structural lemmas for PBw Loc Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocInd.lean

import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Classical
open scoped Matrix
variable (D : D7)
def BwGLStab (w : D.what₂.places.Pl) : Prop :=
  ∀ (n : ℕ) (ν : DomWeight n) (s : ℤ) (M M' : Matrix (Fin n) (Fin n) ℂ), M * M' = 1 →
    (∀ a b, M a b ∈ bwA_Ow D w) → (∀ a b, M' a b ∈ bwA_Ow D w) →
    ∀ g ∈ delSq ℤ n ν, M.det ^ s • Formalism.GradedWeylDivisibility.rowAct ℂ M (MvPolynomial.map (Int.castRingHom ℂ) g) ∈
      bwA_span (bwA_Ow D w) le_rfl ν.natW
variable (u : D.what₂.Word)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases


