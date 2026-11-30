-- Prove2me | Definitions.hex_1a.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_ToBorel
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_ToBorel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T17:42:17.029757+00:00
-- url     : https://prove2.me/theorems/1a68b57d-f775-57c3-99cc-1ccc4c2bbecf
-- title:
--   To Borel
-- statement:
--   Definitions and structural lemmas for To Borel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/ToBorel.lean

import Mathlib
import Definitions.hex_21.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_TracePow
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.Gal.LocD
section
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}
def dg (E : Type) [Field E] (n : ℕ) : borel E (Fin n) →* (Fin n → Eˣ) :=
  (leviTorus E (Fin n)).symm.toMonoidHom.comp (leviProj E (points (Fin n)))
def dl (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) :
    borel E (Fin n) →* ℂˣ :=
  (deltaHalf E (fun _ : Fin n => Unit)).comp (leviProj E (points (Fin n)))
end
end UpperTheory.Gal.LocD
end


