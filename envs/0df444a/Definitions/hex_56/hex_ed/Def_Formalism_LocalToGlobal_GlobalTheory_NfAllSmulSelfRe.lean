-- Prove2me | Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
-- name    : Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:52:53.428165+00:00
-- url     : https://prove2.me/theorems/56ed5fbd-f548-5a3c-acd7-4cbc89710d4c
-- title:
--   Nf All Smul Self Re
-- statement:
--   Definitions and structural lemmas for Nf All Smul Self Re, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean

import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions
section Map
variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {n : ℕ}
end Map
section Fock
variable {ι : Type} [Fintype ι] {n : ℕ}
end Fock
section Polar
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
def defect (φ : E →+* ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) (G : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) : ℂ :=
  star (Y *ᵥ fun i => φ (x i)) ⬝ᵥ (Y *ᵥ fun i => φ (y i)) - φ (star x ⬝ᵥ (G *ᵥ y))
variable (φ : E →+* ℂ) (hφ : ∀ a, φ (star a) = starRingEnd ℂ (φ a)) (Y : Matrix (Fin n) (Fin n) ℂ) (G : Matrix (Fin n) (Fin n) E)
end Polar
end Formalism.L2.GlobalTheoryTheory.ColValS


