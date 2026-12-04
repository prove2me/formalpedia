-- Prove2me | Definitions.hex_a6.hex_84.Def_Formalism_LocalToGlobal_Columns_GoodXgTie
-- name    : Formalism_LocalToGlobal_Columns_GoodXgTie
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:12:25.622373+00:00
-- url     : https://prove2.me/theorems/a684f814-4104-5a88-af10-9655758dcf4c
-- title:
--   Good Xg Tie
-- statement:
--   Definitions and structural lemmas for Good Xg Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GoodXgTie.lean

import Mathlib
import Definitions.hex_47.hex_a5.Def_Formalism_LocalToGlobal_Columns_GoodXg
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV
section Comparison₂
variable {X : Fields} (Pr : Primes X) {m : ℕ} (Ch : Chars X Pr m) (r : ℕ) [∀ i, Fact (Pr.g i).Prime]
  (σ : X.K →+* ℂ) (teich : ∀ i : Fin 2, Formalism.CyclotomicNorms.Fbar (Pr.g i) →* ℂ) (ζ : ∀ i : Fin 2, ℕ → Formalism.CyclotomicNorms.Fbar (Pr.g i))
def XgGreenOk : Prop :=
  ∀ i : Fin 2, (∀ x y : Formalism.CyclotomicNorms.Fbar (Pr.g i), x ≠ 0 → y ≠ 0 → teich i x = teich i y → x = y) ∧
    Formalism.L2.NT.IsGenSys (ζ i)
def gxGoodIrrC : Set (G0 X.E Pr.vGs r → ℂ) :=
  {χc | Formalism.L2.NT.IsIrrChar χc ∧ gxGood Pr Ch r σ teich ζ χc}
def XgCTie : Prop :=
  (∃ z : X.K, IsPrimitiveRoot z (Fintype.card (G0 X.E Pr.vGs r))) →
    (((XgC Pr Ch r σ teich ζ).image fun χ x => σ (χ x) : Finset (G0 X.E Pr.vGs r → ℂ)) : Set (G0 X.E Pr.vGs r → ℂ)) =
      gxGoodIrrC Pr Ch r σ teich ζ
def XgNonempty : Prop := Pr.Ok → Ch.Ok → XgGreenOk Pr teich ζ → (∀ i, 3 ≤ Pr.g i) → 9 ≤ r → 2 ≤ X.f →
  (∃ z : X.K, IsPrimitiveRoot z (Fintype.card (G0 X.E Pr.vGs r))) → (XgC Pr Ch r σ teich ζ).Nonempty
end Comparison₂
end Formalism.L2.Col


