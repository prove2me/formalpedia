-- Prove2me | Definitions.hex_96.hex_6b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RedShDefs
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_RedShDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:29:58.494134+00:00
-- url     : https://prove2.me/theorems/966b8c52-27df-5fe0-ae0e-7b18d40ee734
-- title:
--   Red Sh Defs
-- statement:
--   Definitions and structural lemmas for Red Sh Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RedShDefs.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace UpperTheory.RedSh
def Conn {R : Type} [CommRing R] {E E' : Spc} (f : E ⟶ E') (F : Shv R) (m : ℤ) : Prop :=
  (∀ n, n < m → Function.Bijective (pull R f F n)) ∧ Function.Injective (pull R f F m)
def idemIdeal {B : Type} [CommRing B] (P : Ideal B) : Ideal B :=
  Ideal.span {e | IsIdempotentElem e ∧ e ∈ P}
def GoodRing (B : Type) [CommRing B] : Prop :=
  ∀ P : Ideal B, P.IsPrime →
    ∃ (_ : IsDomain (B ⧸ idemIdeal P)) (_ : IsLocalRing (B ⧸ idemIdeal P)), AIC (B ⧸ idemIdeal P)
def IntSH (q : ℕ) (R : Type) [CommRing R] : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra A R), SH A ∧ IsUnit (q : A) ∧ Algebra.IsIntegral A R
end UpperTheory.RedSh


