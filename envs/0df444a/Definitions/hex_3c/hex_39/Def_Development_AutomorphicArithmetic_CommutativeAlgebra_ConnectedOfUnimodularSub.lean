-- Prove2me | Definitions.hex_3c.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectedOfUnimodularSub
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectedOfUnimodularSub
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:27:22.865917+00:00
-- url     : https://prove2.me/theorems/3c39f530-7272-5894-a1d6-38358ea8e718
-- title:
--   Connected Of Unimodular Sub
-- statement:
--   Definitions and structural lemmas for Connected Of Unimodular Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ConnectedOfUnimodularSub.lean

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory
def sieveOf {T : Scheme.{0}} {N : ℕ} (v : Fin N → Γ(T, ⊤)) : Sieve T where
  arrows V k := ∃ j, IsUnit (k.appTop.hom (v j))
  downward_closed := by
    rintro Y Z f ⟨j, hj⟩ g
    refine ⟨j, ?_⟩
    have h := hj.map g.appTop.hom
    rw [Scheme.Hom.comp_appTop]
    exact h
variable (D : Type) [CommRing D] (d : ℕ)
abbrev Sm (X : RF) (p : ℕ) (T : Scheme.{0}) : Type :=
  {x : Fin (p + 1) → X.obj Γ(T, ⊤) // ∀ i j, X.rel (x i) (x j)}
end UpperTheory


