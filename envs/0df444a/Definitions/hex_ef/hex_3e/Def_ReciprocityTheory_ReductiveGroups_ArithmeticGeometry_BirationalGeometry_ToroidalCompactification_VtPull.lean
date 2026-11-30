-- Prove2me | Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:11:32.963363+00:00
-- url     : https://prove2.me/theorems/ef3e748d-47ec-4939-9dda-9b72e3b33868
-- title:
--   Vt Pull
-- statement:
--   Definitions and structural lemmas for Vt Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtPull.lean

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
section Germ
variable {X Y Y' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
end Germ
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
section Nat
variable {T T' : Over S} (σ : T' ⟶ T)
end Nat
def PullRel (L : LB A.left) (a : ℤ) {T T' : Over S} (h : T' ⊗ A ⟶ T ⊗ A) (s : LB.Sec (LPow A L a T))
    (s' : LB.Sec (LPow A L a T')) : Prop :=
  ∀ {Z : Scheme.{0}} (r : Z ⟶ (T' ⊗ A).left) (z : Z) (j : Fin 1 → L.ι), r z ∈ (LPow A L a T').U j →
    gs r z ((LPow A L a T').U j) (s'.f j) = gs (r ≫ h.left) z ((LPow A L a T).U j) (s.f j)
section Theta
variable {L : LB A.left} {k : ℤ}
end Theta
variable [IsCommMonObj A]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor


