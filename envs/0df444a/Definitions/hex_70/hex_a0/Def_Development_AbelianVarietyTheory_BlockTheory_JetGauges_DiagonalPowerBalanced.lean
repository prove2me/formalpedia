-- Prove2me | Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_DiagonalPowerBalanced
-- name    : Development_AbelianVarietyTheory_BlockTheory_JetGauges_DiagonalPowerBalanced
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T09:00:49.284256+00:00
-- url     : https://prove2.me/theorems/70a0bbbc-7b0a-4bf0-92fb-39d200f5cc29
-- title:
--   Diagonal Power Balanced
-- statement:
--   Definitions and structural lemmas for Diagonal Power Balanced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/DiagonalPowerBalanced.lean

import Mathlib
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
section Defs
variable {R : Type} [CommRing R] [IsDomain R]
def CLinear (D : DegPre R) (f : D.P.A ⟶ D.P.A) (a : D.X → D.X) : Prop :=
  ∀ y : D.X, D.c (a y) = D.c y ≫ f
def DiagOnB {D' D : DegPre R} {n : ℕ} (p : IsPowDeg D' D n) (F : D'.P.A ⟶ D'.P.A)
    (f : D.P.A ⟶ D.P.A) : Prop :=
  ∀ i : Fin n, F ≫ p.pw.pr i = p.pw.pr i ≫ f
def DiagOnX {D' D : DegPre R} {n : ℕ} (p : IsPowDeg D' D n) (A : D'.X → D'.X)
    (a : D.X → D.X) : Prop :=
  ∀ (x : D'.X) (i : Fin n), p.xe (A x) i = a (p.xe x i)
def diagB {D' D : DegPre R} {n : ℕ} (p : IsPowDeg D' D n) (f : D.P.A ⟶ D.P.A) :
    D'.P.A ⟶ D'.P.A :=
  p.pw.lim.lift (Fan.mk D'.P.A (fun i => p.pw.pr i ≫ f))
def diagX {D' D : DegPre R} {n : ℕ} (p : IsPowDeg D' D n) (a : D.X → D.X) : D'.X → D'.X :=
  fun x => p.xe.symm (fun i => a (p.xe x i))
end Defs
def PowTauBalanced : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (D D' : DegPre R) (n : ℕ) (p : IsPowDeg D' D n)
    (f g : D.P.A ⟶ D.P.A) (a a' : D.X → D.X)
    (F G : D'.P.A ⟶ D'.P.A) (A A' : D'.X → D'.X),
    DiagOnB p F f → DiagOnB p G g → DiagOnX p A a → DiagOnX p A' a' →
    CLinear D f a → CLinear D g a' →
    D.TauBal f g a a' → D'.TauBal F G A A'
def PowTauBalancedAct : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D D' : DegData R I) (n : ℕ)
    (p : IsPowDeg D'.toPre D.toPre n) (O : Type) [Ring O] [StarRing O] [Module O D.toPre.X]
    (act : DegData.OAct O D) (a : O),
    D'.toPre.TauBal (diagB p (act.onB.act a)) (diagB p (act.onB.act (star a)))
      (diagX p (fun y => a • y)) (diagX p (fun y => star a • y))
example {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) : CLinear D (𝟙 _) id :=
  fun _ => (Category.comp_id _).symm
end GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced


