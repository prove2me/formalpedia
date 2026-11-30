-- Prove2me | Definitions.hex_27.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_Ser
-- name    : Development_AbelianVarietyTheory_Definitions_Degenerations_Ser
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:30:26.102921+00:00
-- url     : https://prove2.me/theorems/27a8dce6-6fd3-59e6-8787-3ce2349e1dee
-- title:
--   Ser
-- statement:
--   Definitions and structural lemmas for Ser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/Ser.lean

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ZH
abbrev kb (p : ℕ) [Fact p.Prime] : Type := IsLocalRing.ResidueField (OO p)
abbrev rPt (p : ℕ) [Fact p.Prime] : Sp (kb p) ⟶ Sp (OO p) := spMap (IsLocalRing.residue (OO p))
def Ser {X : Type} [AddCommGroup X] (q : QuadraticMap ℤ X ℝ) (N : ℕ) {J : Type} (cls : J → X) {C : Type} [NormedField C]
    (w : J → C) (ν : X →+ ℝ) : Prop :=
  ∃ (t : X → J → C) (κ : ℝ), 0 < κ ∧ (∀ i, HasSum (fun α => t α i) (w i)) ∧
    (∀ α i, t α i ≠ 0 → ∃ m, α = cls i + N • m) ∧
    ∀ α, (∀ i, ‖t α i‖ ≤ κ * Real.exp (-((q α - q (cls i)) / N + ν α))) ∧
      ∃ i, ‖t α i‖ = κ * Real.exp (-((q α - q (cls i)) / N + ν α))
attribute [local instance] SplitExt.free SplitExt.finite
structure Mod (p : ℕ) [Fact p.Prime] {V : Type} [CommRing V] (j : V →+* OO p) (G : Over (Sp V)) [GrpObj G]
    (g N : ℕ) {X : Type} [AddCommGroup X] (q : QuadraticMap ℤ X ℝ) (H : LB G.left) {J : Type} [Fintype J]
    (σ : J → H.Sec) (cls : J → X) where
  isLB : H.IsLB
  smooth : SmoothOfRelativeDimension g G.hom
  Φ : FibPre (kb p)
  r : Φ.G.left ⟶ G.left
  cart : IsGrpPullback Φ.G G (rPt p ≫ spMap j) r
  xe : Φ.E.X ≃+ X
  F : J → (Φ.H 1).Sec
  good : Φ.Good N (q.comp xe.toIntLinearEquiv.toLinearMap) (fun i => xe.symm (cls i)) F
  pol : Φ.Pol N
  dim : pol.PB.g + Module.finrank ℤ Φ.E.X = g
  red : ∀ (x : Φ.Pt) (v : J → kb p), Crd (Φ.H 1) F x.left v → Crd H σ (x.left ≫ r) v
  ser : ∀ a : Sp (PadicAlgCl p) ⟶ G.left, a ≫ G.hom = gPt p ≫ spMap j → ∀ w, Crd H σ a w →
    ∃ ν : X →+ ℝ, Ser q N cls w ν ∧ ((∃ m, ∀ α, ν α = QuadraticMap.polar q m α) →
      ∃ c : Sp (OO p) ⟶ G.left, c ≫ G.hom = spMap j ∧ gPt p ≫ c = a)
end GlobalTheory.ZH
end


