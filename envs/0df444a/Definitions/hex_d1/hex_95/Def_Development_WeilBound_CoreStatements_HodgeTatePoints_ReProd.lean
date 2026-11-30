-- Prove2me | Definitions.hex_d1.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:16:21.518789+00:00
-- url     : https://prove2.me/theorems/d195bb2f-bf08-4649-b15d-3ea273bf0eb9
-- title:
--   Re Prod
-- statement:
--   Definitions and structural lemmas for Re Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReProd.lean

import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix Kronecker
namespace PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
def tn {X Y : Type} (M : Submodule R (X → C)) (M' : Submodule R (Y → C)) :
    Submodule R (X × Y → C) :=
  Submodule.span R {F | ∃ g ∈ M, ∃ h ∈ M', F = fun z => g z.1 * h z.2}
theorem mem_tn {X Y : Type} {M : Submodule R (X → C)} {M' : Submodule R (Y → C)} {g : X → C}
    {h : Y → C} (hg : g ∈ M) (hh : h ∈ M') : (fun z : X × Y => g z.1 * h z.2) ∈ tn M M' :=
  Submodule.subset_span ⟨g, hg, h, hh, rfl⟩
def bil {X Y Z : Type} (a : Z → X) (b : Z → Y) : (X → C) →ₗ[R] (Y → C) →ₗ[R] (Z → C) :=
  (LinearMap.mul R (Z → C)).compl₁₂ (LinearMap.funLeft R C a) (LinearMap.funLeft R C b)
theorem bil_span {X Y Z : Type} (a : Z → X) (b : Z → Y) {s : Set (X → C)} {t : Set (Y → C)}
    {P : Submodule R (Z → C)} (H : ∀ g ∈ s, ∀ h ∈ t, (fun z => g (a z) * h (b z)) ∈ P)
    {g : X → C} {h : Y → C} (hg : g ∈ Submodule.span R s) (hh : h ∈ Submodule.span R t) :
    (fun z => g (a z) * h (b z)) ∈ P := by
  have h1 : Submodule.map₂ (bil (R := R) (C := C) a b) (Submodule.span R s) (Submodule.span R t)
      ≤ P := by
    rw [Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨g, hg, h, hh, rfl⟩
    exact H g hg h hh
  exact h1 (Submodule.apply_mem_map₂ _ hg hh)
theorem tn_cols {X Y : Type} (B : Matrix X X C) (B' : Matrix Y Y C) :
    tn (Submodule.span R (Set.range fun j x => B x j))
      (Submodule.span R (Set.range fun j x => B' x j)) =
    Submodule.span R (Set.range fun j x => (B ⊗ₖ B') x j) := by
  apply le_antisymm
  · rw [tn, Submodule.span_le]
    rintro _ ⟨g, hg, h, hh, rfl⟩
    refine bil_span Prod.fst Prod.snd ?_ hg hh
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact mem_tn (g := fun x => B x i) (h := fun x => B' x j) (Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.subset_span ⟨j, rfl⟩)
variable {N₁ : Type} [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁]
  {N₂ : Type} [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂]
def hopfProd (A₁ : HopfOrder (C := C) R N₁) (A₂ : HopfOrder (C := C) R N₂) :
    HopfOrder (C := C) R (N₁ × N₂) :=
  HopfOrder.ofSpan {F | ∃ g ∈ A₁.carrier, ∃ h ∈ A₂.carrier, F = fun z => g z.1 * h z.2}
    (by
      obtain ⟨B, hB, h⟩ := A₁.lat
      obtain ⟨B', hB', h'⟩ := A₂.lat
      refine ⟨B ⊗ₖ B', ?_, ?_⟩
      · rw [Matrix.det_kronecker]; exact (hB.pow _).mul (hB'.pow _)
      · rw [← tn_cols, ← h, ← h']; rfl)
    (by
      rintro _ ⟨g, hg, h, hh, rfl⟩ z
      obtain ⟨r, hr⟩ := A₁.le_int hg z.1
      obtain ⟨s, hs⟩ := A₂.le_int hh z.2
      exact ⟨r * s, by rw [map_mul, hr, hs]⟩)
    (Submodule.subset_span ⟨1, A₁.one_mem, 1, A₂.one_mem, by funext z; simp⟩)
    (by
      rintro _ ⟨g, hg, h, hh, rfl⟩ _ ⟨g', hg', h', hh', rfl⟩
      refine Submodule.subset_span ⟨_, A₁.mul_mem _ _ hg hg', _, A₂.mul_mem _ _ hh hh', ?_⟩
      funext z
      simp only [Pi.mul_apply]; ring)
    (by
      rintro _ ⟨g, hg, h, hh, rfl⟩
      refine bil_span (fun z : (N₁ × N₂) × (N₁ × N₂) => (z.1.1, z.2.1))
        (fun z : (N₁ × N₂) × (N₁ × N₂) => (z.1.2, z.2.2)) ?_ (A₁.comul g hg) (A₂.comul h hh)
      rintro _ ⟨u, hu, u', hu', rfl⟩ _ ⟨w, hw, w', hw', rfl⟩
      refine Submodule.subset_span ⟨_, mem_tn hu hw, _, mem_tn hu' hw', ?_⟩
      funext z
      ring)
    (by
      rintro _ ⟨g, hg, h, hh, rfl⟩
      exact mem_tn (A₁.antipode g hg) (A₂.antipode h hh))
end PositivityTheory.HtPt.Re


