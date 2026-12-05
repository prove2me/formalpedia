-- Prove2me | Definitions.hex_7a.hex_ed.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartFreeReduction
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartFreeReduction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:05.474546+00:00
-- url     : https://prove2.me/theorems/7aed0f34-b0bb-5078-9af5-c1f173bf93e1
-- title:
--   Reduction modulo n of a free abelian group is the free Z/n-module
-- statement:
--   For a set $I$ and $n\in\mathbb N$, let `source` be the free abelian group $\mathbb Z^{(I)}$, `target` $=(\mathbb Z/n)^{(I)}$ and `quotient` the cokernel of multiplication by $n$ on the source. `reduction` maps a basis element to the corresponding basis element; it kills $n$ and induces `forward`: quotient $\to$ target, with inverse `inverse`; `iso` is the resulting isomorphism $\mathbb Z^{(I)}/n\cong(\mathbb Z/n)^{(I)}$ of abelian groups.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.Flat.Basic
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reduction modulo n of a free abelian group is the free Z/n-module -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace WeilConjectures.CurveTrace.ResolutionChart.FreeReduction

variable (I : Type 1) (n : ℕ)

/-- The free abelian group on `I`. -/
abbrev source : Ab.{1} := AddCommGrpCat.free.obj I
/-- The free `ℤ/n`-module on `I`, as an abelian group. -/
abbrev target : Ab.{1} := AddCommGrpCat.of (I →₀ ZMod n)
/-- The cokernel of multiplication by `n` on the free abelian group. -/
abbrev quotient : Ab.{1} := cokernel (n • 𝟙 (source I))

/-- Reduction modulo `n` of the free abelian group. -/
def reduction : source I ⟶ target I n :=
  AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun i => Finsupp.single i (1 : ZMod n)))

theorem target_killed : n • 𝟙 (target I n) = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change n • x = 0
  ext i
  change n • x i = 0
  simp [nsmul_eq_mul]

theorem reduction_condition : (n • 𝟙 (source I)) ≫ reduction I n = 0 := by
  calc
    _ = reduction I n ≫ (n • 𝟙 (target I n)) := by simp
    _ = 0 := by rw [target_killed, comp_zero]

theorem quotient_killed : n • 𝟙 (quotient I n) = 0 := by
  change n • 𝟙 (cokernel (n • 𝟙 (source I))) = 0
  apply (cancel_epi (cokernel.π (n • 𝟙 (source I)))).1
  simpa only [Preadditive.comp_nsmul, Category.comp_id, comp_zero,
    Preadditive.nsmul_comp, Category.id_comp] using (cokernel.condition (n • 𝟙 (source I)))

/-- The map from the quotient by `n` to the free `ℤ/n`-module. -/
def forward : quotient I n ⟶ target I n :=
  cokernel.desc _ (reduction I n) (reduction_condition I n)

@[simp] theorem projection_forward :
    cokernel.π (n • 𝟙 (source I)) ≫ forward I n = reduction I n := cokernel.π_desc _ _ _

/-- The inverse map, from the free `ℤ/n`-module to the quotient by `n`. -/
def inverse : target I n ⟶ quotient I n := by
  letI := TorsionActions.coefficientModule n (quotient I n) (quotient_killed I n)
  exact AddCommGrpCat.ofHom (Finsupp.linearCombination (ZMod n)
    (fun i => (cokernel.π (n • 𝟙 (source I))).hom (FreeAbelianGroup.of i))).toAddMonoidHom

@[simp] theorem inverse_single (i : I) :
    (inverse I n).hom (Finsupp.single i 1) =
      (cokernel.π (n • 𝟙 (source I))).hom (FreeAbelianGroup.of i) := by
  simp [inverse]

@[simp] theorem forward_projection (i : I) :
    (forward I n).hom ((cokernel.π (n • 𝟙 (source I))).hom (FreeAbelianGroup.of i)) =
      Finsupp.single i 1 := by
  have h := congrArg (fun f : source I ⟶ target I n => f.hom (FreeAbelianGroup.of i))
    (projection_forward I n)
  change (forward I n).hom ((cokernel.π (n • 𝟙 (source I))).hom (FreeAbelianGroup.of i)) =
    FreeAbelianGroup.lift (fun i => Finsupp.single i (1 : ZMod n)) (FreeAbelianGroup.of i) at h
  rw [FreeAbelianGroup.lift_apply_of] at h
  exact h

/-- `ℤ^(I)/n ≅ (ℤ/n)^(I)`. -/
def iso : quotient I n ≅ target I n where
  hom := forward I n
  inv := inverse I n
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (n • 𝟙 (source I)))).1
    rw [← Category.assoc, projection_forward]
    ext1
    apply FreeAbelianGroup.lift_ext
    intro i
    change (inverse I n).hom ((reduction I n).hom (FreeAbelianGroup.of i)) =
      (cokernel.π (n • 𝟙 (source I))).hom (FreeAbelianGroup.of i)
    change (inverse I n).hom
      (FreeAbelianGroup.lift (fun i => Finsupp.single i (1 : ZMod n)) (FreeAbelianGroup.of i)) = _
    rw [FreeAbelianGroup.lift_apply_of]
    exact inverse_single I n i
  inv_hom_id := by
    ext1
    apply Finsupp.addHom_ext
    intro i r
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
    have hs : Finsupp.single i (k : ZMod n) = k • Finsupp.single i (1 : ZMod n) := by
      ext j
      by_cases h : i = j
      · subst j; simp [zsmul_eq_mul]
      · simp [Ne.symm h]
    rw [hs, map_zsmul, map_zsmul]
    congr 1
    change (forward I n).hom ((inverse I n).hom (Finsupp.single i 1)) = Finsupp.single i 1
    rw [inverse_single, forward_projection]

end WeilConjectures.CurveTrace.ResolutionChart.FreeReduction


