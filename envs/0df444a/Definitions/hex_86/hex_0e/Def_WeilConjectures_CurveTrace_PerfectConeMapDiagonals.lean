-- Prove2me | Definitions.hex_86.hex_0e.Def_WeilConjectures_CurveTrace_PerfectConeMapDiagonals
-- name    : WeilConjectures_CurveTrace_PerfectConeMapDiagonals
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:40.810353+00:00
-- url     : https://prove2.me/theorems/860e97e2-2d67-5874-b9e6-27b841c46abc
-- title:
--   Maps between mapping cones with prescribed diagonal components
-- statement:
--   For cochain complexes and maps $f:K_1\to L_1$, $g:K_2\to L_2$, `ConeMapDiagonals f g u a b` says that a map $u:\mathrm{Cone}(f)\to\mathrm{Cone}(g)$ has diagonal components $a:K_1\to K_2$ (on the shifted summand) and $b:L_1\to L_2$, as a property of $u$ (the off-diagonal homotopy is not constrained). The property holds for identities and is stable under composition, sums, differences and powers.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Maps between mapping cones with prescribed diagonal components -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]

/-- A map of mapping cones has diagonal components `a` and `b`. -/
structure ConeMapDiagonals {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) (u : mappingCone f ⟶ mappingCone g)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) : Prop where
  fst : ∀ q : ℤ, u.f q ≫ (mappingCone.fst g).1.v q (q + 1) rfl =
    (mappingCone.fst f).1.v q (q + 1) rfl ≫ a.f (q + 1)
  inr : mappingCone.inr f ≫ u = b ≫ mappingCone.inr g

namespace ConeMapDiagonals
variable {K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex C ℤ}
  {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂} {h : K₃ ⟶ L₃}

protected theorem id : ConeMapDiagonals f f (𝟙 _) (𝟙 _) (𝟙 _) where
  fst q := by simp
  inr := by simp

protected theorem comp {u : mappingCone f ⟶ mappingCone g}
    {v : mappingCone g ⟶ mappingCone h}
    {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂} {c : K₂ ⟶ K₃} {d : L₂ ⟶ L₃}
    (hu : ConeMapDiagonals f g u a b) (hv : ConeMapDiagonals g h v c d) :
    ConeMapDiagonals f h (u ≫ v) (a ≫ c) (b ≫ d) where
  fst q := by
    simp only [comp_f, Category.assoc, hv.fst q]
    rw [← Category.assoc, hu.fst q, Category.assoc]
  inr := by rw [← Category.assoc, hu.inr, Category.assoc, hv.inr, Category.assoc]

protected theorem add {u v : mappingCone f ⟶ mappingCone g}
    {a c : K₁ ⟶ K₂} {b d : L₁ ⟶ L₂}
    (hu : ConeMapDiagonals f g u a b) (hv : ConeMapDiagonals f g v c d) :
    ConeMapDiagonals f g (u + v) (a + c) (b + d) where
  fst q := by simp only [add_f_apply, Preadditive.add_comp, Preadditive.comp_add, hu.fst q, hv.fst q]
  inr := by rw [Preadditive.comp_add, hu.inr, hv.inr, Preadditive.add_comp]

protected theorem sub {u v : mappingCone f ⟶ mappingCone g}
    {a c : K₁ ⟶ K₂} {b d : L₁ ⟶ L₂}
    (hu : ConeMapDiagonals f g u a b) (hv : ConeMapDiagonals f g v c d) :
    ConeMapDiagonals f g (u - v) (a - c) (b - d) where
  fst q := by simp only [sub_f_apply, Preadditive.sub_comp, Preadditive.comp_sub, hu.fst q, hv.fst q]
  inr := by rw [Preadditive.comp_sub, hu.inr, hv.inr, Preadditive.sub_comp]

protected theorem pow {u : End (mappingCone f)} {a : End K₁} {b : End L₁}
    (hu : ConeMapDiagonals f f u a b) (r : ℕ) :
    ConeMapDiagonals f f (u ^ r) (a ^ r) (b ^ r) := by
  induction r with
  | zero => exact ConeMapDiagonals.id
  | succ r ih => simpa only [pow_succ, End.mul_def] using hu.comp ih

end ConeMapDiagonals
end WeilConjectures.CurveTrace


