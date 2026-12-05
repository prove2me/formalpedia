-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_crossNat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T06:04:40.728507+00:00
-- url     : https://prove2.me/submissions/00589d89-d59d-4b88-be36-3f1fd63993c2

import Mathlib
import Definitions.hex_aa.hex_57.Def_WeilConjectures_Etale_LerayShriekCornerCrossNatDefs
import Theorems.hex_6d.hex_e7.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_crossNat
import Theorems.hex_73.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_app

attribute [local instance] WeilConjectures.Etale.s3nShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_crossNat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram exactPlusSingleNatIso shriekHigherNatIso derivedShriekHigher)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma hp_shift {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] {m n : ℤ} (h : m = n)
    {A B : DerivedCategory.Plus 𝒜} (g : A ⟶ B) :
    (Hp 𝒜 m).map g ≫ eqToHom (by rw [h]) = eqToHom (by rw [h]) ≫ (Hp 𝒜 n).map g := by
  subst h
  simp

private lemma map_nat {𝒜 ℬ 𝒮 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒮] {P Q : 𝒜 ⥤ ℬ} (α : P ⟶ Q)
    (F : ℬ ⥤ 𝒮) {A B : 𝒜} (g : A ⟶ B) :
    (P ⋙ F).map g ≫ F.map (α.app B) = F.map (α.app A) ≫ (Q ⋙ F).map g := by
  simp only [Functor.comp_map, ← Functor.map_comp, α.naturality]

private lemma ladder7 {𝒞 : Type*} [Category* 𝒞] {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : 𝒞}
    (l₁ : a₀ ⟶ a₁) (l₂ : a₁ ⟶ a₂) (l₃ : a₂ ⟶ a₃) (l₄ : a₃ ⟶ a₄) (l₅ : a₄ ⟶ a₅) (l₆ : a₅ ⟶ a₆) (l₇ : a₆ ⟶ a₇)
    (r₁ : b₀ ⟶ b₁) (r₂ : b₁ ⟶ b₂) (r₃ : b₂ ⟶ b₃) (r₄ : b₃ ⟶ b₄) (r₅ : b₄ ⟶ b₅) (r₆ : b₅ ⟶ b₆) (r₇ : b₆ ⟶ b₇)
    (v₀ : a₀ ⟶ b₀) (v₁ : a₁ ⟶ b₁) (v₂ : a₂ ⟶ b₂) (v₃ : a₃ ⟶ b₃) (v₄ : a₄ ⟶ b₄) (v₅ : a₅ ⟶ b₅) (v₆ : a₆ ⟶ b₆)
    (v₇ : a₇ ⟶ b₇)
    (s₁ : v₀ ≫ r₁ = l₁ ≫ v₁) (s₂ : v₁ ≫ r₂ = l₂ ≫ v₂) (s₃ : v₂ ≫ r₃ = l₃ ≫ v₃) (s₄ : v₃ ≫ r₄ = l₄ ≫ v₄)
    (s₅ : v₄ ≫ r₅ = l₅ ≫ v₅) (s₆ : v₅ ≫ r₆ = l₆ ≫ v₆) (s₇ : v₆ ≫ r₇ = l₇ ≫ v₇) :
    v₀ ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ r₅ ≫ r₆ ≫ r₇ = l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅ ≫ l₆ ≫ l₇ ≫ v₇ := by
  rw [reassoc_of% s₁, reassoc_of% s₂, reassoc_of% s₃, reassoc_of% s₄, reassoc_of% s₅, reassoc_of% s₆, s₇]

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Naturality of the Leray corner across two diagrams -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (G₁ : D₁ ⥤ SmallEtaleAbelianSheaf X) (hG₁ : LerayLevelDiagram (G₁ ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [hB₁ : ∀ x, ((lerayShriekAb i r).obj ((G₁ ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ht₁ : ∀ (x : D₁) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G₁ ⋙ Sp _ 0).obj x))) = 0)
    (G₂ : D₂ ⥤ SmallEtaleAbelianSheaf X) (hG₂ : LerayLevelDiagram (G₂ ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [hB₂ : ∀ x, ((lerayShriekAb i r).obj ((G₂ ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ht₂ : ∀ (x : D₂) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G₂ ⋙ Sp _ 0).obj x))) = 0)
    {x₁ : D₁} {x₂ : D₂} (f : G₁.obj x₁ ⟶ G₂.obj x₂) :
    (RfShriek.higher j p (2 * (d + e))).map f ≫
        (lerayShriekCorner w j p k q i r hp hq hr h d e ℓ hd hS G₂ hG₂ ht₂).hom.app x₂ =
      (lerayShriekCorner w j p k q i r hp hq hr h d e ℓ hd hS G₁ hG₁ ht₁).hom.app x₁ ≫
        (RfShriek.higher k q (2 * d)).map ((RfShriek.higher i r (2 * e)).map f) := by
  rw [lerayShriekCorner_app w j p k q i r hp hq hr h d e ℓ hd hS G₂ hG₂ ht₂ x₂,
    lerayShriekCorner_app w j p k q i r hp hq hr h d e ℓ hd hS G₁ hG₁ ht₁ x₁]
  simp only [Category.assoc]
  refine ladder7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((derivedShriekHigher j p ((2 * (d + e) : ℕ) : ℤ)).map f)
    ((Hp (SmallEtaleAbelianSheaf S) (((2 * e : ℕ) : ℤ) + 2 * (d : ℤ))).map
      ((lerayShriekAb j p).map ((Sp (SmallEtaleAbelianSheaf X) 0).map f)))
    ((lerayShriekAb i r ⋙ Hp (SmallEtaleAbelianSheaf Y) ((2 * e : ℕ) : ℤ) ⋙ shriek k ⋙
      Sp (SmallEtaleAbelianSheaf Q) 0 ⋙ derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        ((Sp (SmallEtaleAbelianSheaf X) 0).map f))
    ((derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map ((pullPlus (shriek k)).map
      ((Sp (SmallEtaleAbelianSheaf Y) 0).map ((derivedShriekHigher i r ((2 * e : ℕ) : ℤ)).map f))))
    ((derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map ((derivedShriekHigher i r ((2 * e : ℕ) : ℤ)).map f))
    ((derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map ((RfShriek.higher i r (2 * e)).map f)) _
    ?s₁ ?s₂ ?s₃ ?s₄ ?s₅ ?s₆ ?s₇
  case s₁ => as_aux_lemma => exact (shriekHigherNatIso j p (2 * (d + e))).inv.naturality f
  case s₂ => as_aux_lemma => exact hp_shift (by push_cast; ring) _
  case s₃ => as_aux_lemma =>
    exact (lerayProjectiveEdgeNatIso_crossNat w j p k q i r hp hq hr h d (2 * e) ℓ hd hS (G₁ ⋙ Sp _ 0) hG₁
      (G₂ ⋙ Sp _ 0) hG₂ ht₁ ht₂ ((Sp (SmallEtaleAbelianSheaf X) 0).map f)).symm
  case s₄ => as_aux_lemma =>
    exact map_nat (exactPlusSingleNatIso (shriek k) 0).inv (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)))
      ((Hp (SmallEtaleAbelianSheaf Y) ((2 * e : ℕ) : ℤ)).map ((lerayShriekAb i r).map
        ((Sp (SmallEtaleAbelianSheaf X) 0).map f)))
  case s₅ => as_aux_lemma => exact hp_shift (by push_cast; ring) _
  case s₆ => as_aux_lemma =>
    exact map_nat (shriekHigherNatIso i r (2 * e)).hom (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)) f
  case s₇ => as_aux_lemma => exact (shriekHigherNatIso k q (2 * d)).hom.naturality _

end WeilConjectures.Etale
end

end
