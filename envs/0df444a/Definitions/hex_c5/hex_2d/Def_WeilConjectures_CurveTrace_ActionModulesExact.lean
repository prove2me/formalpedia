-- Prove2me | Definitions.hex_c5.hex_2d.Def_WeilConjectures_CurveTrace_ActionModulesExact
-- name    : WeilConjectures_CurveTrace_ActionModulesExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:46:49.489968+00:00
-- url     : https://prove2.me/theorems/c52d7c59-48e8-456a-a94e-d6b18f0482f4
-- title:
--   Short exact sequences of abelian groups with compatible actions, as sequences of $(\mathbb Z/n)[G]$-modules
-- statement:
--   Throughout, $n$ is a natural number, $G$ a monoid (in `Type`), and abelian groups live in `Ab.{1}`. An abelian group $B$ with $n\cdot\mathrm{id}_B=0$ and an action $\rho:G\to\mathrm{End}(B)$ (a monoid homomorphism) is viewed as a module over the monoid algebra $(\mathbb Z/n)[G]$.
--
--   Let $0\to X_1\xrightarrow{f}X_2\xrightarrow{g}X_3\to0$ be a short complex of abelian groups, each $X_i$ killed by $n$ with an action $\rho_i$ of $G$, and $f,g$ equivariant.
--
--   - The corresponding short complex of $(\mathbb Z/n)[G]$-modules. It is exact if the original complex is exact, and short exact if the original is short exact.
--   - If the original is short exact and the modules attached to $X_1$ and $X_2$ are injective, the module attached to $X_3$ is injective (the sequence splits and $X_3$ is a retract of $X_2$).
-- source:
--   Auxiliary construction of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Short exact sequences of abelian groups with compatible actions, as sequences of $(\mathbb Z/n)[G]$-modules -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.TorsionActions

set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) {G : Type} [Monoid G] (S : ShortComplex Ab.{1})
  (h₁ : n • 𝟙 S.X₁ = 0) (h₂ : n • 𝟙 S.X₂ = 0) (h₃ : n • 𝟙 S.X₃ = 0)
  (ρ₁ : G →* End S.X₁) (ρ₂ : G →* End S.X₂) (ρ₃ : G →* End S.X₃)
  (hf : ∀ g, S.f ≫ ρ₂ g = ρ₁ g ≫ S.f)
  (hg : ∀ g, S.g ≫ ρ₃ g = ρ₂ g ≫ S.g)

/-- The short complex of `MonoidAlgebra (ZMod n) G`-modules attached to a short complex of abelian groups killed by `n` with compatible actions. -/
def moduleShortComplex : ShortComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) :=
  ShortComplex.mk (moduleMap n h₁ h₂ ρ₁ ρ₂ S.f hf)
    (moduleMap n h₂ h₃ ρ₂ ρ₃ S.g hg) (by
      ext x
      exact congrArg (fun f : S.X₁ ⟶ S.X₃ => f.hom x) S.zero)

theorem moduleShortComplex_exact (hs : S.Exact) :
    (moduleShortComplex n S h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg).Exact := by
  rw [ShortComplex.exact_iff_of_hasForget]
  intro x hx
  exact (ShortComplex.ab_exact_iff S).1 hs x hx

theorem moduleShortComplex_shortExact (hs : S.ShortExact) :
    (moduleShortComplex n S h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · exact moduleShortComplex_exact n S h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg hs.exact
  · apply (ModuleCat.mono_iff_injective _).2
    exact (AddCommGrpCat.mono_iff_injective S.f).1 hs.mono_f
  · apply (ModuleCat.epi_iff_surjective _).2
    exact (AddCommGrpCat.epi_iff_surjective S.g).1 hs.epi_g

include hf hg in
theorem injective_third_of_shortExact (hs : S.ShortExact)
    (hi₁ : Injective (moduleObject n S.X₁ h₁ ρ₁))
    (hi₂ : Injective (moduleObject n S.X₂ h₂ ρ₂)) :
    Injective (moduleObject n S.X₃ h₃ ρ₃) := by
  let T := moduleShortComplex n S h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg
  have hT := moduleShortComplex_shortExact n S h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg hs
  let : Injective T.X₁ := hi₁
  let : Injective T.X₂ := hi₂
  let : Mono T.f := hT.mono_f
  let r := Injective.factorThru (𝟙 T.X₁) T.f
  let split := ShortComplex.Splitting.ofExactOfRetraction T hT.exact r
    (Injective.comp_factorThru _ _) hT.epi_g
  exact (show Retract T.X₃ T.X₂ from ⟨split.s, T.g, split.s_g⟩).injective

end WeilConjectures.CurveTrace.TorsionActions


