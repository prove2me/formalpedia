-- Prove2me | Definitions.hex_28.hex_d7.Def_WeilConjectures_CurveTrace_PerfectFiniteHomExact
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:05.02727+00:00
-- url     : https://prove2.me/theorems/28d7c580-6fe1-5a08-8157-2186fd062018
-- title:
--   Equivariant homomorphisms out of a finite module are exact on injective kernels
-- statement:
--   For a short complex $S$ of abelian groups with $G$-action killed by $n$: `modulesSequence`: $S$ as a short complex of $\mathbb Z/n[G]$-modules, with `modulesSequenceIso`; `splitFiniteHom`: if $S$ is short exact and its first term is injective over $\mathbb Z/n[G]$, the equivariant homomorphism groups from $(M,\sigma)$ form a split short exact sequence.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_c5.hex_2d.Def_WeilConjectures_CurveTrace_ActionModulesExact
import Definitions.hex_5a.hex_14.Def_WeilConjectures_CurveTrace_PerfectFiniteHomTorsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant homomorphisms out of a finite module are exact on injective kernels -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) (G : Type) [Monoid G] (S : ShortComplex (Action Ab.{1} G))
  (h₁ : n • 𝟙 S.X₁.V = 0) (h₂ : n • 𝟙 S.X₂.V = 0) (h₃ : n • 𝟙 S.X₃.V = 0)

/-- A short complex of torsion `G`-groups as group-ring modules. -/
def modulesSequence : ShortComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) :=
  TorsionActions.moduleShortComplex n (S.map (Action.forget Ab.{1} G)) h₁ h₂ h₃
    S.X₁.ρ S.X₂.ρ S.X₃.ρ (fun g => (S.f.comm g).symm) (fun g => (S.g.comm g).symm)

/-- The short complex of modules recovers the original short complex. -/
def modulesSequenceIso :
    ((modulesSequence n G S h₁ h₂ h₃).map (moduleActionFunctor n G)) ≅ S :=
  ShortComplex.isoMk (torsionActionIso n G S.X₁.V h₁ S.X₁.ρ)
    (torsionActionIso n G S.X₂.V h₂ S.X₂.ρ) (torsionActionIso n G S.X₃.V h₃ S.X₃.ρ)
    (by apply Action.hom_ext; apply AddCommGrpCat.ext; intro x; rfl)
    (by apply Action.hom_ext; apply AddCommGrpCat.ext; intro x; rfl)

variable {M : Type} [Finite G] [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)

/-- A splitting of the equivariant homomorphism sequence when the first term is injective. -/
def splitFiniteHom (hS : (S.map (Action.forget Ab.{1} G)).ShortExact)
    (hi : Injective (TorsionActions.moduleObject n S.X₁.V h₁ S.X₁.ρ)) :
    (S.map (functor σ)).Splitting := by
  let T := modulesSequence n G S h₁ h₂ h₃
  have ht : T.ShortExact := TorsionActions.moduleShortComplex_shortExact n
    (S.map (Action.forget Ab.{1} G)) h₁ h₂ h₃
    S.X₁.ρ S.X₂.ρ S.X₃.ρ (fun g => (S.f.comm g).symm) (fun g => (S.g.comm g).symm) hS
  let : Injective T.X₁ := hi
  let : Mono T.f := ht.mono_f
  let r := Injective.factorThru (𝟙 T.X₁) T.f
  let t := ShortComplex.Splitting.ofExactOfRetraction T ht.exact r
    (Injective.comp_factorThru _ _) ht.epi_g
  exact ((t.map (moduleActionFunctor n G)).ofIso (modulesSequenceIso n G S h₁ h₂ h₃)).map (functor σ)

include h₂ h₃ in
theorem shortExact_of_injective_first (hS : (S.map (Action.forget Ab.{1} G)).ShortExact)
    (hi : Injective (TorsionActions.moduleObject n S.X₁.V h₁ S.X₁.ρ)) :
    (S.map (functor σ)).ShortExact :=
  (splitFiniteHom n G S h₁ h₂ h₃ σ hS hi).shortExact

end WeilConjectures.CurveTrace.FiniteHom


