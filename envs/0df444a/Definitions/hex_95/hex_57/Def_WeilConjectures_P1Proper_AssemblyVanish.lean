-- Prove2me | Definitions.hex_95.hex_57.Def_WeilConjectures_P1Proper_AssemblyVanish
-- name    : WeilConjectures_P1Proper_AssemblyVanish
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:47.065726+00:00
-- url     : https://prove2.me/theorems/95578148-d20a-53bf-b3ca-0aaf7cbffb83
-- title:
--   Torsion subsheaves and pushforwards of constant sheaves
-- statement:
--   For $\pi:Y\to X$ the file introduces `constPush π`: $M\mapsto\pi_*\underline M$, and the instances: the constant sheaf functor preserves finite limits, $\pi_*\underline{M[n]}\to\pi_*\underline M$ is a monomorphism, and $M[n]$ is finite for $M$ finite. It proves: for $J$ injective, maps into $J[n]$ extend along monomorphisms from sheaves killed by $n$; and maps from a sheaf killed by $n$ to $\pi_*\underline M$ factor through $\pi_*\underline{M[n]}$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H) and its proof, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d0.hex_53.Def_WeilConjectures_Etale_ClosedFibreP1Vanishing
import Definitions.hex_ab.hex_6a.Def_WeilConjectures_P1Proper_AssemblyKill

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion subsheaves and pushforwards of constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance hasFiniteBiproducts_sheafV (X : Scheme.{0}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

/-- The constant sheaf functor preserves finite limits. Registered as an instance. -/
instance preservesFiniteLimits_constantSheaf (Y : Scheme.{0}) :
    PreservesFiniteLimits (constantSheaf (smallEtaleSiteTopology Y) Ab.{1}) := by
  unfold constantSheaf
  infer_instance

theorem exists_extend_tors {X : Scheme.{0}} (J : SmallEtaleAbelianSheaf X) [Injective J] (n : ℕ)
    {D G' : SmallEtaleAbelianSheaf X} (a : D ⟶ G') [Mono a] (hG' : n • 𝟙 G' = 0)
    (φ : D ⟶ LambdaInj.tors J n) : ∃ ε : G' ⟶ LambdaInj.tors J n, a ≫ ε = φ := by
  let g : G' ⟶ J := Injective.factorThru (φ ≫ kernel.ι _) a
  have hg : a ≫ g = φ ≫ kernel.ι _ := Injective.comp_factorThru _ _
  refine ⟨kernel.lift (n • 𝟙 J) g ?_, ?_⟩
  · rw [Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp g,
      ← Preadditive.nsmul_comp, hG', zero_comp]
  · rw [← cancel_mono (kernel.ι (n • 𝟙 J)), Category.assoc, kernel.lift_ι, hg]

variable {X Y : Scheme.{0}} (π : Y ⟶ X) (n : ℕ)

/-- The functor `M ↦ π_* M_Y`. -/
abbrev constPush : Ab.{1} ⥤ SmallEtaleAbelianSheaf X :=
  constantSheaf (smallEtaleSiteTopology Y) Ab.{1} ⋙ smallEtalePushforward π

theorem liftTors (M : Ab.{1}) {T : SmallEtaleAbelianSheaf X} (hT : n • 𝟙 T = 0)
    (ψ : T ⟶ (constPush π).obj M) :
    ∃ ψ' : T ⟶ (constPush π).obj (LambdaInj.tors M n),
      ψ' ≫ (constPush π).map (kernel.ι (n • 𝟙 M)) = ψ := by
  have hl := KernelFork.mapIsLimit _ (kernelIsKernel (n • 𝟙 M)) (constPush π)
  obtain ⟨l, hl'⟩ := KernelFork.IsLimit.lift' hl ψ (by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp ψ, ← Preadditive.nsmul_comp, hT, zero_comp])
  exact ⟨l, hl'⟩

/-- `π_* (M[n]) → π_* M` is a monomorphism. Registered as an instance. -/
instance mono_constPush_map_ι (M : Ab.{1}) :
    Mono ((constPush π).map (kernel.ι (n • 𝟙 M))) := inferInstance

/-- The `n`-torsion of a finite group is finite. Registered as an instance. -/
instance finite_tors_ab (M : Ab.{1}) [Finite M] :
    Finite (ToType (LambdaInj.tors M n : Ab.{1})) :=
  Finite.of_injective _ ((AddCommGrpCat.mono_iff_injective (kernel.ι (n • 𝟙 M))).1 inferInstance)

variable {A : Type} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]

end WeilConjectures.P1Proper.Assembly


