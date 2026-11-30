-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lqb_lifts_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:29:04.929246+00:00
-- url     : https://prove2.me/submissions/9ee87038-20de-4bcb-b498-b27af8951968

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_9f.hex_01.Thm_Formalism_MainNotions_LiftingTheory_quotient_differential_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Formalism.CoboundaryTransfers.Base O A} {M : ℕ}
  {D₀ D₁ : Type} [AddCommGroup D₀] [Module A D₀] [Module O D₀] [IsScalarTower O A D₀]
  [AddCommGroup D₁] [Module A D₁] [Module O D₁] [IsScalarTower O A D₁]
  {W₀ : Formalism.CoboundaryTransfers.WachMod B M D₀} {W₁ : Formalism.CoboundaryTransfers.WachMod B M D₁}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : Function.Surjective (fun x : D₀ => B.X • x))
    (hinj : Function.Injective ι.f) (hsat : ∀ x₀, ι.f x₀ ∈ W₁.N → x₀ ∈ W₀.N) (c : O)
    (hL : Formalism.CoboundaryTransfers.Lifts (lqbS ι hX hinj hsat) c) :
    ∀ y₁ z₁, W₁.C1 y₁ z₁ → (∃ d, ι.f d = W₁.d1 y₁ z₁) →
      ∃ y z, W₁.Cocycle y z ∧ (∃ d, ι.f d = y - c • y₁) ∧ ∃ d, ι.f d = z - c • z₁ := by
  intro y₁ z₁ hC hd
  obtain ⟨hy₁, m₁, hm₁, hz₁⟩ := hC
  have hcoc : (lqbW ι hX).Cocycle (Submodule.Quotient.mk y₁) (Submodule.Quotient.mk z₁) := by
    refine ⟨⟨⟨B.Q ^ M • y₁, hy₁, rfl⟩, Submodule.Quotient.mk m₁, ⟨m₁, hm₁, rfl⟩, ?_⟩, ?_⟩
    · rw [hz₁]; rfl
    · rw [quotient_differential_mk]; exact (lqb_mk_eq_zero ι _).2 hd
  obtain ⟨y, z, hyz, e1, e2⟩ := hL _ _ hcoc
  refine ⟨y, z, hyz, (lqb_mk_eq_zero ι _).1 ?_, (lqb_mk_eq_zero ι _).1 ?_⟩
  · rw [Submodule.Quotient.mk_sub]
    exact sub_eq_zero.2 e1
  · rw [Submodule.Quotient.mk_sub]
    exact sub_eq_zero.2 e2
end Formalism.MainNotions.LiftingTheory
