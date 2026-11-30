-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jm_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:43:09.93683+00:00
-- url     : https://prove2.me/submissions/e050759c-0fca-4b07-8434-80c3a5d16be7

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_96.hex_17.Thm_Formalism_MainNotions_G_LatticeSystems_jm_tors
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {O Kf V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf] [AddCommGroup V] [Module Kf V] [Module O V] [IsScalarTower O Kf V]
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {I : Type} [Finite I] (b0 : Module.Basis I Kf V) (c : O) (hc : c ≠ 0) (P : Submodule O V)
    (hPH : P ≤ Submodule.span O (Set.range b0)) (hHP : ∀ x ∈ Submodule.span O (Set.range b0), c • x ∈ P) :
    Nonempty (Module.Basis (Fin (Module.finrank Kf V)) O P) := by
  classical
  cases nonempty_fintype I
  have hli : LinearIndependent O b0 := (LinearIndependent.iff_fractionRing O Kf).2 b0.linearIndependent
  let bH : Module.Basis I O (Submodule.span O (Set.range b0)) := Module.Basis.span hli
  have f1 : Module.Finite O (Submodule.span O (Set.range b0)) := Module.Finite.of_basis bH
  have hfH : Module.finrank O (Submodule.span O (Set.range b0)) = Module.finrank Kf V := by
    rw [Module.finrank_eq_card_basis bH, Module.finrank_eq_card_basis b0]
  have f2 : Module.Finite O P :=
    Module.Finite.of_injective (Submodule.inclusion hPH) (Submodule.inclusion_injective hPH)
  have f3 : Module.IsTorsionFree O ↥P := ⟨fun a ha x y hxy => by
    have h0 : a • (x - y) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.2 hxy
    have h1 : x - y = 0 :=
      Subtype.ext (jm_tors (Kf := Kf) a ha.ne_zero (x - y).1 (congrArg Subtype.val h0))
    exact sub_eq_zero.1 h1⟩
  have f4 : Module.Free O P := Module.free_of_finite_type_torsion_free'
  have h1 : Module.finrank O P ≤ Module.finrank O (Submodule.span O (Set.range b0)) :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hPH)
  let φ : (Submodule.span O (Set.range b0)) →ₗ[O] P :=
    LinearMap.codRestrict P ((c • LinearMap.id) ∘ₗ (Submodule.span O (Set.range b0)).subtype)
      (fun x => hHP x x.2)
  have h2 : Module.finrank O (Submodule.span O (Set.range b0)) ≤ Module.finrank O P := by
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
    rw [injective_iff_map_eq_zero]
    intro x hx
    have : c • (x : V) = 0 := congrArg Subtype.val hx
    exact Subtype.ext (jm_tors (Kf := Kf) c hc _ this)
  exact ⟨Module.finBasisOfFinrankEq O P (by omega)⟩
end Formalism.MainNotions.G.LatticeSystems
