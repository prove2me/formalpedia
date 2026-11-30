-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ef_yv_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:28:56.046425+00:00
-- url     : https://prove2.me/submissions/b571efad-0203-441f-bbd3-a4f0401455ce

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (u v : Fin P.nV) (F : P.Tup → P.Xsp) :
    Level.yv (P := P) u (Level.yv (P := P) v F) = Level.yv (P := P) v (Level.yv (P := P) u F) := by
  by_cases huv : u = v
  · subst huv; rfl
  funext L
  have h1 : ∀ (a b : Fin P.nV), a ≠ b → Level.yv (P := P) a (Level.yv (P := P) b F) L =
      ((p : Kf) ^ P.ArV a) • ((p : Kf) ^ P.ArV b) • ∑ x ∈ ef_E P a (L a), ∑ y ∈ ef_E P b (L b),
        F (Function.update (Function.update L a x) b y) := by
    intro a b hab
    rw [ef_yv_eq]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have e : Function.update (β := fun v => Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) L a x b = L b :=
      Function.update_of_ne (Ne.symm hab) x L
    have h := ef_yv_eq P b F
      (Function.update (β := fun v => Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) L a x)
    rw [e] at h
    exact h
  rw [h1 u v huv, h1 v u (Ne.symm huv), smul_comm, Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg F (Function.update_comm huv x y L)
end Formalism.MainNotions.G.LatticeSystems
