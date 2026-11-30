-- Prove2me | Definitions.hex_09.hex_18.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CoinvFin
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_CoinvFin
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:53.875353+00:00
-- url     : https://prove2.me/theorems/0918b1e4-b200-4088-8c76-03514422274f
-- title:
--   Coinv Fin
-- statement:
--   Definitions and structural lemmas for Coinv Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CoinvFin.lean

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Topology Filter
namespace UpperTheory.Dv.CoinvFin
section Alg
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def stab (ρ : Representation ℂ G V) (v : V) : Subgroup G where
  carrier := {g | ρ g v = v}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, map_mul, Module.End.mul_apply] at *
    rw [hy, hx]
  one_mem' := by simp
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← hx]
    rw [← Module.End.mul_apply, ← map_mul]
    simp
def orb (ρ : Representation ℂ G V) (v : V) : Submodule ℂ V := Submodule.span ℂ (Set.range fun g => ρ g v)
theorem orb_stable (ρ : Representation ℂ G V) (v : V) : ∀ g, ∀ w ∈ orb ρ v, ρ g w ∈ orb ρ v := by
  intro g w hw
  refine (Submodule.span_le (p := (orb ρ v).comap (ρ g))).2 ?_ hw
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨g * x, by simp⟩
def av (ρ : Representation ℂ G V) (K K' : Subgroup G) [Fintype (K ⧸ K'.subgroupOf K)] (v : V) : V :=
  ∑ q : K ⧸ K'.subgroupOf K, ρ (q.out : K) v
end Alg
section Top
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
end Top
end UpperTheory.Dv.CoinvFin
end


