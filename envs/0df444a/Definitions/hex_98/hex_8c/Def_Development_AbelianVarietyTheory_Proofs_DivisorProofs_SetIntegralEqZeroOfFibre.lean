-- Prove2me | Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:48:47.852569+00:00
-- url     : https://prove2.me/theorems/988ce621-a226-4e48-a96e-0b052c74999d
-- title:
--   Set Integral Eq Zero Of Fibre
-- statement:
--   Definitions and structural lemmas for Set Integral Eq Zero Of Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfFibre.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
def pairGroup (P N : Subgroup G) (hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N) :
    Subgroup (P × P) where
  carrier := {g | (g.1 : G) * (g.2 : G)⁻¹ ∈ N}
  one_mem' := by simp [N.one_mem]
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
    have := N.mul_mem (hnorm a a.2 _ h2) h1
    simp only [Set.mem_setOf_eq, Prod.mk_mul_mk, Subgroup.coe_mul] at *
    convert this using 1
    group
  inv_mem' := by
    rintro ⟨a, b⟩ h
    have := hnorm _ (P.inv_mem a.2) _ (N.inv_mem h)
    simp only [Set.mem_setOf_eq, Prod.inv_mk, Subgroup.coe_inv] at *
    convert this using 1
    group
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}
lemma pair_mem (g : pairGroup P N hnorm) : (g.1.1 : G) * (g.1.2 : G)⁻¹ ∈ N := g.2
lemma pair_act_mem (g : pairGroup P N hnorm) (n : N) :
    (g.1.1 : G) * n.1 * (g.1.2 : G)⁻¹ ∈ N := by
  have := N.mul_mem (pair_mem g) (hnorm _ g.1.2.2 _ n.2)
  convert this using 1
  group
instance pairAction : MulAction (pairGroup P N hnorm) (N × G) where
  smul g z := (⟨(g.1.1 : G) * z.1.1 * (g.1.2 : G)⁻¹, pair_act_mem g z.1⟩, (g.1.2 : G) * z.2)
  one_smul z := by
    change ((⟨_, _⟩, _) : N × G) = z
    ext <;> simp
  mul_smul g h z := by
    change ((⟨_, _⟩, _) : N × G) = (⟨(g.1.1 : G) * ((h.1.1 : G) * z.1.1 * (h.1.2 : G)⁻¹) * (g.1.2 : G)⁻¹, _⟩, (g.1.2 : G) * ((h.1.2 : G) * z.2))
    ext <;> simp [mul_assoc]
def pairSwap (g : pairGroup P N hnorm) : pairGroup P N hnorm :=
  ⟨(g.1.2, g.1.1), by
    have := N.inv_mem (pair_mem g)
    change (g.1.2 : G) * (g.1.1 : G)⁻¹ ∈ N
    convert this using 1
    group⟩
def flipMap (N : Subgroup G) (z : N × G) : N × G := (z.1⁻¹, z.1.1 * z.2)
end GlobalTheory.UnipotentFibration


