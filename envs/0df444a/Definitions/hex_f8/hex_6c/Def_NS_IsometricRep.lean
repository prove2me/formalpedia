-- Prove2me | Definitions.hex_f8.hex_6c.Def_NS_IsometricRep
-- name    : NS_IsometricRep
-- status  : Definition
-- author  : @LG
-- created : 2026-12-11T01:03:18.835439+00:00
-- url     : https://prove2.me/theorems/f86c1a9c-5235-5230-8256-3a3bba244e77
-- title:
--   Nielsen–Semita: IsometricRep
-- statement:
--   Norm-preserving linear actions of a group $G$ on a real normed space, invariant vectors, and Kazhdan's Property (T): there is $\varepsilon>0$ such that any nonzero $\varepsilon$-almost-invariant vector (under all of $G$) forces a nonzero invariant vector. For compact groups, $G$ itself serves as the Kazhdan set.
-- source:
--   https://github.com/startigerjln/P-vs-NP-where-P-NP---Nielsen-with-work-from-Semita/blob/33798d46bd75d122a22790d7064f261ae3044382/NielsenSemita_P_eq_NP.lean#L461-L499

import Mathlib

namespace NielsenSemitaLogic
structure IsometricRep (G : Type) [Group G] (H : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  act : G → H → H
  act_one : ∀ v, act 1 v = v
  act_mul : ∀ g₁ g₂ v, act (g₁ * g₂) v = act g₁ (act g₂ v)
  act_add : ∀ g u v, act g (u + v) = act g u + act g v
  act_smul : ∀ (g : G) (c : ℝ) (v : H), act g (c • v) = c • act g v
  norm_act : ∀ g v, ‖act g v‖ = ‖v‖

def IsInvariant {G : Type} [Group G] {H : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ρ : IsometricRep G H) (w : H) : Prop :=
  ∀ g : G, ρ.act g w = w

def HasPropertyT (G : Type) [Group G] : Prop :=
  ∃ (ε : ℝ), 0 < ε ∧
    ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (ρ : IsometricRep G H),
      (∃ v : H, v ≠ 0 ∧ ∀ g : G, ‖ρ.act g v - v‖ < ε * ‖v‖) →
        ∃ w : H, w ≠ 0 ∧ IsInvariant ρ w

end NielsenSemitaLogic


