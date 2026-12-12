-- Prove2me | Definitions.hex_95.hex_3c.Def_LPCA_Solutions_LPCA_HomogeneousMapAssembly_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_HomogeneousMapAssembly_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:48:07.253367+00:00
-- url     : https://prove2.me/theorems/953cb6e2-9e28-5420-9059-438a331a362e
-- title:
--   Homogeneous Map Assembly — supplementary to Theorems 2.5 and 6.2
-- statement:
--   Supplementary constructions and results for homogeneous map assembly, published alongside the vertex-prime (Theorem 2.5) and coordinate-prime (Theorem 6.2) structure theorems; they are not used in the proofs of the two headline theorems. The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   Assemble a naturality square from the exact source legs, coefficient
--   comparison, and target legs. All maps stay abstract in this calculation.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_HomogeneousMapAssembly.lean, selected declarations in lines 9–26; source SHA-256 12faee4fb74e1c3d0b34dc67c2e73c7b68f0e3216a50bc44a13e502f2c8d5808; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Category.ModuleCat.Basic

set_option autoImplicit false

namespace LPCA

universe u

/-- Assemble a naturality square from the exact source legs, coefficient
comparison, and target legs. All maps stay abstract in this calculation. -/
theorem homogeneousMapAssembly {A₀ A₁ B₀ B₁ H₀ H₁ N₀ N₁ : Type u}
    (E₀ : H₀ → N₀) (E₁ : H₁ → N₁) (i₀ : A₀ → H₀) (i₁ : A₁ → H₁)
    (r : H₁ → H₀) (v : A₁ → A₀) (e₀ : A₀ → B₀) (e₁ : A₁ → B₁)
    (p₀ : B₀ → N₀) (p₁ : B₁ → N₁) (cv : B₁ → B₀) (R : N₁ → N₀)
    (hs : ∀ x, r (i₁ x) = i₀ (v x))
    (h₀ : ∀ x, E₀ (i₀ x) = p₀ (e₀ x))
    (h₁ : ∀ x, E₁ (i₁ x) = p₁ (e₁ x))
    (hc : ∀ x, e₀ (v x) = cv (e₁ x))
    (ht : ∀ z, R (p₁ z) = p₀ (cv z)) (x : A₁) :
    E₀ (r (i₁ x)) = R (E₁ (i₁ x)) := by
  calc
    _ = E₀ (i₀ (v x)) := congrArg E₀ (hs x)
    _ = p₀ (e₀ (v x)) := h₀ (v x)
    _ = p₀ (cv (e₁ x)) := congrArg p₀ (hc x)
    _ = R (p₁ (e₁ x)) := (ht (e₁ x)).symm
    _ = _ := congrArg R (h₁ x).symm

end LPCA


