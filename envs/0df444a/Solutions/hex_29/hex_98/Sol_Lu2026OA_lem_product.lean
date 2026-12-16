-- Prove2me | solution 1 for Lu2026OA.lem_product
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:46:33.009135+00:00
-- url     : https://prove2.me/submissions/6536785e-c9bf-4816-aa0c-6499003cd931

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂]
    (h₁ : HasDMAdder G₁) (h₂ : HasDMAdder G₂) : HasDMAdder (G₁ × G₂) := by
  obtain ⟨D₁, w₁, hD₁, hw₁, hA₁⟩ := h₁
  obtain ⟨D₂, w₂, hD₂, hw₂, hA₂⟩ := h₂
  refine ⟨fun i x => (D₁ i x.1, D₂ i x.2), fun x => (w₁ x.1, w₂ x.2), ?_, ?_⟩
  · intro h l hhl
    have := (hD₁ h l hhl).prodMap (hD₂ h l hhl)
    convert this using 1
    funext x; rfl
  · refine ⟨?_, ?_⟩
    · have := hw₁.prodMap hw₂
      convert this using 1
      funext x; rfl
    · intro h l hhl
      have := (hA₁ h l hhl).prodMap (hA₂ h l hhl)
      convert this using 1
      funext x
      simp only [withAdder, Prod.map]
      split_ifs <;> rfl


