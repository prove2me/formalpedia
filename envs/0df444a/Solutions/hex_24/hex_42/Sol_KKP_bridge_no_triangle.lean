-- Prove2me | solution 1 for KKP.bridge_no_triangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:18.118562+00:00
-- url     : https://prove2.me/submissions/a76e4eab-b0ab-47c1-88e5-2e37e97db96e

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge

set_option autoImplicit true
@[expose] public section
public section
open KKP
namespace KKP
theorem _root_.solution (s : ℕ) (a : Fin s) :
    ¬ ∃ w, (bridgeGraph s).Adj (.inl (0, a)) w ∧
      (bridgeGraph s).Adj (.inr 0) w := by
  rintro ⟨w, h₁, h₂⟩
  cases w with
  | inl p =>
    rcases p with ⟨i, b⟩
    simp only [bridgeGraph, bridgeAdj] at h₁ h₂
    exact h₁ (Fin.ext h₂.1).symm
  | inr b =>
    simp only [bridgeGraph, bridgeAdj] at h₁ h₂
    exact h₂ (Fin.ext h₁.2.2).symm
end KKP
