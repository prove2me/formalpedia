-- Prove2me | solution 1 for Liu2026.hq_mul
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:37:10.099092+00:00
-- url     : https://prove2.me/submissions/e072659d-cf54-41eb-abb0-2174720bddcc

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem eq2 {a b c d e f g h : ℂ} (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![e, f; g, h] := by
  subst h1 h2 h3 h4; rfl

theorem hq_mul_arch (g h : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Hq) (hh : h ∈ Hq) : g * h ∈ Hq := by
  obtain ⟨α, β, rfl⟩ := hg
  obtain ⟨γ, δ, rfl⟩ := hh
  refine ⟨α * γ - β * (starRingEnd ℂ) δ, α * δ + β * (starRingEnd ℂ) γ, ?_⟩
  rw [mul_fin_two]
  apply eq2 <;> (try simp only [map_sub, map_add, map_mul, Complex.conj_conj]) <;> ring

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (g h : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Hq) (hh : h ∈ Hq) : g * h ∈ Hq := by
  apply Liu2026.hq_mul_arch <;> assumption
