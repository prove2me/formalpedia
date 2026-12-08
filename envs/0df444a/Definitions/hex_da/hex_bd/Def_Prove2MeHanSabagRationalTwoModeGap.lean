-- Prove2me | Definitions.hex_da.hex_bd.Def_Prove2MeHanSabagRationalTwoModeGap
-- name    : Prove2MeHanSabagRationalTwoModeGap
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:14:59.237579+00:00
-- url     : https://prove2.me/theorems/dabddac2-e18e-51ce-b349-c4dac541cd2e
-- title:
--   A rational two-mode encoder with a strict sparse-power gap — definitions
-- statement:
--   The two stable diagonal values are fixed at four fifths and three fifths. Entrywise solving the source’s Lyapunov equation gives the displayed unique matrix. Diagonal power must be nonnegative and every nonzero vector must have a positive quadratic form. Sparse means each column has exactly one nonzero entry, and the power is the trace.
-- source:
--   Han–Sabag–Kostina–Hassibi, Conjecture 1, equations (23)–(24), later two-mode witness, https://arxiv.org/pdf/2406.17196v2

import Mathlib

namespace Prove2MeHanSabagRationalTwoModeGap

abbrev Vec := Fin 2 → ℝ
abbrev Mat := Fin 2 → Fin 2 → ℝ

noncomputable def stable : Vec := ![4/5,3/5]
noncomputable def gains (h : ℝ) : Vec := ![h,1]
noncomputable def witnessPower (h : ℝ) : Vec := ![73/(27*h^2),3/17]
noncomputable def witnessEncoder : Mat := ![![1,1],![53/40,840/1961]]

noncomputable def power (p : Vec) : ℝ := ∑ i, p i

noncomputable def lyapunov (h p : Vec) (γ : Mat) : Mat :=
  fun i j => ∑ k : Fin 2,
    γ k i*γ k j*(stable i*stable j-(1+(h k)^2*p k)⁻¹)/(1-stable i*stable j)

def Feasible (h p : Vec) (γ : Mat) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ v : Vec, v ≠ 0 →
    0 < ∑ i : Fin 2, ∑ j : Fin 2, v i*lyapunov h p γ i j*v j

def Sparse (γ : Mat) : Prop := ∀ j : Fin 2, ∃! i : Fin 2, γ i j ≠ 0

end Prove2MeHanSabagRationalTwoModeGap


