-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.sublinear_size_gap_eventually_negative_with_margin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:19:53.805289+00:00
-- url     : https://prove2.me/submissions/aba2aaf4-9653-47ac-a90c-6abfedded090

import Theorems.hex_9b.hex_13.Thm_StudentTeacher976_Adaptivity_normalized_size_gap_tends_to_neg_one
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

section
set_option autoImplicit false
open Filter
open scoped Topology
namespace StudentTeacher976.Adaptivity.EventualNegativeSizeGap

/-- AppendixA's eventual negative endpoint, with any prescribed fixed margin. -/
theorem negative_with_margin (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n : ℕ) (hn : 0<n) (C : ℕ) :
    ∃B : ℕ,0<B ∧ ∀k : ℕ,B≤k → g (n*k)+C<k := by
  have hlim := normalized_size_gap_tends_to_neg_one g ε hε hbound n hn
  have hhalf : ∀ᶠk : ℕ in atTop,(sizeGap g n k : ℝ)/(k : ℝ)<(-1/2 : ℝ) :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ)<(-1/2 : ℝ)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hhalf
  refine ⟨max N (2*(C+1)),by omega,?_⟩
  intro k hk
  have hlarge : 2*(C+1)≤k := (le_max_right _ _).trans hk
  have hkpos : 0<k := by omega
  have hkR : (0 : ℝ)<k := by exact_mod_cast hkpos
  have hh := hN k ((le_max_left _ _).trans hk)
  have hv := (div_lt_iff₀ hkR).mp hh
  simp only [sizeGap,Int.cast_sub,Int.cast_natCast] at hv
  have hlargeR : (2 : ℝ)*((C : ℝ)+1)≤k := by exact_mod_cast hlarge
  have hfinal : (g (n*k) : ℝ)+(C : ℝ)<k := by linarith
  exact_mod_cast hfinal
end StudentTeacher976.Adaptivity.EventualNegativeSizeGap
end

section
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n : ℕ) (hn : 0<n) (C : ℕ) :
    ∃B : ℕ,0<B ∧ ∀k : ℕ,B≤k → g (n*k)+C<k := EventualNegativeSizeGap.negative_with_margin g ε hε hbound n hn C
end
