-- Prove2me | solution 1 for Erdos128.Slab.exists_half_le_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:51:38.202545+00:00
-- url     : https://prove2.me/submissions/749184c3-6d60-4ad1-84e7-7eac00ee99c1

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab
import Theorems.hex_88.hex_05.Thm_Erdos128_Slab_exists_pair_ge
import Theorems.hex_f7.hex_7d.Thm_Erdos128_Slab_exists_half_fold

section
namespace Erdos128.Slab

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

omit [DecidableEq V] in
/-- If the fold has no bad edge of positive weight, some half has edge weight at most `1/50`. -/
theorem exists_half_le_of_badIn_eq_zero {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v)
    (hx1 : ∑ v, x v = 1) (f : V → Fin 5) (hbad : badIn G f univ x = 0) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by
  obtain ⟨i₀, hi₀⟩ := exists_pair_ge hx1 f
  obtain ⟨y, hy, hys, hyw⟩ := exists_half_fold (G := G) hx0 hx1 f i₀
  refine ⟨y, hy, hys, hyw.trans ?_⟩
  rw [hbad, add_zero]
  exact max_le (by norm_num) (by linarith)

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in
theorem solution {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (f : V → Fin 5) (hf : ∀ u v, G.Adj u v → cycAdj (f u) (f v)) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by
  refine exists_half_le_of_badIn_eq_zero hx0 hx1 f ?_
  unfold badIn
  rw [div_eq_zero_iff]; left
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  rw [if_neg]
  rintro ⟨h, hc, -⟩
  exact hc (hf u v h)
