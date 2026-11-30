-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.strip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:32.422062+00:00
-- url     : https://prove2.me/submissions/77aaa4ec-25f3-43da-9ac0-398a3bc7899a

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
section Good
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
private theorem sum_coeff_smul_eq_sum_coeff_y_pow_mul_smul {y : PowerSeries LL} {N : ℕ} {A' : ι → PowerSeries LL}
    {p : ι → ℕ → LL} (hA : ∀ j, A j = ∑ k ∈ range N, C (p j k) * y ^ k + y ^ N * A' j)
    (h0 : ∀ k < N, ∑ j, p j k • v j = 0) (i : ℕ) :
    ∑ j, coeff i (A j) • v j = ∑ j, coeff i (y ^ N * A' j) • v j := by
  have e : ∀ j, coeff i (A j) = ∑ k ∈ range N, p j k * coeff i (y ^ k) + coeff i (y ^ N * A' j) := by
    intro j
    rw [hA j, map_add, map_sum]
    simp only [coeff_C_mul]
  have hk0 : ∀ k ∈ range N, ∑ j, (p j k * coeff i (y ^ k)) • v j = 0 := by
    intro k hk
    calc ∑ j, (p j k * coeff i (y ^ k)) • v j = coeff i (y ^ k) • ∑ j, p j k • v j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_smul]
      _ = 0 := by rw [h0 k (Finset.mem_range.mp hk), smul_zero]
  simp only [e, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_eq_zero hk0, zero_add]
end Good
section Div
variable {O LL : Type*} [CommRing O] [Field LL] [Algebra O LL] {A Z : Type*}
  (ev : Z → A → PowerSeries LL)
variable {ev}
end Div
section Num
end Num
end Formalism.MainNotions.N.Ln34.LevelExpansions
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
namespace Gd
theorem _root_.solution {y : PowerSeries LL} {N : ℕ} {A' : ι → PowerSeries LL} {p : ι → ℕ → LL}
    (hA : ∀ j, A j = ∑ k ∈ range N, C (p j k) * y ^ k + y ^ N * A' j)
    (h0 : ∀ k < N, ∑ j, p j k • v j = 0) (H : Gd F h A v) : Gd F h (fun j => y ^ N * A' j) v := by
  intro i
  have e := _root_.Formalism.MainNotions.N.Ln34.LevelExpansions.sum_coeff_smul_eq_sum_coeff_y_pow_mul_smul hA h0 i
  have := H i
  rw [e] at this
  exact this
end Gd
end Formalism.MainNotions.N.Ln34.LevelExpansions
