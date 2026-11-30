-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:12:24.643985+00:00
-- url     : https://prove2.me/submissions/0371442a-1e6c-483b-9c90-315a67485584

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
private theorem sum_coeff_mul_smul_eq_antidiagonal (U : PowerSeries LL) (F' : ι → PowerSeries LL) (w' : ι → V) (i : ℕ) :
    ∑ j, coeff i (U * F' j) • w' j = ∑ pq ∈ antidiagonal i, coeff pq.1 U • ∑ j, coeff pq.2 (F' j) • w' j := by
  simp only [coeff_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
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
theorem _root_.solution (hF : Antitone F) (H : Gd F h A v) (u : PowerSeries LL) :
    Gd F h (fun j => u * A j) v := by
  intro i
  show ∑ j, coeff i (u * A j) • v j ∈ F (h - i)
  rw [_root_.Formalism.MainNotions.N.Ln34.LevelExpansions.sum_coeff_mul_smul_eq_antidiagonal u A v i]
  refine Submodule.sum_mem _ fun pq hpq => Submodule.smul_mem _ _ ?_
  have hpq' : pq.1 + pq.2 = i := by
    first
    | exact Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    | simpa using hpq
  exact hF (show h - (i : ℤ) ≤ h - (pq.2 : ℤ) by omega) (H pq.2)
end Gd
end Formalism.MainNotions.N.Ln34.LevelExpansions
