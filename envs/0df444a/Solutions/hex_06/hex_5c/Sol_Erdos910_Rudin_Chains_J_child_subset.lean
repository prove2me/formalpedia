-- Prove2me | solution 1 for Erdos910.Rudin.Chains.J_child_subset
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:56.254506+00:00
-- url     : https://prove2.me/submissions/9d265328-9283-4dec-bc07-c725f4df02f8

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Nat

variable {N u k L m L' m' : ℕ}

end Nat

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

namespace Piece

end Piece

open Piece

variable {S₀}

namespace Piece

theorem hgt_lane1 (N u : ℕ) (pc : Piece) (y : ℝ) :
    (lane1 N u pc).hgt y = pc.hgt ((1 + y) / N) := by
  simp only [hgt, lane1]; ring

theorem hgt_lane2 (N u k : ℕ) (pc : Piece) (y : ℝ) :
    (lane2 N u k pc).hgt y = pc.hgt ((5 - y) / N) := by
  simp only [hgt, lane2]; ring

theorem J_lane1_subset {N : ℕ} (hN : 2 ≤ N) (u : ℕ) (pc : Piece) : (lane1 N u pc).J ⊆ pc.J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(1 + y) / N, ⟨div_nonneg (by linarith [hy.1]) (by linarith), ?_⟩,
    (hgt_lane1 N u pc y).symm⟩
  rw [div_le_one (by linarith)]; linarith [hy.2]

theorem J_lane2_subset {N : ℕ} (hN : 5 ≤ N) (u k : ℕ) (pc : Piece) : (lane2 N u k pc).J ⊆ pc.J := by
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(5 - y) / N, ⟨div_nonneg (by linarith [hy.2]) (by linarith), ?_⟩,
    (hgt_lane2 N u k pc y).symm⟩
  rw [div_le_one (by linarith)]; linarith [hy.1]

end Piece

end Chains

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}
theorem solution (n : ℕ) {pc ch : Piece} (hch : ch ∈ children S₀ n pc) : ch.J ⊆ pc.J := by
  have hN := (nums_spec S₀ n).1.six_le
  unfold children at hch
  split_ifs at hch
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl
    · exact J_lane1_subset (by omega) _ _
    · exact J_lane2_subset (by omega) _ _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    subst hch
    exact J_lane2_subset (by omega) _ _ _
