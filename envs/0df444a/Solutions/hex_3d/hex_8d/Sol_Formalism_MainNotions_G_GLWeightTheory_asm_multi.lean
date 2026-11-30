-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.asm_multi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:39:00.303368+00:00
-- url     : https://prove2.me/submissions/0b6e4524-04a3-42c5-a088-52ec9163143b

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Theorems.hex_73.hex_91.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_newton_big
import Theorems.hex_bf.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_padicGe_prod
import Theorems.hex_39.hex_b6.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_bounded_degree_exponents_iff
import Theorems.hex_8f.hex_66.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mono
import Theorems.hex_7f.hex_d2.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mul_nat
import Theorems.hex_dc.hex_c0.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ] (f : σ → ℕ → ℚ)
    (hf : ∀ k, Dec p (1 / 4) 0 (f k)) (c : ℕ) (x : σ → ℕ) :
    PadicGe p (∏ k, f k (x k) -
      ∑ j ∈ boundedDegreeExponents σ c, (∏ k, mah (f k) (j k)) * ∏ k, ((x k).choose (j k) : ℚ)) c := by
  classical
  obtain ⟨B, hB1, hB2⟩ : ∃ B : ℕ, 4 * c < B ∧ ∀ k, x k < B :=
    ⟨4 * c + 1 + ∑ k, x k, by omega, fun k => by
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (x i)) (Finset.mem_univ k)
      omega⟩
  have hexp : ∏ k, f k (x k) = ∑ j ∈ Fintype.piFinset (fun _ : σ => range B),
      ∏ k, (mah (f k) (j k) * ((x k).choose (j k) : ℚ)) := by
    refine (Finset.prod_congr rfl fun k _ => asm_newton_big (f k) (x k) B (hB2 k)).trans ?_
    exact Finset.prod_univ_sum (fun _ : σ => range B) (fun k j => mah (f k) j * ((x k).choose j : ℚ))
  have hsub : boundedDegreeExponents σ c ⊆ Fintype.piFinset (fun _ : σ => range B) := by
    intro j hj
    rw [mem_bounded_degree_exponents_iff] at hj
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_range]
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (j i)) (Finset.mem_univ k)
    omega
  have hT : ∑ j ∈ boundedDegreeExponents σ c, (∏ k, mah (f k) (j k)) * ∏ k, ((x k).choose (j k) : ℚ)
      = ∑ j ∈ boundedDegreeExponents σ c, ∏ k, (mah (f k) (j k) * ((x k).choose (j k) : ℚ)) :=
    Finset.sum_congr rfl fun j _ => Finset.prod_mul_distrib.symm
  rw [hT, hexp, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  apply padicGe_sum
  intro j hj
  rw [Finset.mem_sdiff, mem_bounded_degree_exponents_iff] at hj
  have h1 := asm_padicGe_prod Finset.univ (fun k => mah (f k) (j k) * ((x k).choose (j k) : ℚ))
    (fun k => (1 / 4 : ℝ) * (j k : ℝ) + 0) (fun k _ => padicGe_mul_nat (hf k (j k)) _)
  refine padicGe_mono h1 ?_
  have hs : (∑ k, ((1 / 4 : ℝ) * (j k : ℝ) + 0)) = ((∑ k, j k : ℕ) : ℝ) / 4 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  have hlt : 4 * c < ∑ k, j k := not_le.mp hj.2
  have : ((4 * c : ℕ) : ℝ) < ((∑ k, j k : ℕ) : ℝ) := by exact_mod_cast hlt
  push_cast at this ⊢
  linarith
end Formalism.MainNotions.G.GLWeightTheory
