-- Prove2me | solution 1 for PDPCPolar.pdpc_commuting_outputs
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:06:34.569684+00:00
-- url     : https://prove2.me/submissions/bd601d10-043e-4373-a501-02b4cd1884f5

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC

open Matrix
open scoped ComplexOrder

open PDPCPolar
namespace PCOAux

lemma diag_comm {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : ∀ i j, i ≠ j → A i j = 0) (hB : ∀ i j, i ≠ j → B i j = 0) : A * B = B * A := by
  ext i j
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [hA i k (Ne.symm hk), zero_mul])
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [hB i k (Ne.symm hk), zero_mul])
    (fun h => absurd (Finset.mem_univ i) h)]
  by_cases hij : i = j
  · subst hij; ring
  · rw [hA i j hij, hB i j hij]; ring

end PCOAux

open PCOAux in
/-- arXiv:2610.03674v1, Sec. 2.4, first property of PDPC channels, p. 5.
For a PDPC channel `N` (7), inputs diagonal in the standard basis lead to commuting outputs:
`[N[|x⟩⟨x|], N[|x′⟩⟨x′|]] = 0` for all `x, x′ ∈ F_d`; equivalently, for
`|σ⟩_ABE = U_BE |χ⟩_AB |0⟩_E` with `|χ⟩_AB = ∑_k √p_k |k⟩_A|k⟩_B`, the operators
`ρ_B(k) = ⟨k|_A σ_AB |k⟩_A` for different `k ∈ F_d` commute. -/
theorem solution (d : ℕ) [Fact d.Prime] (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α) :
    (∀ x x' : ZMod d,
      channel α (pureDens (Pi.single x 1)) * channel α (pureDens (Pi.single x' 1)) =
        channel α (pureDens (Pi.single x' 1)) * channel α (pureDens (Pi.single x 1))) ∧
    ∀ p : ZMod d → ℝ, IsProbVec p → ∀ k k' : ZMod d,
      rhoB (sigmaAB α p) k * rhoB (sigmaAB α p) k' = rhoB (sigmaAB α p) k' * rhoB (sigmaAB α p) k := by
  have hch : ∀ x : ZMod d, ∀ b b' : ZMod d, b ≠ b' →
      channel α (pureDens (Pi.single x 1)) b b' = 0 := by
    intro x b b' hbb
    simp only [channel, Matrix.sum_apply, Matrix.mul_apply, kraus, pureDens, vecMulVec,
      Matrix.of_apply, Matrix.conjTranspose_apply]
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro c _
    rw [Finset.sum_eq_single x (fun j _ hj => by simp [Pi.single_apply, hj])
      (fun h => absurd (Finset.mem_univ x) h)]
    by_cases hc : c = x
    · rw [hc]
      by_cases h1 : b = x - y
      · have h2 : ¬ b' = x - y := fun h => hbb (h1.trans h.symm)
        simp [h2]
      · simp [h1]
    · simp [Pi.single_apply, hc]
  have hrho : ∀ p : ZMod d → ℝ, ∀ k : ZMod d, ∀ b b' : ZMod d, b ≠ b' →
      rhoB (sigmaAB α p) k b b' = 0 := by
    intro p k b b' hbb
    simp only [rhoB, sigmaAB, traceOutE, sigmaVec]
    apply Finset.sum_eq_zero
    intro e _
    by_cases h1 : b = k - e
    · by_cases h2 : b' = k - e
      · exact absurd (h1.trans h2.symm) hbb
      · simp [h2]
    · simp [h1]
  refine ⟨fun x x' => diag_comm _ _ (hch x) (hch x'), fun p _ k k' =>
    diag_comm _ _ (hrho p k) (hrho p k')⟩
