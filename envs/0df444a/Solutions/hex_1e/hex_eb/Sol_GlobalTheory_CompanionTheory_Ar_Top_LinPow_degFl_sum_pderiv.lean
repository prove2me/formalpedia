-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.LinPow.degFl_sum_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:56.056798+00:00
-- url     : https://prove2.me/submissions/3420c269-c050-46d8-96c7-ff189d16dbaf

import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_c4.hex_de.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalLinRootPower
import Theorems.hex_a2.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_Top_LinPow_degFl_C_mul
import Theorems.hex_5a.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Top_LinPow_pderiv_linRoot_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top.LinPow
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
private lemma degFl_sum' {ι : Type*} (s : Finset ι) (f : ι → RP Ψ N) :
    degFl (∑ i ∈ s, f i) = ∑ i ∈ s, degFl (f i) := by
  unfold degFl
  simp_rw [coeff_sum, Finset.mul_sum]
  exact Finset.sum_comm
end GlobalTheory.CompanionTheory.Ar.Top.LinPow
end
end

set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.LinPow
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.LinPow
theorem _root_.solution (u : Wt Ψ N) (τ : Ψ) (s : Finset (Fin N)) :
    degFl (∑ i ∈ s, pderiv (τ, i) (linRoot u ^ (dimFl Ψ N + 1))) =
      -(((dimFl Ψ N : ℝ) + 1) * flagDeg u * ∑ i ∈ s, u τ i) := by
  rw [degFl_sum']
  simp_rw [pderiv_linRoot_pow, degFl_C_mul]
  simp only [flagDeg]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end GlobalTheory.CompanionTheory.Ar.Top.LinPow
