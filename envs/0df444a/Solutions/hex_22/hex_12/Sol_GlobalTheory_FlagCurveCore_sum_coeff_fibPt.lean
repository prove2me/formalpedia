-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.sum_coeff_fibPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:52:48.195618+00:00
-- url     : https://prove2.me/submissions/dab9c765-8510-4765-8f33-a3c793638b37

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Theorems.hex_fb.hex_94.Thm_GlobalTheory_FlagCurveCore_coProd_map
import Theorems.hex_f2.hex_f4.Thm_GlobalTheory_FlagCurveCore_chain_coeff
import Theorems.hex_77.hex_53.Thm_GlobalTheory_FlagCurveCore_apolar_monomial_left
import Theorems.hex_99.hex_2f.Thm_GlobalTheory_FlagCurveCore_chPairs_eq
import Theorems.hex_67.hex_22.Thm_GlobalTheory_FlagCurveCore_exists_fibPt
import Theorems.hex_19.hex_93.Thm_GlobalTheory_FlagCurveCore_coeff_toForm
import Theorems.hex_9f.hex_15.Thm_GlobalTheory_FlagCurveCore_sum_cr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagCurveCore
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (h1 : 1 ≤ j) (hj : j < N) :
    ∑ p ∈ winSet ι N j, ∑ q ∈ crSet ι N j,
        coeff (mono (insert q ((winSet ι N j).erase p))) (toForm (fibPt ι N j) : FormPol ι N) =
      (Fintype.card ι : ℝ) * (2 * (j : ℝ) - N) * coeff (mono (winSet ι N j)) (toForm (fibPt ι N j) : FormPol ι N) := by
  obtain ⟨k, hk⟩ := exists_fibPt (ι := ι) hj
  obtain ⟨hD, hG⟩ := chain_coeff (blkOf j) (fun x : ι × Fin N => (x.2 : ℕ))
    (fun a b h h' => Prod.ext (Prod.mk.inj h).1 (Fin.ext h')) Finset.univ
  have hG := hG (wt N j)
  rw [chPairs_eq] at hD hG
  rw [Finset.prod_map] at hD
  have hw : ∀ e ∈ winSet ι N j, e.2.1 < e.2.2 := fun e he => (Finset.mem_filter.1 he).2.1
  have himg : (Finset.univ : Finset (ι × Fin N)).image (blkOf j) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun ⟨τ, b⟩ => Finset.mem_image.2 ?_
    cases b
    · exact ⟨(τ, ⟨j, hj⟩), Finset.mem_univ _, by simp [blkOf]⟩
    · exact ⟨(τ, ⟨0, by omega⟩), Finset.mem_univ _, by simp [blkOf]; omega⟩
  have h0 : ∑ x : ι × Fin N, wt N j (blkOf j x) = 0 := by
    simpa using (sum_cr (ι := ι) hj fun _ => (1 : ℝ)).symm
  have h2 : ∑ b : ι × Bool, wt N j b = (Fintype.card ι : ℝ) * (N - 2 * j) := by
    rw [Fintype.sum_prod_type]
    simp [wt]
    ring
  simp only [C_mul'] at hG
  rw [himg, h0, h2, coProd_map, ← sum_cr hj, coProd, Finset.mul_sum, coeff_sum] at hG
  rw [coeff_toForm _ _ hw, hk, apolar_monomial_left, hD]
  rw [Finset.sum_congr rfl (g := fun p => (-1) ^ (winSet ι N j).card * ((k * ∏ x,
    ((chExp (blkOf j) (fun x : ι × Fin N => (x.2 : ℕ)) Finset.univ x).factorial : ℝ)) *
      coeff (chExp (blkOf j) (fun x : ι × Fin N => (x.2 : ℕ)) Finset.univ)
        ((∑ q ∈ crSet ι N j, (X (q.1, q.2.1) - X (q.1, q.2.2) : Pol ι N)) *
          ∏ q ∈ (winSet ι N j).erase p, dif (ends q)))), ← Finset.mul_sum, ← Finset.mul_sum, hG]
  · ring
  · intro p hp
    rw [Finset.sum_mul, coeff_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := (Finset.mem_filter.1 hq).2
    have hn : q ∉ (winSet ι N j).erase p := fun h => by
      have := (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).2
      omega
    rw [coeff_toForm, apolar_monomial_left, Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hp,
      Finset.prod_insert hn]
    · rfl
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact hq'.1
      · exact hw e (Finset.mem_of_mem_erase he)
end GlobalTheory.FlagCurveCore
