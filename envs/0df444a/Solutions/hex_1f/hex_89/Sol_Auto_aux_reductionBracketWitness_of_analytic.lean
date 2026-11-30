-- Prove2me | solution 1 for Auto.aux_reductionBracketWitness_of_analytic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:51:02.877928+00:00
-- url     : https://prove2.me/submissions/33e7e632-f88f-4397-a0f4-9f0602a96c09

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_d6.hex_d1.Thm_Auto_aux_reductionBracketScales_spaced
public import Theorems.hex_6c.hex_7a.Thm_Auto_aux_reductionBracketScales_distance
public import Theorems.hex_82.hex_24.Thm_Auto_aux_reductionBracketScales_pair_distance
public import Theorems.hex_2b.hex_99.Thm_Auto_aux_reductionBracket_card

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (D : ReductionData)
    (h : ℕ)
    (hmajorant : ∀ j : ℤ, ∀ v : RealPlane,
      |reductionNKernel n D h j v| ≤
        C_increaseDataBracketDomination * Real.rpow 2 (-(h : ℝ) / 3) *
          ∑ q ∈ D.triples, ∑ slot : Fin 8,
            aux_reductionBracketTerm D h (q, slot) j v) :
    Nonempty (aux_ReductionBracketDominationWitness (n := n) D h) := by
  let B : Finset (ReductionScaleTriple D.a × Fin 8) := D.triples.product Finset.univ
  refine ⟨{
    B := B
    card_le := aux_reductionBracket_card D
    orientation := aux_reductionBracketOrientation D h
    scales := aux_reductionBracketScales D h
    scales_in_A := ?_
    base_distance := ?_
    pair_distance := ?_
    estimate := ?_ }⟩
  · intro b _ r
    exact aux_reductionBracketScales_spaced D h b r
  · intro b _ r
    exact aux_reductionBracketScales_distance D h b r
  · intro b _
    exact aux_reductionBracketScales_pair_distance D h b
  · intro j v
    change |reductionNKernel n D h j v| ≤
      C_increaseDataBracketDomination * Real.rpow 2 (-(h : ℝ) / 3) *
        ∑ b ∈ B, aux_reductionBracketTerm D h b j v
    dsimp [B]
    rw [Finset.sum_product]
    exact hmajorant j v
end Auto
