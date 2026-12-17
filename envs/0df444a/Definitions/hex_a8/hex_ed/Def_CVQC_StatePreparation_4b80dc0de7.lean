-- Prove2me | Definitions.hex_a8.hex_ed.Def_CVQC_StatePreparation_4b80dc0de7
-- name    : CVQC_StatePreparation_4b80dc0de7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T22:56:57.637293+00:00
-- url     : https://prove2.me/theorems/a8ed5cb4-9d25-5ee9-b1df-1eb739edb276
-- title:
--   Multiplication laws for the Pauli F observable in the native test
-- statement:
--   - **HN Pauli F Multiplication.** The F generator's right-multiplication defect follows from native phase centrality, one tested Z/G exchange, and the phase carry.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNPauliFMultiplication](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPauliFMultiplication.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPauliFMultiplication.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_4d.hex_b9.Def_CVQC_StatePreparation_c577613c51
import Definitions.hex_12.hex_65.Def_CVQC_StatePreparation_47516077c8



set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem compiledPauliMatrix_mul_fWord_exact {n : ℕ} (B : RoundStep n) (j : Fin 9)
    (g : ExtendedPauli 9) (a : Qubits 9) :
    let u := fun i => (g.word i).x
    let v := fun i => (g.word i).g
    let z := fun i => (g.word i).z
    compiledPauliMatrix B j (g * ExtendedPauli.fWord a) =
      answerSign (dotBits z a) • (pauliPhasePower B j (g.phase + (ExtendedPauli.fWord a).phase) *
        (pauliBasisMatrix B X u * (pauliBasisMatrix B G (fun i => xor (v i) (a i)) *
          pauliBasisMatrix B Z (fun i => xor (z i) (a i))))) := by
  let u := fun i => (g.word i).x
  let v := fun i => (g.word i).g
  let z := fun i => (g.word i).z
  let p := dotBits z a
  have hPhase : (g * ExtendedPauli.fWord a).phase = g.phase + (ExtendedPauli.fWord a).phase + (if p then 2 else 0) := by
    rw [ExtendedPauli.mul_phase]
    have hTwist (i : Fin 9) :
        ExtendedPauliLetter.phaseTwist (g.word i) ((ExtendedPauli.fWord a).word i) =
          ((2 * (z i && a i).toNat : ℕ) : ZMod 4) := by
      simp [ExtendedPauli.fWord, ExtendedPauliLetter.phaseTwist, z]
    simp_rw [hTwist]
    rw [overlapCentralPhase]
    change _ + ((2 * p.toNat : ℕ) : ZMod 4) = _
    cases p <;> rfl
  have hX : (fun i => ((g * ExtendedPauli.fWord a).word i).x) = u := by
    funext i
    simp [u, ExtendedPauli.fWord, ExtendedPauliLetter.product]
  have hG : (fun i => ((g * ExtendedPauli.fWord a).word i).g) = fun i => xor (v i) (a i) := by
    funext i
    rfl
  have hZ : (fun i => ((g * ExtendedPauli.fWord a).word i).z) = fun i => xor (z i) (a i) := by
    funext i
    simp [z, ExtendedPauli.fWord, ExtendedPauliLetter.product]
  simp only [compiledPauliMatrix, pauliNormalMatrix, hPhase, hX, hG, hZ, pauliPhasePower_add_even, Matrix.smul_mul, Matrix.mul_assoc]
  rfl

/-- The F generator's right-multiplication defect follows from native phase
centrality, one tested Z/G exchange, and the phase carry. -/
theorem compiledPauliMatrix_mul_fWord_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hGate : conjugationGateBudget B + 16 * parityFactorBudget B + 6 ≤ gates)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (g : ExtendedPauli 9) (a : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    let phaseLoss := 6624264832 * δ + 1599121264 * η
    let switchLoss := 32 * δ + 12 * η
    E (compiledPauliMatrix B j g * compiledPauliMatrix B j (ExtendedPauli.fWord a) -
        compiledPauliMatrix B j (g * ExtendedPauli.fWord a)) ≤
      448 * phaseLoss + 400 * switchLoss + 11204672 * δ + 1563864 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let phaseLoss := 6624264832 * δ + 1599121264 * η
  let switchLoss := 32 * δ + 12 * η
  let u := fun i => (g.word i).x
  let v := fun i => (g.word i).g
  let z := fun i => (g.word i).z
  let v' := fun i => xor (v i) (a i)
  let z' := fun i => xor (z i) (a i)
  let x := pauliBasisMatrix B X u
  let gg := pauliBasisMatrix B G v
  let zz := pauliBasisMatrix B Z z
  let ga := pauliBasisMatrix B G a
  let za := pauliBasisMatrix B Z a
  let t := (ExtendedPauli.fWord a).phase
  let P := pauliPhasePower B j g.phase
  let Q := pauliPhasePower B j t
  let P' := pauliPhasePower B j (g.phase + t)
  let sign := answerSign (dotBits z a)
  let H := x * gg * zz
  let H' := x * (pauliBasisMatrix B G v' * pauliBasisMatrix B Z z')
  have hConj : conjugationGateBudget B ≤ gates := by omega
  have hPhase : phaseTransferGateBudget B ≤ gates := by unfold phaseTransferGateBudget; omega
  have hBudget : largeParityGateBudget B ≤ gates := (largeParityGateBudget_le_transfer B hOut).trans hPhase
  have hx : xᴴ * x = 1 := pauliBasisMatrix_isometry _ _ _
  have hg : ggᴴ * gg = 1 := pauliBasisMatrix_isometry _ _ _
  have hP : Pᴴ * P = 1 := pauliPhasePower_isometry _ _ _
  have hQ : Qᴴ * Q = 1 := pauliPhasePower_isometry _ _ _
  have hLeft (U D : Matrix (Qubits n) (Qubits n) ℂ) (hU : Uᴴ * U = 1) : E (U * D) = E D :=
    sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hU
  have hSign (D : Matrix (Qubits n) (Qubits n) ℂ) : E (sign • D) = E D := sourceQuestionError_sign _ _ _ _ _ _ _ _
  have hSuffix := measuredPhasePower_commutator_suffix_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore gates
    hConj hPhase hHide hComb wire hOut q hFit j t
  let a₁ := ((zz * Q - Q * zz) * (ga * za))
  let a₂ := ((gg * Q - Q * gg) * (zz * (ga * za)))
  let a₃ := ((x * Q - Q * x) * (gg * (zz * (ga * za))))
  have h₁ : E a₁ ≤ 4 * phaseLoss + 3 * switchLoss := by
    have h := hSuffix (false, 2, z) [(true, 2, a), (true, 0, a)] (by change 12 * parityFactorBudget B + 6 ≤ gates; omega)
    norm_num [phaseLoss, switchLoss, largeParityProduct, TestedParity.factor] at h ⊢
    exact h
  have h₂ : E a₂ ≤ 8 * phaseLoss + 7 * switchLoss := by
    have h := hSuffix (true, 2, v) [(false, 2, z), (true, 2, a), (true, 0, a)]
      (by change 14 * parityFactorBudget B + 6 ≤ gates; omega)
    norm_num [phaseLoss, switchLoss, largeParityProduct, TestedParity.factor] at h ⊢
    exact h
  have h₃ : E a₃ ≤ 16 * phaseLoss + 15 * switchLoss := by
    have h := hSuffix (false, 0, u) [(true, 2, v), (false, 2, z), (true, 2, a), (true, 0, a)]
      (by change 16 * parityFactorBudget B + 6 ≤ gates; omega)
    norm_num [phaseLoss, switchLoss, largeParityProduct, TestedParity.factor] at h ⊢
    exact h
  let D := zz * ga - sign • (ga * zz)
  have hD : E D ≤ 42432 * δ + 5920 * η :=
    largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore (hHide.mono hBudget)
      wire hOut q hFit true 0 2 (by decide) z a
  have hDtail : E (D * za) ≤ 84896 * δ + 11852 * η := by
    have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide
      wire hOut q hFit [(Z, z), (G, a)] [(G, a), (Z, z)] (dotBits z a) [(true, 0, a)]
      (by change 6 * parityFactorBudget B + 6 ≤ gates; omega)
    have hShift : E (D * za) ≤ 2 * E D + switchLoss := by
      simp only [TestedParity.factor, List.map_cons, List.map_nil, largeParityProduct, mul_one,
        List.length_cons, List.length_nil, Nat.zero_add, pow_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at h
      change E (D * za) ≤ 2 * E D + switchLoss at h
      exact h
    linarith only [hShift, hD]
  have hCarry : E ((P * Q - P') * H') ≤ 5432544 * δ + 758228 * η := by
    have h := pauliPhasePower_mul_suffix_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore gates hHide
      wire hOut q hFit j g.phase t [(false, 0, u), (true, 2, v'), (true, 0, z')]
      (by change 12 * parityFactorBudget B + 6 ≤ gates; omega)
    norm_num [largeParityProduct, TestedParity.factor] at h
    change E ((P * Q - P') * H') ≤ _ at h
    linarith only [h]
  let e₁ := P * ((H * Q - Q * H) * (ga * za))
  let e₂ := P * (Q * (x * (gg * (D * za))))
  let e₃ := sign • ((P * Q - P') * H')
  have he₁ : E e₁ ≤ 112 * phaseLoss + 100 * switchLoss := by
    have he : (H * Q - Q * H) * (ga * za) = x * (gg * a₁) + x * a₂ + a₃ := by
      unfold H a₁ a₂ a₃
      noncomm_ring
    change E (P * ((H * Q - Q * H) * (ga * za))) ≤ _
    rw [hLeft P _ hP, he]
    have h := sourceQuestionError_add_three_le S κ L first prep q (x * (gg * a₁)) (x * a₂) a₃
    dsimp only at h
    change E (x * (gg * a₁) + x * a₂ + a₃) ≤ 4 * (E (x * (gg * a₁)) + E (x * a₂) + E a₃) at h
    rw [hLeft x (gg * a₁) hx, hLeft gg a₁ hg, hLeft x a₂ hx] at h
    linarith only [h, h₁, h₂, h₃]
  have he₂ : E e₂ ≤ 84896 * δ + 11852 * η := by
    calc
      _ = E (Q * (x * (gg * (D * za)))) := hLeft P (Q * (x * (gg * (D * za)))) hP
      _ = E (x * (gg * (D * za))) := hLeft Q (x * (gg * (D * za))) hQ
      _ = E (gg * (D * za)) := hLeft x (gg * (D * za)) hx
      _ = E (D * za) := hLeft gg (D * za) hg
      _ ≤ _ := hDtail
  have he₃ : E e₃ ≤ 5432544 * δ + 758228 * η := by unfold e₃; rwa [hSign]
  have hWord : compiledPauliMatrix B j (ExtendedPauli.fWord a) = Q * (ga * za) := by
    simp only [compiledPauliMatrix, pauliNormalMatrix, ExtendedPauli.fWord, pauliBasisMatrix_zero, one_mul, Q, t, ga, za]
  have hProd : compiledPauliMatrix B j (g * ExtendedPauli.fWord a) = sign • (P' * H') :=
    compiledPauliMatrix_mul_fWord_exact B j g a
  have hMerge : H' = x * ((gg * ga) * (zz * za)) := by
    simp only [H', v', z', ← pauliBasisMatrix_xor, gg, ga, zz, za]
  have he : (P * H) * (Q * (ga * za)) - sign • (P' * H') = e₁ + e₂ + e₃ := by
    unfold e₁ e₂ e₃ D H
    rw [hMerge]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
    abel
  have hA : E (e₁ + e₂) ≤ 2 * E e₁ + 2 * E e₂ := sourceQuestionError_add_le _ _ _ _ _ _ _ _
  have hB : E (e₁ + e₂ + e₃) ≤ 2 * E (e₁ + e₂) + 2 * E e₃ := sourceQuestionError_add_le _ _ _ _ _ _ _ _
  change E (compiledPauliMatrix B j g * compiledPauliMatrix B j (ExtendedPauli.fWord a) -
    compiledPauliMatrix B j (g * ExtendedPauli.fWord a)) ≤ _
  rw [hWord, hProd]
  change E ((P * H) * (Q * (ga * za)) - sign • (P' * H')) ≤
    448 * phaseLoss + 400 * switchLoss + 11204672 * δ + 1563864 * η
  rw [he]
  linarith only [hA, hB, he₁, he₂, he₃]

end QSampVerif.HNTest


