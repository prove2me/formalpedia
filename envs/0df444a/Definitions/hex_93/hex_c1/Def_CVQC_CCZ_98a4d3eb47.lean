-- Prove2me | Definitions.hex_93.hex_c1.Def_CVQC_CCZ_98a4d3eb47
-- name    : CVQC_CCZ_98a4d3eb47
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:26:22.567645+00:00
-- url     : https://prove2.me/theorems/93c1c901-7574-5932-8e8a-0a241800dca6
-- title:
--   CCZ Native Unused Gadget Pads
-- statement:
--   - **CCZ Native Unused Gadget Pads.** Independent original X/Z keys make a normalized unused gadget member a common mixed register. The physical trap permutation and the member's secret logical label can both change in this average.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeUnusedGadgetPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUnusedGadgetPads.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUnusedGadgetPads.lean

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

import Definitions.hex_83.hex_80.Def_CVQC_TargetCircuit_6389f2bcea
import Definitions.hex_0f.hex_28.Def_CVQC_CCZ_c90487902f
import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827



set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation NativeFixedTranscript GardenHose
open scoped Classical Matrix Kronecker

private theorem indexedCipherColumn_padAction {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (ψ : (I → Bool) → ℂ) :
    indexedCipherColumn π p ψ =
      packetBankPadMatrix π p *ᵥ indexedCipherColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ := by
  funext a
  rw [packetBankPadMatrix_mulVec,indexedCipherColumn_removePads]
  rfl

private theorem indexedCipherColumn_average_fin (v n : ℕ) (π : Equiv.Perm (Positions v))
    (ψ : (Fin n → Bool) → ℂ)
    (hNorm : ∑ a, ‖indexedCipherColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) ψ a‖ ^ 2 = 1) :
    let K := Fin n → Report v × Report v
    (Fintype.card K : ℂ)⁻¹ • ∑ k : K,
      amplitudeDensity (indexedCipherColumn π (fun i => padComponents (Positions v) (k i)) ψ) =
    nativePacketUniformReference (Fin n → Report v) := by
  intro K
  let B := Fin n → Report v
  let χ := indexedCipherColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) ψ
  let T (k : K) := packetBankPadMatrix π (fun i => padComponents (Positions v) (k i))
  let P (k : K) := T k ⊗ₖ (1 : Matrix Unit Unit ℂ)
  let z (x : B × Unit) := χ x.1
  let ρ := amplitudeDensity z
  have hz (k : K) (x : B × Unit) :
      (P k *ᵥ z) x = indexedCipherColumn π (fun i => padComponents (Positions v) (k i)) ψ x.1 := by
    rw [indexedCipherColumn_padAction]
    change (∑ y : B × Unit, T k x.1 y.1 * (1 : Matrix Unit Unit ℂ) x.2 y.2 * χ y.1) = (T k *ᵥ χ) x.1
    simp only [Fintype.sum_prod_type,Fintype.sum_unique,Matrix.one_apply,Subsingleton.elim x.2 (),if_true,mul_one,
      Matrix.mulVec,dotProduct]
    rfl
  have hTrace : traceExtracted ρ = 1 := by
    ext a b
    have hh (x : B) : χ x * star (χ x) = (↑(‖χ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    change (∑ x : B, χ x * star (χ x)) = (1 : Matrix Unit Unit ℂ) a b
    simp only [hh,← Complex.ofReal_sum,show (∑ x : B, ‖χ x‖ ^ 2) = 1 from hNorm,
      Complex.ofReal_one,Matrix.one_apply,Subsingleton.elim a b,if_true]
  have hAverage := packetBankPadMatrix_permuted_average v n π ρ
  change (Fintype.card K : ℂ)⁻¹ • (∑ k : K, physicalConjugation (P k) ρ) =
    liveReference B (traceExtracted ρ) at hAverage
  have hTerm (k : K) := physicalConjugation_dyad (P k) z z
  ext a b
  have h := congrFun (congrFun hAverage (a,())) (b,())
  rw [hTrace] at h
  simpa only [ρ,hTerm,Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,hz,
    liveReference,Matrix.kroneckerMap_apply,Matrix.one_apply,if_true,mul_one,
    nativePacketUniformReference,amplitudeDensity,smul_eq_mul] using h

/-- Independent original X/Z keys make a normalized unused gadget
member a common mixed register. The physical trap permutation and the
member's secret logical label can both change in this average. -/
theorem nativeCCZUnusedGadgetMember_average {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool) :
    let I := GadgetMemberEndpoint 2
    let Keys := I → Report v × Report v
    (Fintype.card Keys : ℂ)⁻¹ • ∑ k : Keys,
      amplitudeDensity (indexedCipherColumn π (fun i => padComponents (Positions v) (k i)) (decoratedRoutedMember c 0 1)) =
    nativePacketUniformReference (I → Report v) := by
  intro I Keys
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  let chart := Equiv.arrowCongr e (Equiv.refl (Report v))
  let keyChart := Equiv.arrowCongr e (Equiv.refl (Report v × Report v))
  let φ (b : Fin n → Bool) := decoratedRoutedMember c 0 1 (b ∘ e)
  let ψ (b : I → Bool) := decoratedRoutedMember c 0 1 b
  have hColumn (τ : Equiv.Perm (Positions v)) (p : Fin n → Pad (Positions v)) (a : I → Report v) :
      indexedCipherColumn τ p φ (chart a) = indexedCipherColumn τ (p ∘ e) ψ a := by
    have h := indexedCipherColumn_reindex e τ p φ (chart a)
    have hχ : (fun b => φ (b ∘ e.symm)) = ψ := by
      funext b
      apply congrArg (decoratedRoutedMember c 0 1)
      funext j
      simp [Function.comp_apply]
    rw [show chart a ∘ e = a by funext j; simp [chart,Equiv.arrowCongr_apply,Function.comp_apply],hχ] at h
    exact h.symm
  have hNorm : ∑ a, ‖indexedCipherColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) φ a‖ ^ 2 = 1 := by
    rw [← chart.sum_comp (fun a => ‖indexedCipherColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) φ a‖ ^ 2)]
    simp only [hColumn,Function.comp_def]
    exact TriorthogonalCCZ.targetUseMemberColumn_weight (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) c
  have hTerm (k : Keys) (a : I → Report v) :
      indexedCipherColumn π (fun i => padComponents (Positions v) (keyChart k i)) φ (chart a) =
        indexedCipherColumn π (fun i => padComponents (Positions v) (k i)) ψ a := by
    rw [hColumn]
    apply congrArg (fun p => indexedCipherColumn π p ψ a)
    funext i
    simp [keyChart,Equiv.arrowCongr_apply,Function.comp_apply]
  have hAverage := indexedCipherColumn_average_fin v n π φ hNorm
  ext a b
  dsimp only at hAverage
  have h := congrFun (congrFun hAverage (chart a)) (chart b)
  simp only [Matrix.smul_apply,Matrix.sum_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,
    nativePacketUniformReference,Matrix.one_apply,chart.injective.eq_iff,smul_eq_mul] at h ⊢
  rw [← Fintype.card_congr keyChart,← Fintype.card_congr chart,← keyChart.sum_comp] at h
  simpa only [hTerm] using h

end QSampVerif.CCZInjection


