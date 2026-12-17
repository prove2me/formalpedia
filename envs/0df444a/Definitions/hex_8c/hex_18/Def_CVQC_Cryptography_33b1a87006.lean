-- Prove2me | Definitions.hex_8c.hex_18.Def_CVQC_Cryptography_33b1a87006
-- name    : CVQC_Cryptography_33b1a87006
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:14:17.165482+00:00
-- url     : https://prove2.me/theorems/8c18fcc2-5ea5-5002-ab6a-ca068bf87221
-- title:
--   Ordinary Honest Ciphertext
-- statement:
--   - **Ordinary Honest Ciphertext.** The literal decoded zero check, with the original trap permutation.
--
--   The corresponding formal source files are [Lem_QSampVerif_OrdinaryHonestCiphertext](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_OrdinaryHonestCiphertext.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_OrdinaryHonestCiphertext.lean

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

import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15



set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix
open QSampVerif.CSS

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Block (v : ℕ) := 3 * 7 ^ v

private theorem mixedSingleWalsh_allZ {w : ℕ} (ψ : Word w → ℂ) (x : Word w) :
    mixedSingleWalsh (publicFrameSplit (fun _ : Fin w => false)) ψ x = ψ x := by
  let p : Fin w → Bool := fun _ => false
  let b := Fintype.card {j : Fin w // p j = true}
  let e := publicFrameSplit p
  have : IsEmpty {j : Fin w // p j = true} := ⟨fun j => Bool.false_ne_true j.2⟩
  have hb : b = 0 := Fintype.card_of_isEmpty
  have hu (a : Word b) : a = 0 := funext fun j => Fin.elim0 (Fin.cast hb j)
  have hInput : e.symm ((e x).1,0) = x := by
    apply e.injective
    rw [AddEquiv.apply_symm_apply]
    exact Prod.ext rfl (hu (e x).2).symm
  unfold mixedSingleWalsh binaryWalsh
  change plusTrapAmplitude b *
    (∑ z : Word b, PauliBinary.sign ((e x).2 ⬝ᵥ z) * ψ (e.symm ((e x).1,z))) = ψ x
  rw [hu (e x).2]
  simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul]
  rw [Finset.sum_eq_single (0 : Word b)]
  · rw [hInput]
    simp [plusTrapAmplitude, hb]
  · intro z _ hz
    exact (hz (hu z)).elim
  · simp

private theorem basisRotate_allZ (w : ℕ) :
    basisRotate (publicFrameSplit (fun _ : Fin w => false)) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext x
  rw [Matrix.one_mulVec, productSplit_word, mixedSingleWalsh_allZ]

private theorem basisComplement_allZ (w : ℕ) :
    basisComplement (publicFrameSplit (fun _ : Fin w => false)) = wordHadamard w := by
  rw [← wordHadamard_mul_basisRotate _ (publicSplit_dot _), basisRotate_allZ, Matrix.mul_one]

private theorem mixedControlBackward_allZ (w : ℕ) :
    mixedControlBackward (publicFrameSplit (fun _ : Fin w => false)) = transversalBackward := by
  funext x i j
  rw [mixedControlBackward_publicFrame_coordinate]
  rfl

/-- The literal decoded zero check, with the original trap permutation. -/
def strictOrdinaryZero {v : ℕ} (π : Equiv.Perm (Fin (Block v))) (r : Reports (Block v)) : Prop :=
  trapZeroAcceptZ v (trapUnpermute π (r 0)) ∧ trapZeroAcceptX v (trapUnpermute π (r 1)) ∧
    trapZeroAcceptZ v (trapUnpermute π (r 2))

theorem acceptedOrdinaryZero_eq {v : ℕ} (π : Equiv.Perm (Fin (Block v)))
    (ψ : Copies (Block v) → ℂ) (r : Reports (Block v)) :
    acceptedDistillationBasis (fun _ => false) (strictOrdinaryZero π) ψ r =
      fun u => acceptedPhysicalCSS (trapZeroPlaintextSpace v π) ψ u r := by
  funext u
  rw [← acceptedTrapZero_eq (π := π)]
  unfold acceptedDistillationBasis acceptedTrapZero
  by_cases hc : strictOrdinaryZero π r
  · have h := hc
    unfold strictOrdinaryZero at h
    simp only [hc,h, and_self, ↓reduceIte]
    rw [mixedPhysicalMeasurement, basisRotate_allZ, basisComplement_allZ, measurementBank_second_report]
  · have h := hc
    unfold strictOrdinaryZero at h
    simp [hc,h]

private abbrev Key (n : ℕ) := Word n × Word n

/-- Execute each physical ordinary zero trial in the original measurement
bases, retaining every original report and using the real child-key update. -/
noncomputable def honestPaddedZeroTree {v : ℕ} (π : Equiv.Perm (Fin (Block v))) :
    (h : ℕ) → LeafPads (Block v) h → TreeReports (Block v) h → Word (Block v) → ℂ
  | 0, k, _ => wordPadMatrix k *ᵥ trapZeroPlaintextAmplitudes v π
  | h + 1, k, r =>
    let live := fun j : Fin 4 => (distillationTreePadEquiv (fun _ => false) h (k j)).1
    let seed := fun x : Copies (Block v) => ∏ j, honestPaddedZeroTree π h (k j) (r.1 j) (x j)
    acceptedDistillationPadded (fun _ => false) (strictOrdinaryZero π) live seed r.2

private theorem ordinaryNode_ideal {v : ℕ} (π : Equiv.Perm (Fin (Block v)))
    (c : Fin 4 → ℂ) (r : Reports (Block v)) :
    let ideal := trapZeroPlaintextAmplitudes v π
    let marked := fun _ : Fin (Block v) => false
    let V := trapZeroPlaintextSpace v π
    let s := logicalNormalization v * plusTrapAmplitude (7 ^ v)
    let ψ := (fun x : Copies (Block v) => ∏ j : Fin 4, ideal (x j) * c j) ∘
      mixedControlBackward (publicFrameSplit marked)
    acceptedDistillationBasis marked (strictOrdinaryZero π) ψ r =
      ((∏ j, c j) * honestReportAmplitude V s r) • ideal := by
  dsimp only
  rw [acceptedOrdinaryZero_eq, mixedControlBackward_allZ]
  funext u
  let V := trapZeroPlaintextSpace v π
  let s := logicalNormalization v * plusTrapAmplitude (7 ^ v)
  have h := acceptedHonestNode V s c r u
  unfold acceptedNode at h
  have hPad (f : Copies (Block v) → ℂ) :
      pauliCopies (noMeasuredPaulis (Block v)).x (noMeasuredPaulis (Block v)).z f = f := by
    funext x
    simp [noMeasuredPaulis, pauliCopies]
  rw [hPad] at h
  rw [trapZeroPlaintextAmplitudes_css]
  exact h.trans (mul_comm _ _)

set_option maxHeartbeats 800000 in
/-- Each accepted ordinary raw branch is the exact updated zero ciphertext.
The scalar has the norm of the decoded all-honest report amplitude. -/
theorem honestPaddedZeroTree_factor {v : ℕ} (π : Equiv.Perm (Fin (Block v)))
    (h : ℕ) (k : LeafPads (Block v) h) (r : TreeReports (Block v) h) :
    let p := fun _ : Fin (Block v) => false
    let keys := distillationTreePadEquiv p h k
    let d := decodeTreeGadgetReports h keys.2 r
    let V := trapZeroPlaintextSpace v π
    let s := logicalNormalization v * plusTrapAmplitude (7 ^ v)
    ∃ c : ℂ, ‖c‖ = ‖honestTreeReportAmplitude V s h d‖ ∧
      honestPaddedZeroTree π h k r = c • (wordPadMatrix keys.1 *ᵥ trapZeroPlaintextAmplitudes v π) := by
  dsimp only
  let p := fun _ : Fin (Block v) => false
  let ideal := trapZeroPlaintextAmplitudes v π
  let V := trapZeroPlaintextSpace v π
  let s := logicalNormalization v * plusTrapAmplitude (7 ^ v)
  induction h with
  | zero =>
    refine ⟨1, rfl, ?_⟩
    rw [one_smul]
    rfl
  | succ h ih =>
    let keys := fun j : Fin 4 => distillationTreePadEquiv p h (k j)
    let live := fun j : Fin 4 => (keys j).1
    let updated := distillationMixedKeySplit p live
    let d := fun j : Fin 4 => decodeTreeGadgetReports h (keys j).2 (r.1 j)
    let dr := decodeGadgetReport updated.2 r.2
    choose c hc he using (fun j : Fin 4 => ih (k j) (r.1 j))
    let seed := fun x : Copies (Block v) => ∏ j : Fin 4, ideal (x j) * c j
    have hSeed : (fun x : Copies (Block v) => ∏ j : Fin 4, honestPaddedZeroTree π h (k j) (r.1 j) (x j)) =
        pauliCopies (fun j => (live j).1) (fun j => (live j).2) seed := by
      funext x
      rw [pauliCopies, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      have hj := congrFun (he j) (x j)
      simp only [Pi.smul_apply, smul_eq_mul, wordPadMatrix_apply] at hj
      change _ = c j * (PauliBinary.sign ((live j).2 ⬝ᵥ (x j + (live j).1)) *
        ideal (x j + (live j).1)) at hj
      change _ = PauliBinary.sign ((live j).2 ⬝ᵥ (x j + (live j).1)) *
        (ideal (x j + (live j).1) * c j)
      exact hj.trans (by ac_rfl)
    obtain ⟨a, ha, haEq⟩ := acceptedDistillationPadded_factor p (strictOrdinaryZero π) live seed r.2
    let coeff := (∏ j, c j) * honestReportAmplitude V s dr
    refine ⟨a * coeff, ?_, ?_⟩
    · change ‖a * coeff‖ = ‖(∏ j, honestTreeReportAmplitude V s h (d j)) * honestReportAmplitude V s dr‖
      simp only [coeff, norm_mul, ha, one_mul, norm_prod, hc]
      rfl
    · have hk : (distillationTreePadEquiv (fun _ : Fin (Block v) => false) (h+1) k).1 = updated.1 := rfl
      rw [honestPaddedZeroTree, hk, hSeed, haEq]
      have hNode := ordinaryNode_ideal π c dr
      rw [hNode, Matrix.mulVec_smul, smul_smul]

/-- An ordinary trap-zero tree accepts with certainty for each fixed initial
key assignment and returns the exact updated initialization ciphertext. -/
theorem honestPaddedZeroTree_output {v : ℕ} (π : Equiv.Perm (Fin (Block v)))
    (h : ℕ) (k : LeafPads (Block v) h) :
    let p := fun _ : Fin (Block v) => false
    let keys := distillationTreePadEquiv p h k
    let out := honestPaddedZeroTree π h k
    let target := wordPadMatrix keys.1 *ᵥ trapZeroPlaintextAmplitudes v π
    (∑ r : TreeReports (Block v) h, vectorWeight (out r)) = 1 ∧
      ∀ u y, (∑ r : TreeReports (Block v) h, out r u * star (out r y)) = target u * star (target y) := by
  dsimp only
  let p := fun _ : Fin (Block v) => false
  let keys := distillationTreePadEquiv p h k
  let out := honestPaddedZeroTree π h k
  let target := wordPadMatrix keys.1 *ᵥ trapZeroPlaintextAmplitudes v π
  let V := trapZeroPlaintextSpace v π
  let s := logicalNormalization v * plusTrapAmplitude (7 ^ v)
  let d := decodeTreeGadgetReports h keys.2
  choose c hc he using (fun r => honestPaddedZeroTree_factor π h k r)
  have hNorm : vectorWeight (cssAmplitudes V s) = 1 :=
    (congrArg vectorWeight (trapZeroPlaintextAmplitudes_css v π)).symm.trans
      (trapZeroPlaintext_normalized v π)
  have hCoeffs : (∑ r, ‖c r‖ ^ 2) = 1 := by
    calc
      _ = ∑ r, ‖honestTreeReportAmplitude V s h (d r)‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ => congrArg (fun t : ℝ => t ^ 2) (hc r)
      _ = 1 := (Equiv.sum_comp d (fun r => ‖honestTreeReportAmplitude V s h r‖ ^ 2)).trans
        (honestTreeReportAmplitude_weight V s hNorm h)
  have hWeight : vectorWeight target = 1 :=
    (wordPad_weight keys.1 _).trans (trapZeroPlaintext_normalized v π)
  have hBranch (r : TreeReports (Block v) h) : out r = c r • target := he r
  refine ⟨?_, fun u y => ?_⟩
  · calc
      _ = ∑ r, ‖c r‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        change vectorWeight (out r) = _
        rw [hBranch]
        change (∑ x, ‖(c r • target) x‖ ^ 2) = _
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
        change ‖c r‖ ^ 2 * vectorWeight target = ‖c r‖ ^ 2
        rw [hWeight, mul_one]
      _ = 1 := hCoeffs
  · calc
      _ = ∑ r, ((‖c r‖ ^ 2 : ℝ) : ℂ) * (target u * star (target y)) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        change out r u * star (out r y) = _
        rw [hBranch]
        have hScalar : c r * star (c r) = ((‖c r‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [Pi.smul_apply, smul_eq_mul, star_mul, ← hScalar]
        ac_rfl
      _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, hCoeffs, Complex.ofReal_one, one_mul]

end QSampVerif.Distillation


