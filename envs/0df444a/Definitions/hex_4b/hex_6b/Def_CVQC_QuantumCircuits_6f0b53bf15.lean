-- Prove2me | Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
-- name    : CVQC_QuantumCircuits_6f0b53bf15
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:02:15.828221+00:00
-- url     : https://prove2.me/theorems/4b6b4d98-7866-5038-ade3-89ccf8de0d71
-- title:
--   Section 11 Honest Initialization
-- statement:
--   - **Section 11 Honest Initialization.** One ideal bank branch, retaining every individual raw report. The index may contain ordinary roots and gadget roots with different register types.
--   - **Section 11 Zero Encoding.** The zero root used by the original tree is the single-block trap encoding of the logical zero used by the authenticated gate identities.
--   - **Honest Authenticated Hadamard.** The ideal single-qubit H may act on a data qubit entangled with arbitrary retained registers.
--   - **Honest Authenticated Register.** Simultaneously trap-encode and pad every logical qubit, with arbitrary entanglement among data, work, spare registers and reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_Section11HonestInitialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_Section11HonestInitialization.lean), [Lem_QSampVerif_Section11ZeroEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_Section11ZeroEncoding.lean), [Lem_QSampVerif_HonestAuthenticatedHadamard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestAuthenticatedHadamard.lean), [Lem_QSampVerif_HonestAuthenticatedRegister](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestAuthenticatedRegister.lean), [Lem_QSampVerif_AuthenticatedBellPacketFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedBellPacketFactor.lean), [Lem_QSampVerif_AuthenticatedRegisterReadFrame](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedRegisterReadFrame.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_Section11HonestInitialization.lean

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

import Definitions.hex_8b.hex_82.Def_CVQC_Cryptography_2682625586
import Definitions.hex_39.hex_f6.Def_CVQC_Authentication_631afe3e63
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_0f.hex_6c.Def_CVQC_Authentication_56177f1584


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_Section11HonestInitialization


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms Distillation
open scoped Matrix

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Block (v : ℕ) := 3 * 7 ^ v
private abbrev cvqcPrivate1_Key (n : ℕ) := cvqcPrivate1_Word n × cvqcPrivate1_Word n

/-- One ideal bank branch, retaining every individual raw report. The index
may contain ordinary roots and gadget roots with different register types. -/
noncomputable def bankBranch {I : Type*} [Fintype I] {R A : I → Type*}
    (branch : ∀ i, R i → A i → ℂ) (raw : ∀ i, R i) (x : ∀ i, A i) : ℂ :=
  ∏ i, branch i (raw i) (x i)

/-- Disjoint honest resource trees compose by tensor product, with the original
root pad and private gadget order permitted in each factor. -/
theorem honestBank_dyad {I : Type*} [Fintype I] [DecidableEq I] {R A : I → Type*} [∀ i, Fintype (R i)]
    (branch : ∀ i, R i → A i → ℂ) (ideal : ∀ i, A i → ℂ)
    (h : ∀ i x y, (∑ raw, branch i raw x * star (branch i raw y)) = ideal i x * star (ideal i y))
    (x y : ∀ i, A i) :
    (∑ raw, bankBranch branch raw x * star (bankBranch branch raw y)) =
      (∏ i, ideal i (x i)) * star (∏ i, ideal i (y i)) := by
  simp only [bankBranch, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i raw => branch i raw (x i) * star (branch i raw (y i)))).symm.trans
    (Finset.prod_congr rfl fun i _ => h i (x i) (y i))

/-- Every branch of a bank keeps its original raw outcome. The total accepted
mass is one when every independent honest resource trial has total mass one. -/
theorem honestBank_mass {I : Type*} [Fintype I] [DecidableEq I] {R A : I → Type*}
    [∀ i, Fintype (R i)] [∀ i, Fintype (A i)] (branch : ∀ i, R i → A i → ℂ)
    (h : ∀ i, (∑ raw, ∑ x, ‖branch i raw x‖ ^ 2) = 1) :
    (∑ raw, ∑ x, ‖bankBranch branch raw x‖ ^ 2) = 1 := by
  simp only [bankBranch, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ i, ∑ raw, ∑ x, ‖branch i raw x‖ ^ 2 := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun raw _ => ?_
      exact (Fintype.prod_sum (fun i x => ‖branch i (raw i) x‖ ^ 2)).symm
    _ = _ := by simp only [h, Finset.prod_const_one]

/-- Reorder the ordinary resource bank into used roots and remaining roots,
preserving the verifier's actual injective assignment. -/
noncomputable def selectedBankSplit {rows bank : ℕ} (choose : Fin rows ↪ Fin bank) :
    Fin rows ⊕ {j : Fin bank // j ∉ Set.range choose} ≃ Fin bank :=
  ((Equiv.ofInjective choose choose.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl fun j => j ∈ Set.range choose)

@[simp] theorem selectedBankSplit_chosen {rows bank : ℕ} (choose : Fin rows ↪ Fin bank) (i : Fin rows) :
    selectedBankSplit choose (.inl i) = choose i := rfl

@[simp] theorem selectedBankSplit_remaining {rows bank : ℕ} (choose : Fin rows ↪ Fin bank)
    (j : {j : Fin bank // j ∉ Set.range choose}) :
    selectedBankSplit choose (.inr j) = j.1 := rfl

theorem selectedBank_factor {rows bank : ℕ} (choose : Fin rows ↪ Fin bank) {A : Type*}
    (root : Fin bank → A → ℂ) (kept : Fin rows → A)
    (rest : {j : Fin bank // j ∉ Set.range choose} → A) :
    (∏ j, root j (Sum.elim kept rest ((selectedBankSplit choose).symm j))) =
      (∏ i, root (choose i) (kept i)) * (∏ j, root j.1 (rest j)) := by
  classical
  rw [← Equiv.prod_comp (selectedBankSplit choose)]
  simp [Fintype.prod_sum_type]

/-- Tracing unassigned roots and all other disjoint resource states leaves the
original selected root dyad on the ordered computation/work register. -/
theorem honestBank_select {rows bank : ℕ} (choose : Fin rows ↪ Fin bank)
    {A T : Type*} [Fintype A] [Fintype T] (ideal : Fin bank → A → ℂ) (other : T → ℂ)
    (hOrd : ∀ j, (∑ x, ‖ideal j x‖ ^ 2) = 1) (hOther : (∑ q, ‖other q‖ ^ 2) = 1)
    (x y : Fin rows → A) :
    let kept := fun x : Fin rows → A => ∏ i, ideal (choose i) (x i)
    let remaining := fun z : {j : Fin bank // j ∉ Set.range choose} → A => ∏ j, ideal j.1 (z j)
    let full := fun x z q => kept x * remaining z * other q
    (∑ z, ∑ q, full x z q * star (full y z q)) = kept x * star (kept y) := by
  dsimp only
  let k := fun x : Fin rows → A => ∏ i, ideal (choose i) (x i)
  let rem := fun z : {j : Fin bank // j ∉ Set.range choose} → A => ∏ j, ideal j.1 (z j)
  have hRem : (∑ z, ‖rem z‖ ^ 2) = 1 := by
    simp only [rem, norm_prod, ← Finset.prod_pow]
    exact (Fintype.prod_sum (fun (j : {j : Fin bank // j ∉ Set.range choose}) z => ‖ideal j.1 z‖ ^ 2)).symm.trans
      (by simp only [hOrd, Finset.prod_const_one])
  have hConj (a : ℂ) : a * star a = (‖a‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hFactor (z : {j : Fin bank // j ∉ Set.range choose} → A) (q : T) :
      (k x * rem z * other q) * star (k y * rem z * other q) =
        (k x * star (k y)) * ((‖rem z‖ ^ 2 : ℝ) * (‖other q‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hConj (rem z), ← hConj (other q), star_mul, star_mul]
    ac_rfl
  change (∑ z, ∑ q, (k x * rem z * other q) * star (k y * rem z * other q)) = _
  simp only [hFactor]
  simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum, hOther, Complex.ofReal_one, mul_one]
  rw [← Complex.ofReal_sum, hRem, Complex.ofReal_one, mul_one]

/-- Lift the exact trap pad to the exponents used by the native raw-report
adapter. This is the gate identity `T^4 = Z` on each physical row. -/
def liftTrapPadExponent (x z : ZMod 2) : RealCopyWireKey := (x, 4 * (z.val : ZMod 8))

private theorem cvqcPrivate1_realCopyWirePad_lift (x z : ZMod 2) :
    realCopyWirePad (liftTrapPadExponent x z) = pauliX ^ x.val * pauliZ ^ z.val := by
  obtain hz | hz := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z
  · subst z
    simp [liftTrapPadExponent, realCopyWirePad, padXT]
  · subst z
    have h : (4 * ((1 : ℕ) : ZMod 8)).val = 4 := by decide
    simp only [liftTrapPadExponent, realCopyWirePad, padXT, ZMod.val_one, h, gateT_pow_four_eq_pauliZ, pow_one]

private theorem cvqcPrivate1_binary_zmod_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a

private theorem cvqcPrivate1_realCopyWirePad_lift_entry (a z u y : ZMod 2) :
    realCopyWirePad (liftTrapPadExponent a z) (decide (u = 1)) (decide (y = 1)) =
      if y = u + a then PauliBinary.sign (z * y) else 0 := by
  rw [cvqcPrivate1_realCopyWirePad_lift]
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  obtain rfl | rfl := cvqcPrivate1_binary_zmod_cases a <;>
    obtain rfl | rfl := cvqcPrivate1_binary_zmod_cases z <;>
    obtain rfl | rfl := cvqcPrivate1_binary_zmod_cases u <;>
    obtain rfl | rfl := cvqcPrivate1_binary_zmod_cases y <;>
    simp [h, pauliX, pauliZ, ZMod.val_one, Matrix.mul_apply]

/-- The chart locates the physical wires of every designated authenticated
block inside the existing public computational and work rows. -/
def trapBankRowChart {v rows physical : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate1_Block v) ≃ Fin physical) :
    Qubits physical ≃ (Fin rows → cvqcPrivate1_Word (cvqcPrivate1_Block v)) where
  toFun x i j := (PauliBinary.bitsEquiv physical).symm x (locate (i,j))
  invFun x := PauliBinary.bitsEquiv physical (fun j => x (locate.symm j).1 (locate.symm j).2)
  left_inv x := by simp only [Prod.eta, Equiv.apply_symm_apply]
  right_inv x := by
    funext i j
    simp only [Equiv.symm_apply_apply]

/-- Unflatten the selected root masks in the same physical row chart. -/
def selectedTrapRowKey {v rows physical bank : ℕ} (locate : Fin rows × Fin (cvqcPrivate1_Block v) ≃ Fin physical)
    (choose : Fin rows ↪ Fin bank) (keys : Fin bank → cvqcPrivate1_Key (cvqcPrivate1_Block v)) : Fin physical → RealCopyWireKey :=
  fun j => let k := locate.symm j
    liftTrapPadExponent ((keys (choose k.1)).1 k.2) ((keys (choose k.1)).2 k.2)

private theorem cvqcPrivate1_binaryPhase_prod {n : ℕ} (z y : cvqcPrivate1_Word n) :
    PauliBinary.sign (z ⬝ᵥ y) = ∏ i, PauliBinary.sign (z i * y i) := by
  unfold dotProduct
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, PauliBinary.sign_add, ih]

private theorem cvqcPrivate1_maskedBitProduct {n : ℕ} (k : cvqcPrivate1_Key n) (u y : cvqcPrivate1_Word n) :
    (∏ j, if y j = u j + k.1 j then PauliBinary.sign (k.2 j * y j) else 0) =
      wordPadMatrix k u y := by
  rw [wordPadMatrix_entry]
  by_cases h : y = u + k.1
  · rw [if_pos h, cvqcPrivate1_binaryPhase_prod]
    exact Finset.prod_congr rfl (fun j _ => if_pos (congrFun h j))
  · rw [if_neg h]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- The concrete selected trap-block pads and the per-row pad of the raw-report
adapter are the same physical matrix, also on entangled inputs. -/
theorem selectedTrapRowKey_matrix {v rows physical bank : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate1_Block v) ≃ Fin physical) (choose : Fin rows ↪ Fin bank)
    (keys : Fin bank → cvqcPrivate1_Key (cvqcPrivate1_Block v)) :
    let chart := trapBankRowChart locate
    realCopyRowPad (selectedTrapRowKey locate choose keys) =
      (rowTensor (fun i => wordPadMatrix (keys (choose i)))).submatrix chart chart := by
  dsimp only
  let chart := trapBankRowChart locate
  let ks := selectedTrapRowKey locate choose keys
  ext u y
  change (∏ j, realCopyWirePad (ks j) (u j) (y j)) =
    ∏ i, wordPadMatrix (keys (choose i)) (chart u i) (chart y i)
  rw [← Equiv.prod_comp locate (fun j => realCopyWirePad (ks j) (u j) (y j)), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have hChart (s : Qubits physical) (j : Fin (cvqcPrivate1_Block v)) :
      decide (chart s i j = 1) = s (locate (i,j)) := by
    exact congrFun ((PauliBinary.bitsEquiv physical).apply_symm_apply s) (locate (i,j))
  simp only [ks, selectedTrapRowKey, Equiv.symm_apply_apply, ← hChart u, ← hChart y,
    cvqcPrivate1_realCopyWirePad_lift_entry]
  exact cvqcPrivate1_maskedBitProduct (keys (choose i)) (chart u i) (chart y i)

/-- The plaintext state of the selected initialized data, work, and spare
blocks, expressed in the adapter's physical row chart. -/
noncomputable def selectedTrapZeroInput {v rows physical : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate1_Block v) ≃ Fin physical) (π : Equiv.Perm (Fin (cvqcPrivate1_Block v))) :
    Qubits physical → ℂ :=
  fun x => ∏ i, trapZeroPlaintextAmplitudes v π (trapBankRowChart locate x i)

/-- The original selected root ciphertexts are exactly the initialized
plaintext tensor with the adapter's lifted, physically ordered row pad. -/
theorem selectedTrapZeroInput_ciphertext {v rows physical bank : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate1_Block v) ≃ Fin physical) (choose : Fin rows ↪ Fin bank)
    (π : Equiv.Perm (Fin (cvqcPrivate1_Block v))) (keys : Fin bank → cvqcPrivate1_Key (cvqcPrivate1_Block v)) (x : Qubits physical) :
    (realCopyRowPad (selectedTrapRowKey locate choose keys) *ᵥ selectedTrapZeroInput locate π) x =
      ∏ i, (wordPadMatrix (keys (choose i)) *ᵥ trapZeroPlaintextAmplitudes v π) (trapBankRowChart locate x i) := by
  rw [selectedTrapRowKey_matrix]
  let chart := trapBankRowChart locate
  let state := trapZeroPlaintextAmplitudes v π
  change (∑ y : Qubits physical, (∏ i, wordPadMatrix (keys (choose i)) (chart x i) (chart y i)) *
    (∏ i, state (chart y i))) = _
  simp only [← Finset.prod_mul_distrib]
  let f := fun y : Fin rows → cvqcPrivate1_Word (cvqcPrivate1_Block v) =>
    ∏ i, wordPadMatrix (keys (choose i)) (chart x i) (y i) * state (y i)
  change (∑ y, f (chart y)) = _
  rw [Equiv.sum_comp chart f]
  exact (Fintype.prod_sum (fun i y => wordPadMatrix (keys (choose i)) (chart x i) y * state y)).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_Section11ZeroEncoding


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms Distillation
open scoped Matrix

private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Block (v : ℕ) := 3 * 7 ^ v

/-- The zero root used by the original tree is the single-block trap encoding
of the logical zero used by the authenticated gate identities. -/
theorem trapZeroAmplitudes_eq_encodeWithTraps (v : ℕ) (x : cvqcPrivate2_Word (cvqcPrivate2_Block v)) :
    trapZeroAmplitudes v x =
      TrapCode.encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)
        (x ∘ finProdFinEquiv) () := by
  classical
  have hTrap : TrapCode.zeroTraps (x ∘ finProdFinEquiv) ↔ trapBlock x 1 = 0 := by
    exact ⟨fun h => funext h, fun h => congrFun h⟩
  unfold trapZeroAmplitudes TrapCode.encodeWithTraps
  have hData : TrapCode.dataPart (x ∘ finProdFinEquiv) = trapBlock x 0 := rfl
  have hPlus : TrapCode.plusTrapScale (Fin (7 ^ v)) = plusTrapAmplitude (7 ^ v) := by
    simp [TrapCode.plusTrapScale, plusTrapAmplitude]
  rw [hData, hPlus]
  by_cases h : trapBlock x 1 = 0
  · rw [if_pos h, if_pos (hTrap.mpr h)]
    simp [mul_comm]
  · rw [if_neg h, if_neg (hTrap.not.mpr h)]
    simp

/-- The concrete trap encoding embedding before the final Pauli pad. -/
noncomputable def trapBlockEncodingMatrix (v : ℕ) (π : Equiv.Perm (Fin (cvqcPrivate2_Block v))) :
    Matrix (cvqcPrivate2_Word (cvqcPrivate2_Block v)) Bool ℂ :=
  Matrix.of fun x b => TrapCode.encodeWithTraps v (fun a (_ : Unit) => if a = b then 1 else 0)
    ((trapUnpermute π x) ∘ finProdFinEquiv) ()

theorem trapBlockEncodingMatrix_apply (v : ℕ) (π : Equiv.Perm (Fin (cvqcPrivate2_Block v))) (ψ : Bool → ℂ)
    (x : cvqcPrivate2_Word (cvqcPrivate2_Block v)) :
    (trapBlockEncodingMatrix v π *ᵥ ψ) x =
      TrapCode.encodeWithTraps v (fun b (_ : Unit) => ψ b) ((trapUnpermute π x) ∘ finProdFinEquiv) () := by
  classical
  unfold trapBlockEncodingMatrix
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, TrapCode.encodeWithTraps, Fintype.sum_bool]
  split
  · simp
    ring
  · simp

theorem trapBlockEncodingMatrix_preserves_weight (v : ℕ) (π : Equiv.Perm (Fin (cvqcPrivate2_Block v))) (ψ : Bool → ℂ) :
    (∑ x, ‖(trapBlockEncodingMatrix v π *ᵥ ψ) x‖ ^ 2) = ∑ b, ‖ψ b‖ ^ 2 := by
  let chart : cvqcPrivate2_Word (cvqcPrivate2_Block v) ≃ TrapCode.Block (Fin (7^v)) :=
    (trapUnpermute π).toEquiv.trans (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _))
  simp only [trapBlockEncodingMatrix_apply]
  let f := fun x : TrapCode.Block (Fin (7^v)) =>
    ‖TrapCode.encodeWithTraps v (fun b (_ : Unit) => ψ b) x ()‖ ^ 2
  change (∑ x, f (chart x)) = _
  rw [Equiv.sum_comp]
  exact TrapCode.encodeWithTraps_preserves_weight v (fun b (_ : Unit) => ψ b) ()

theorem trapBlockEncodingMatrix_isometry (v : ℕ) (π : Equiv.Perm (Fin (cvqcPrivate2_Block v))) :
    (trapBlockEncodingMatrix v π)ᴴ * trapBlockEncodingMatrix v π = 1 := by
  let E := trapBlockEncodingMatrix v π
  let L := Matrix.toEuclideanLin E
  let I : EuclideanSpace ℂ Bool →ₗᵢ[ℂ] EuclideanSpace ℂ (cvqcPrivate2_Word (cvqcPrivate2_Block v)) :=
    { toLinearMap := L
      norm_map' := fun x => by
        apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact trapBlockEncodingMatrix_preserves_weight v π x.ofLp }
  have h := I.adjoint_comp_self'
  change L.adjoint ∘ₗ L = LinearMap.id at h
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint E] at h
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hx := congrArg (fun f : EuclideanSpace ℂ Bool →ₗ[ℂ] EuclideanSpace ℂ Bool =>
    (f (WithLp.toLp 2 x)).ofLp) h
  exact hx

theorem trapBlockEncodingMatrix_zero (v : ℕ) (π : Equiv.Perm (Fin (cvqcPrivate2_Block v))) (x : cvqcPrivate2_Word (cvqcPrivate2_Block v)) :
    trapBlockEncodingMatrix v π x false = trapZeroPlaintextAmplitudes v π x := by
  have h := trapZeroAmplitudes_eq_encodeWithTraps v (trapUnpermute π x)
  rw [trapZeroPlaintextAmplitudes, Function.comp_apply, h]
  unfold trapBlockEncodingMatrix
  congr 1

/-- The full logical register can be embedded into the same physical row chart
used by the preparation and pad transport theorems. -/
theorem selectedTrapEncoding_isometry {v rows physical : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate2_Block v) ≃ Fin physical) (π : Equiv.Perm (Fin (cvqcPrivate2_Block v))) :
    let Enc := (rowTensor (fun _ : Fin rows => trapBlockEncodingMatrix v π)).submatrix (trapBankRowChart locate) id
    Encᴴ * Enc = 1 := by
  let E := trapBlockEncodingMatrix v π
  let C := rowTensor (fun _ : Fin rows => E)
  have hAdj : Cᴴ = rowTensor (fun _ : Fin rows => Eᴴ) := by
    ext u y
    simp [C, rowTensor, Matrix.conjTranspose_apply, star_prod]
  have hIsometry : Cᴴ * C = 1 := by
    rw [hAdj]
    change rowTensor (fun _ : Fin rows => Eᴴ) * rowTensor (fun _ : Fin rows => E) = 1
    rw [rowTensor_mul]
    simp only [E, trapBlockEncodingMatrix_isometry, rowTensor_one]
  change (C.submatrix (trapBankRowChart locate) id)ᴴ * C.submatrix (trapBankRowChart locate) id = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hIsometry]
  rfl

/-- The selected physical initialization is the tensor trap-code encoding of
the exact all-zero logical input, including the assigned work registers. -/
theorem selectedTrapZeroInput_encoded {v rows physical : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate2_Block v) ≃ Fin physical) (π : Equiv.Perm (Fin (cvqcPrivate2_Block v))) :
    selectedTrapZeroInput locate π =
      (rowTensor (fun _ : Fin rows => trapBlockEncodingMatrix v π) *ᵥ zeroState rows) ∘
        trapBankRowChart locate := by
  funext x
  change (∏ i, trapZeroPlaintextAmplitudes v π (trapBankRowChart locate x i)) =
      ∑ y : Qubits rows, (∏ i, trapBlockEncodingMatrix v π (trapBankRowChart locate x i) (y i)) *
        (if y = (fun _ => false) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    trapBlockEncodingMatrix_zero]

theorem selectedTrapZeroInput_normalized {v rows physical : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate2_Block v) ≃ Fin physical) (π : Equiv.Perm (Fin (cvqcPrivate2_Block v))) :
    (∑ x, ‖selectedTrapZeroInput locate π x‖ ^ 2) = 1 := by
  let f := fun x : Fin rows → cvqcPrivate2_Word (cvqcPrivate2_Block v) => ‖∏ i, trapZeroPlaintextAmplitudes v π (x i)‖ ^ 2
  change (∑ x, f (trapBankRowChart locate x)) = _
  rw [Equiv.sum_comp]
  simp only [f, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin rows) (x : cvqcPrivate2_Word (cvqcPrivate2_Block v)) =>
    ‖trapZeroPlaintextAmplitudes v π x‖ ^ 2)]
  have h : (∑ x, ‖trapZeroPlaintextAmplitudes v π x‖ ^ 2) = 1 := trapZeroPlaintext_normalized v π
  simp [h]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestAuthenticatedHadamard


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

/-- The ideal single-qubit H may act on a data qubit entangled with arbitrary
retained registers. -/
noncomputable def logicalHadamard {Ref : Type*} (ψ : Bool → Ref → ℂ) (o : Bool) (r : Ref) : ℂ :=
  ∑ d, hadamard o d * ψ d r

theorem encryptedTrap_sum {Ref T : Type*} [Fintype T] (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (c : T → ℂ) (ψ : T → Bool → Ref → ℂ) (u : Report v) (r : Ref) :
    (∑ d, c d * encrypt π p (encodeWithTraps v (ψ d)) u r) =
      encrypt π p (encodeWithTraps v (fun b t => ∑ d, c d * ψ d b t)) u r := by
  classical
  unfold encrypt encodeWithTraps
  by_cases hu : zeroTraps (rawZIndex π p u)
  · simp only [if_pos hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    ring
  · simp [hu]

private noncomputable def cvqcPrivate3_hBellPhase (xz : Bool × Bool) : ℂ := if xz.1 && xz.2 then -1 else 1

/-- The unnormalized scalar at the exact raw X/Z report. The measured pad keys
are the original fixed keys updated by the aligned CNOT. -/
noncomputable def authenticatedHadamardCoeff (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q k : Pad (Positions v)) (raw : Report v × Report v) (xz : Bool × Bool) : ℂ :=
  (xBranchScale v (cnotPadUpdate p q).1 raw.1 * zBranchScale v (cnotPadUpdate p q).2 raw.2) *
    (((2 : ℂ)⁻¹ * cvqcPrivate3_hBellPhase xz) * sign (k.z ⬝ᵥ logicalPhysicalMask π xz.1))

/-- The literal physical H magic-state consumption sends no corrective gate
to the prover. The initial gate is the aligned encrypted CNOT, and its first
and second ciphertext registers are measured in X and Z, respectively. -/
noncomputable def authenticatedHadamardBranch {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (raw : Report v × Report v) (out : Report v) (r : Ref) : ℂ :=
  encryptedBell v π input first (hadamardMagicInput v π second ψ) raw (out,r)

private theorem cvqcPrivate3_logicalBell_hadamardMagicInput {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (xz : Bool × Bool) (out : Report v) (r : Ref) :
    logicalBell (hadamardMagicInput v π k ψ) xz (out,r) =
      (((2 : ℂ)⁻¹ * cvqcPrivate3_hBellPhase xz) * sign (k.z ⬝ᵥ logicalPhysicalMask π xz.1)) *
        encrypt π (absorbLogicalFrame π k xz.1 xz.2) (encodeWithTraps v (logicalHadamard ψ)) out r := by
  unfold logicalBell hadamardMagicInput
  rw [encryptedTrap_sum]
  have h (o : Bool) (t : Ref) :
      (∑ d, hadamard xz.1 d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o (xor d xz.2) * ψ d t)) =
        ((2 : ℂ)⁻¹ * cvqcPrivate3_hBellPhase xz) * logicalFrame xz.1 xz.2 (logicalHadamard ψ) o t :=
    logicalBell_hadamardResource ψ xz.1 xz.2 o t
  simp only [mul_assoc] at h
  have he : (fun o t => ∑ d, hadamard xz.1 d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o (xor d xz.2) * ψ d t)) =
      fun o t => ((2 : ℂ)⁻¹ * cvqcPrivate3_hBellPhase xz) * logicalFrame xz.1 xz.2 (logicalHadamard ψ) o t := by
    funext o t
    simpa only [mul_assoc] using h o t
  rw [he, encrypt_encoded_scale, encrypt_encodeWithTraps_frame]
  simp only [mul_assoc]

/-- Exact honest H correctness for every incoming pad and every raw report.
Rejected reports have zero amplitude. An accepted report leaves the ideal H
state under the verifier's exact updated key, with coherent spectators intact. -/
theorem authenticatedHadamardBranch_factor {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (raw : Report v × Report v) (out : Report v) (r : Ref) :
    authenticatedHadamardBranch v π input first second ψ raw out r =
      match decodeBell v π input first raw with
      | none => 0
      | some xz => authenticatedHadamardCoeff v π input first second raw xz *
          encrypt π (absorbLogicalFrame π second xz.1 xz.2)
            (encodeWithTraps v (logicalHadamard ψ)) out r := by
  unfold authenticatedHadamardBranch
  rw [encryptedBell_branch]
  cases h : decodeBell v π input first raw with
  | none => rfl
  | some xz =>
    simp only [cvqcPrivate3_logicalBell_hadamardMagicInput, authenticatedHadamardCoeff, mul_assoc]

/-- Rejected physical reports have zero branch coefficient. -/
noncomputable def authenticatedHadamardScale (v : ℕ) (π : Equiv.Perm (Positions v))
    (input first second : Pad (Positions v)) (raw : Report v × Report v) : ℂ :=
  match decodeBell v π input first raw with
  | none => 0
  | some xz => authenticatedHadamardCoeff v π input first second raw xz

private theorem cvqcPrivate3_hadamardCoeff_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (input first second : Pad (Positions v)) (raw : Report v × Report v) (xz : Bool × Bool) :
    ‖authenticatedHadamardCoeff v π input first second raw xz‖ ^ 2 =
      (1/4 : ℝ) * (‖xBranchScale v (cnotPadUpdate input first).1 raw.1‖ ^ 2 *
        ‖zBranchScale v (cnotPadUpdate input first).2 raw.2‖ ^ 2) := by
  have hSign (b : ZMod 2) : ‖sign b‖ = 1 := by
    by_cases hb : b = 0 <;> simp [sign, hb]
  have hPhase : ‖cvqcPrivate3_hBellPhase xz‖ = 1 := by
    unfold cvqcPrivate3_hBellPhase
    split <;> simp
  simp only [authenticatedHadamardCoeff, norm_mul, norm_inv, Complex.norm_ofNat, hSign, hPhase, mul_one,
    mul_pow, inv_pow]
  ring

/-- Changing the retained receiver key preserves the weight of each
fixed original physical Hadamard reply. -/
theorem authenticatedHadamardScale_receiver_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (input first second other : Pad (Positions v)) (raw : Report v × Report v) :
    ‖authenticatedHadamardScale v π input first second raw‖ ^ 2 =
      ‖authenticatedHadamardScale v π input first other raw‖ ^ 2 := by
  unfold authenticatedHadamardScale
  cases h : decodeBell v π input first raw with
  | none => rfl
  | some b => simp only [cvqcPrivate3_hadamardCoeff_weight]

private theorem cvqcPrivate3_someWeight {Ω : Type*} [Fintype Ω] (d : Ω → Option Bool) (s : Ω → ℂ)
    (h : ∀ b, reportWeight d s b = 1) :
    (∑ r, if (d r).isSome then ‖s r‖^2 else 0) = 2 := by
  classical
  calc
    _ = ∑ r, ∑ b : Bool, if d r = some b then ‖s r‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      cases hd : d r with
      | none => simp
      | some b => simp
    _ = _ := by rw [Finset.sum_comm]; simp only [← reportWeight_eq_sum_ite, h]; norm_num

/-- A physical H consumption has total branch weight exactly one for every
choice of its original ciphertext keys. -/
theorem authenticatedHadamardScale_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (input first second : Pad (Positions v)) :
    (∑ raw, ‖authenticatedHadamardScale v π input first second raw‖ ^ 2) = 1 := by
  classical
  let k := cnotPadUpdate input first
  let dx := decodeRawX (strictDecX (Steane.checks v)) π k.1
  let dz := decodeRawZ (strictDecZ (Steane.checks v)) π k.2
  let X u := if (dx u).isSome then ‖xBranchScale v k.1 u‖ ^ 2 else 0
  let Z w := if (dz w).isSome then ‖zBranchScale v k.2 w‖ ^ 2 else 0
  have hx : (∑ u, X u) = 2 := cvqcPrivate3_someWeight dx _ (xBranchScale_weight v π k.1)
  have hz : (∑ w, Z w) = 2 := cvqcPrivate3_someWeight dz _ (zBranchScale_weight v π k.2)
  have h (u w : Report v) : ‖authenticatedHadamardScale v π input first second (u,w)‖ ^ 2 =
      (1/4 : ℝ) * (X u * Z w) := by
    unfold authenticatedHadamardScale
    change ‖(match (do let x ← dx u; let z ← dz w; pure (x,z)) with
      | none => 0 | some xz => authenticatedHadamardCoeff v π input first second (u,w) xz)‖ ^ 2 = _
    cases he : dx u <;> cases hf : dz w <;>
      simp [he, hf, X, Z, k, cvqcPrivate3_hadamardCoeff_weight]
  rw [Fintype.sum_prod_type]
  simp only [h]
  simp_rw [← Finset.mul_sum, hz, mul_comm (X _)]
  rw [← Finset.mul_sum, hx]
  norm_num

private abbrev cvqcPrivate3_FlatWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

/-- The canonical flattening used by the Section 11 row chart is the same
physical register as the indexed trap-code block in the H instrument. -/
def flatTrapReport {v : ℕ} (r : Report v) : cvqcPrivate3_FlatWord v :=
  r ∘ (finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)).symm

def flatTrapPermutation {v : ℕ} (π : Equiv.Perm (Positions v)) : Equiv.Perm (Fin (3 * 7 ^ v)) :=
  let e : Positions v ≃ Fin (3 * 7 ^ v) := finProdFinEquiv
  (e.symm.trans π).trans e

private theorem cvqcPrivate3_flatTrapReport_dot {v : ℕ} (a b : Report v) :
    flatTrapReport a ⬝ᵥ flatTrapReport b = a ⬝ᵥ b :=
  Equiv.sum_comp (finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)).symm (fun i => a i * b i)

/-- The physical ciphertext vector used by the H primitive is exactly the
Section 11 encoding embedding and product Pauli pad on its selected block. -/
theorem encrypt_encodeWithTraps_flat {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ) (raw : Report v) (r : Ref) :
    encrypt π k (encodeWithTraps v ψ) raw r =
      (Distillation.wordPadMatrix (flatTrapReport k.x,flatTrapReport k.z) *ᵥ
        (trapBlockEncodingMatrix v (flatTrapPermutation π) *ᵥ (fun b => ψ b r))) (flatTrapReport raw) := by
  rw [Distillation.wordPadMatrix_apply, trapBlockEncodingMatrix_apply]
  change sign (k.z ⬝ᵥ (raw + k.x)) * encodeWithTraps v ψ (rawZIndex π k raw) r =
    sign (flatTrapReport k.z ⬝ᵥ flatTrapReport (raw + k.x)) * _
  rw [cvqcPrivate3_flatTrapReport_dot]
  congr 1
  let e : Positions v ≃ Fin (3 * 7 ^ v) := finProdFinEquiv
  have h : Distillation.trapUnpermute (flatTrapPermutation π) (flatTrapReport (raw + k.x)) ∘
      (finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)) = rawZIndex π k raw := by
    funext i
    change (raw + k.x) (e.symm (e (π (e.symm (e i))))) = (raw + k.x) (π i)
    rw [e.symm_apply_apply, e.symm_apply_apply]
  change encodeWithTraps v ψ (rawZIndex π k raw) r = encodeWithTraps v (fun b (_ : Unit) => ψ b r)
    (Distillation.trapUnpermute (flatTrapPermutation π) (flatTrapReport (raw + k.x)) ∘ e) ()
  rw [h]
  rfl

/-- The encoded Hadamard magic pair, with its two actual input pads and shared
trap permutation. -/
noncomputable def encryptedHadamardResource (v : ℕ) (π : Equiv.Perm (Positions v))
    (first second : Pad (Positions v)) (a b : Report v) : ℂ :=
  encryptPair π first second (attachTrapsPair (steanePairAmplitude v
    (fun ij (_ : Unit) => Distillation.hadamardPair ij.1 ij.2))) a b ()

/-- The resource used by evaluation has exactly the plaintext amplitudes of
the physical pair produced by distillation, before its two pads. -/
theorem encryptedHadamardResource_from_distillation (v : ℕ) (π : Equiv.Perm (Positions v))
    (first second : Pad (Positions v)) (a b : Report v) :
    encryptedHadamardResource v π first second a b =
      encryptPair π first second
        (fun x y (_ : Unit) => Distillation.trapHadamardAmplitudes v
          (Distillation.pairJoin ![flatTrapReport x, flatTrapReport y])) a b () := by
  classical
  unfold encryptedHadamardResource
  congr 1
  funext x y r
  have hDataX : dataPart x = Distillation.trapBlock (flatTrapReport x) 0 := by
    funext i
    simp [dataPart, flatTrapReport, Distillation.trapBlock]
  have hDataY : dataPart y = Distillation.trapBlock (flatTrapReport y) 0 := by
    funext i
    simp [dataPart, flatTrapReport, Distillation.trapBlock]
  have hZeroX : zeroTraps x ↔ Distillation.trapBlock (flatTrapReport x) 1 = 0 := by
    rw [zeroTraps_iff]
    have h : zeroPart x = Distillation.trapBlock (flatTrapReport x) 1 := by
      funext i
      simp [zeroPart, flatTrapReport, Distillation.trapBlock]
    rw [h]
  have hZeroY : zeroTraps y ↔ Distillation.trapBlock (flatTrapReport y) 1 = 0 := by
    rw [zeroTraps_iff]
    have h : zeroPart y = Distillation.trapBlock (flatTrapReport y) 1 := by
      funext i
      simp [zeroPart, flatTrapReport, Distillation.trapBlock]
    rw [h]
  have hScale : plusTrapScale (Fin (7 ^ v)) = Distillation.plusTrapAmplitude (7 ^ v) := by
    simp [plusTrapScale, Distillation.plusTrapAmplitude]
  rw [Distillation.trapHadamardAmplitudes_eq_encoded]
  simp only [Distillation.pairBlock_pairJoin, Matrix.cons_val_zero, Matrix.cons_val_one, attachTrapsPair,
    steanePairAmplitude_apply, hDataX, hDataY, hZeroX, hZeroY, hScale, Distillation.framedTrapLogical]
  by_cases hx : Distillation.trapBlock (flatTrapReport x) 1 = 0
  · by_cases hy : Distillation.trapBlock (flatTrapReport y) 1 = 0
    · simp [hx, hy]
      ring
    · simp [hx, hy]
  · simp [hx]

private theorem cvqcPrivate3_hadamardMagicInput_factors {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (second : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (i j : Bool) (c : Report v) (r : Ref) :
    hadamardMagicInput v π second ψ (i,j) (c,r) =
      ψ i r * encrypt π second (encodeWithTraps v (fun o (_ : Unit) => Distillation.hadamardPair j o)) c () := by
  rw [hadamardMagicInput_eq_pair]
  change encrypt π second (encodeWithTraps v (fun o (_ : Unit) => Distillation.hadamardPair j o * ψ i r)) c () = _
  simp only [mul_comm _ (ψ i r), encrypt_encoded_scale]

/-- The three-register Bell input in the evaluation formula is physically the
selected data ciphertext and a separate honest distilled H pair. The data
may already be entangled with every retained spectator. -/
theorem authenticatedHadamardInput_factors {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v))
    (ψ : Bool → Ref → ℂ) (a b c : Report v) (r : Ref) :
    encryptPair π input first (attachTrapsPair (steanePairAmplitude v (hadamardMagicInput v π second ψ))) a b (c,r) =
      encrypt π input (encodeWithTraps v ψ) a r * encryptedHadamardResource v π first second b c := by
  rw [encryptPair_attachTrapsPair]
  change encrypt π input (encodeWithTraps v (fun i (_ : Unit) =>
    encrypt π first (encodeWithTraps v (fun j (_ : Unit) => hadamardMagicInput v π second ψ (i,j) (c,r))) b ())) a () = _
  simp only [cvqcPrivate3_hadamardMagicInput_factors, encrypt_encoded_scale]
  unfold encryptedHadamardResource
  rw [encryptPair_attachTrapsPair]
  let μ := encrypt π first (encodeWithTraps v (fun j (_ : Unit) =>
    encrypt π second (encodeWithTraps v (fun o (_ : Unit) => Distillation.hadamardPair j o)) c ())) b ()
  change encrypt π input (encodeWithTraps v (fun i (_ : Unit) => ψ i r * μ)) a () =
    encrypt π input (encodeWithTraps v (fun i (_ : Unit) => ψ i r)) a () * μ
  simp only [mul_comm _ μ, encrypt_encoded_scale]

/-- The honest H branch is literally a transversal CNOT on the actual three
input ciphertexts, then the physical X and Z measurements on the two consumed
blocks. The second endpoint survives under its updated Pauli frame. -/
theorem authenticatedHadamardBranch_physical {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (raw : Report v × Report v) (out : Report v) (r : Ref) :
    authenticatedHadamardBranch v π input first second ψ raw out r =
      fourier (fun a (br : Report v × Ref) => cnot (fun x y (sr : Report v × Ref) =>
        encrypt π input (encodeWithTraps v ψ) x sr.2 * encryptedHadamardResource v π first second y sr.1)
        a br.1 (out,br.2)) raw.1 (raw.2,r) := by
  unfold authenticatedHadamardBranch encryptedBell
  have h (a : Report v) (br : Report v × Ref) :
      cnot (encryptPair π input first (attachTrapsPair (steanePairAmplitude v (hadamardMagicInput v π second ψ))))
        a br.1 (out, br.2) = encrypt π input (encodeWithTraps v ψ) a br.2 *
          encryptedHadamardResource v π first second (br.1 + a) out :=
    authenticatedHadamardInput_factors v π input first second ψ a (br.1 + a) out br.2
  change fourier (fun a br => cnot (encryptPair π input first
    (attachTrapsPair (steanePairAmplitude v (hadamardMagicInput v π second ψ)))) a br.1 (out,br.2))
    raw.1 (raw.2,r) = fourier (fun a br => encrypt π input (encodeWithTraps v ψ) a br.2 *
      encryptedHadamardResource v π first second (br.1 + a) out) raw.1 (raw.2,r)
  simp only [h]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestAuthenticatedRegister


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

abbrev RegisterKeys (v n : ℕ) := Fin n → Pad (Positions v)
abbrev RegisterBasis (v n : ℕ) := Fin n → Report v

/-- One basis column of the physical authenticated encoding. -/
noncomputable def cipherBasis (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (b : Bool) (a : Report v) : ℂ :=
  encrypt π k (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0)) a ()

/-- Simultaneously trap-encode and pad every logical qubit, with arbitrary
entanglement among data, work, spare registers and reference. -/
noncomputable def encodeRegister {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  ∑ b : Qubits n, (∏ j, cipherBasis v π (k j) (b j) (a j)) * ψ b r

theorem cipherBasis_sum (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (a : Report v) (φ : Bool → ℂ) :
    (∑ b, cipherBasis v π k b a * φ b) = encrypt π k (encodeWithTraps v (fun b (_ : Unit) => φ b)) a () := by
  unfold cipherBasis
  simp only [mul_comm _ (φ _)]
  rw [encryptedTrap_sum]
  congr 1
  funext b r
  simp [mul_ite]

abbrev Off {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i}

def splitAt {n : ℕ} (i : Fin n) (A : Type*) : (Fin n → A) ≃ A × (Off i → A) :=
  Equiv.funSplitAt i A

theorem splitAt_symm_same {n : ℕ} (i : Fin n) {A : Type*} (a : A) (off : Off i → A) :
    (splitAt i A).symm (a,off) i = a := by
  simp [splitAt, Equiv.funSplitAt, Equiv.piSplitAt]

theorem splitAt_symm_off {n : ℕ} (i : Fin n) {A : Type*} (a : A)
    (off : Off i → A) (j : Off i) :
    (splitAt i A).symm (a,off) j.1 = off j := by
  simp [splitAt, Equiv.funSplitAt, Equiv.piSplitAt, j.2]

theorem splitAt_update {n : ℕ} (i : Fin n) {A : Type*} (a : Fin n → A) (b : A) :
    Function.update a i b = (splitAt i A).symm (b,fun j => a j.1) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self, splitAt_symm_same]
  · exact (Function.update_of_ne h b a).trans (splitAt_symm_off i b (fun s : Off i => a s.1) ⟨j,h⟩).symm

private theorem cvqcPrivate4_prod_splitAt {n : ℕ} (i : Fin n) (f : Fin n → ℂ) :
    (∏ j, f j) = f i * ∏ j : Off i, f j.1 := by
  rw [Fintype.prod_eq_mul_prod_compl i]
  congr 1
  exact Finset.prod_subtype _ (by simp) f

/-- Contract every untouched encoded block with its own physical label while
leaving the selected logical qubit untouched. The other physical ciphertext
blocks remain in the reference of the selected gate. -/
noncomputable def focusEncodedRegister {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ)
    (b : Bool) (ar : (Off i → Report v) × Ref) : ℂ :=
  ∑ s : Off i → Bool, (∏ j, cipherBasis v π (k j.1) (s j) (ar.1 j)) *
    ψ ((splitAt i Bool).symm (b,s)) ar.2

theorem encodeRegister_focus {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k ψ a r =
      encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ))
        (a i) ((fun j : Off i => a j.1), r) := by
  classical
  unfold encodeRegister
  rw [← Equiv.sum_comp (splitAt i Bool).symm, Fintype.sum_prod_type]
  let ar := ((fun j : Off i => a j.1), r)
  rw [← show encrypt π (k i) (encodeWithTraps v (fun b (_ : Unit) =>
      focusEncodedRegister v n π k i ψ b ar)) (a i) () =
      encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ)) (a i) ar from rfl]
  rw [← cipherBasis_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [focusEncodedRegister, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [cvqcPrivate4_prod_splitAt i]
  simp only [splitAt_symm_same, splitAt_symm_off, ar, mul_assoc]

/-- The target action of an H instruction at one logical address. -/
noncomputable def logicalHadamardAt {Ref : Type*} {n : ℕ} (i : Fin n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits n) (r : Ref) : ℂ :=
  ∑ b, hadamard (x i) b * ψ (Function.update x i b) r

/-- Keep the spectator encoding while applying H on the focused logical wire. -/
theorem focusEncodedRegister_hadamard {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ) :
    focusEncodedRegister v n π k i (logicalHadamardAt i ψ) =
      logicalHadamard (focusEncodedRegister v n π k i ψ) := by
  classical
  funext o ar
  unfold focusEncodedRegister logicalHadamardAt logicalHadamard
  simp only [splitAt_symm_same, splitAt_update, splitAt_symm_off, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem focusEncodedRegister_update {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (new : Pad (Positions v)) (ψ : Qubits n → Ref → ℂ) :
    focusEncodedRegister v n π (Function.update k i new) i ψ =
      focusEncodedRegister v n π k i ψ := by
  funext b ar
  unfold focusEncodedRegister
  have h (j : Off i) : Function.update k i new j.1 = k j.1 := Function.update_of_ne j.2 new k
  simp only [h]

/-- Literal H consumption at one address of the authenticated register. The
selected block is replaced by the second endpoint of the fresh magic pair. -/
noncomputable def physicalHadamardAt {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (first second : Pad (Positions v)) (raw : Report v × Report v)
    (input : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  fourier (fun x z => input (Function.update a i x) r *
    encryptedHadamardResource v π first second (z + x) (a i)) raw.1 raw.2

/-- Invoke the physical H instruction on the checked tensor trap encoding.
The exact output updates only the instruction's address, retaining the
original outcome and every other authenticated block. -/
theorem physicalHadamardAt_factor {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (first second : Pad (Positions v))
    (raw : Report v × Report v) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    physicalHadamardAt v n π i first second raw (encodeRegister v n π k ψ) a r =
      match decodeBell v π (k i) first raw with
      | none => 0
      | some b => authenticatedHadamardCoeff v π (k i) first second raw b *
          encodeRegister v n π (Function.update k i (absorbLogicalFrame π second b.1 b.2))
            (logicalHadamardAt i ψ) a r := by
  classical
  let ar := ((fun j : Off i => a j.1),r)
  let φ := focusEncodedRegister v n π k i ψ
  have hInput (x : Report v) : encodeRegister v n π k ψ (Function.update a i x) r =
      encrypt π (k i) (encodeWithTraps v φ) x ar := by
    rw [encodeRegister_focus v n π k i, Function.update_self]
    have hOff : (fun j : Off i => (Function.update a i x) j.1) = (fun j : Off i => a j.1) := by
      funext j
      exact Function.update_of_ne j.2 x a
    rw [hOff]
  unfold physicalHadamardAt
  simp only [hInput]
  have hp : authenticatedHadamardBranch v π (k i) first second φ raw (a i) ar =
      fourier (fun x z => encrypt π (k i) (encodeWithTraps v φ) x ar *
        encryptedHadamardResource v π first second (z+x) (a i)) raw.1 raw.2 :=
    authenticatedHadamardBranch_physical v π (k i) first second φ raw (a i) ar
  rw [← hp, authenticatedHadamardBranch_factor]
  cases hb : decodeBell v π (k i) first raw with
  | none => rfl
  | some b =>
    let u := absorbLogicalFrame π second b.1 b.2
    have hOut : encodeRegister v n π (Function.update k i u) (logicalHadamardAt i ψ) a r =
        encrypt π u (encodeWithTraps v (logicalHadamard φ)) (a i) ar := by
      rw [encodeRegister_focus v n π (Function.update k i u) i, Function.update_self,
        focusEncodedRegister_update, focusEncodedRegister_hadamard]
    exact congrArg (authenticatedHadamardCoeff v π (k i) first second raw b * ·) hOut.symm

/-- On real logical amplitudes, the complex gate has the exact H instruction
action used by the target compiler. -/
theorem logicalHadamardAt_real {n : ℕ} (i : Fin n) (ψ : Qubits n → ℝ) (x : Qubits n) :
    logicalHadamardAt i (fun y (_ : Unit) => (ψ y : ℂ)) x () =
      (RealInstr.apply (.h i) ψ x : ℂ) := by
  cases hx : x i <;> simp [logicalHadamardAt, RealInstr.apply, hadamard, hx] <;> ring

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedBellPacketFactor


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

private theorem cvqcPrivate5_cipherBasis_entry (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (a : Report v) (b : Bool) :
    cipherBasis v π p b a = sign (p.z ⬝ᵥ (a + p.x)) *
      if zeroTraps (rawZIndex π p a) then plusTrapScale (Fin (7 ^ v)) *
        (CSS.logicalState v b).ofLp (bitsOfZMod (dataPart (rawZIndex π p a))) else 0 := by
  classical
  unfold cipherBasis encrypt encodeWithTraps
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem encodedPairKernel_eq_tensor (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (a b : Report v) (label : BellLabel) :
    encodedPairKernel v π p q a b label = cipherBasis v π p label.1 a * cipherBasis v π q label.2 b := by
  unfold encodedPairKernel
  rw [cvqcPrivate5_cipherBasis_entry, cvqcPrivate5_cipherBasis_entry, sign_add]
  by_cases ha : zeroTraps (rawZIndex π p a) <;> by_cases hb : zeroTraps (rawZIndex π q b) <;>
    simp only [ha,hb,and_true,and_false,if_true,if_false,mul_zero,zero_mul]
  ring

/-- Label a consumed Bell packet by its original pair number and its left or
right member. This is only a change of basis addresses. -/
def bellPacketBits (N : ℕ) : (Fin N → BellLabel) ≃ (Fin N × Bool → Bool) where
  toFun b p := if p.2 then (b p.1).2 else (b p.1).1
  invFun x i := (x (i,false),x (i,true))
  left_inv b := rfl
  right_inv x := by
    funext p
    rcases p with ⟨i,b⟩
    cases b <;> rfl

abbrev BellResourceSite {I : Type*} {m : ℕ} (readData : Fin m ↪ I) := {i : I // i ∉ Set.range readData}

/-- Separate the selected first-layer upper input sites from all resource
packets, with the audited physical and logical wire order preserved. -/
noncomputable def bellPacketSplit {m N : ℕ} (readData : Fin m ↪ Fin N × Bool) :
    (Fin N → BellLabel) ≃ (Qubits m × (BellResourceSite readData → Bool)) :=
  let E := ((Equiv.ofInjective readData readData.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl fun j => j ∈ Set.range readData)
  (bellPacketBits N).trans ((Equiv.arrowCongr E.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ Bool))

def packetData {A : Type*} {N : ℕ} (left right : Fin N → A) (p : Fin N × Bool) : A :=
  if p.2 then right p.1 else left p.1

/-- The literally supplied data ciphertext factors from a fresh gadget's
encoded resource packets before any physical Bell read. -/
theorem encodeBellPairs_selected_factor {Ref : Type*} {v m N : ℕ} (readData : Fin m ↪ Fin N × Bool)
    (π : Equiv.Perm (Positions v)) (p q : Fin N → Pad (Positions v))
    (ψ : Qubits m → Ref → ℂ) (resource : (BellResourceSite readData → Bool) → Ref → ℂ)
    (raw : Fin N → BellRecord v) (r : Ref) :
    let k := packetData p q
    let a := packetData (fun i => (raw i).1) (fun i => (raw i).2)
    encodeBellPairs v N π p q (fun l t => ψ ((bellPacketSplit readData l).1) t *
      resource ((bellPacketSplit readData l).2) t) raw r =
      encodeRegister v m π (k ∘ readData) ψ (a ∘ readData) r *
        (∑ b : BellResourceSite readData → Bool, (∏ i : BellResourceSite readData, cipherBasis v π (k i.1) (b i) (a i.1)) *
          resource b r) := by
  classical
  dsimp only
  let κ := packetData p q
  let α := packetData (fun i => (raw i).1) (fun i => (raw i).2)
  let E : Fin m ⊕ BellResourceSite readData ≃ Fin N × Bool :=
    ((Equiv.ofInjective readData readData.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl fun j => j ∈ Set.range readData)
  let S := bellPacketSplit readData
  unfold encodeBellPairs encodeRegister
  rw [← Equiv.sum_comp S.symm, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  let l := S.symm (u,z)
  have hs : S l = (u,z) := S.apply_symm_apply (u,z)
  have ha (i : Fin m) : bellPacketBits N l (readData i) = u i :=
    congrFun (congrArg Prod.fst hs) i
  have hb (i : BellResourceSite readData) : bellPacketBits N l i.1 = z i :=
    congrFun (congrArg Prod.snd hs) i
  have hPacket : (∏ i, encodedPairKernel v π (p i) (q i) (raw i).1 (raw i).2 (l i)) =
      (∏ i, cipherBasis v π (κ (readData i)) (u i) (α (readData i))) *
        (∏ i : BellResourceSite readData, cipherBasis v π (κ i.1) (z i) (α i.1)) := by
    let f := fun x : Fin N × Bool => cipherBasis v π (κ x) (bellPacketBits N l x) (α x)
    have hAll : (∏ x, f x) = ∏ i, encodedPairKernel v π (p i) (q i) (raw i).1 (raw i).2 (l i) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [encodedPairKernel_eq_tensor, Fintype.prod_bool]
      exact mul_comm _ _
    rw [← hAll, ← Equiv.prod_comp E f, Fintype.prod_sum_type]
    change (∏ i, cipherBasis v π (κ (readData i)) (bellPacketBits N l (readData i)) (α (readData i))) *
      (∏ i : BellResourceSite readData, cipherBasis v π (κ i.1) (bellPacketBits N l i.1) (α i.1)) = _
    simp only [ha,hb]
  change (∏ i, encodedPairKernel v π (p i) (q i) (raw i).1 (raw i).2 (l i)) *
      (ψ (S l).1 r * resource (S l).2 r) = _
  rw [hPacket, hs]
  ac_rfl

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedRegisterReadFrame


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

/-- Fixed raw X or Z measurement on just the addressed physical block. All
other blocks are kept in their original ciphertext coordinate order. -/
noncomputable def readAuthenticatedBlock {Ref : Type*} {v n : ℕ} (i : Fin n)
    (basis : MeasurementBasis) (raw : Report v) (state : RegisterBasis v n → Ref → ℂ)
    (other : Off i → Report v) (r : Ref) : ℂ :=
  let f := fun a t => state ((splitAt i (Report v)).symm (a,other)) t
  match basis with
  | .x => fourier f raw r
  | .z => f raw r

private theorem cvqcPrivate6_readFocus {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ) (other : Off i → Report v) :
    (fun a t => encodeRegister v n π k ψ ((splitAt i (Report v)).symm (a,other)) t) =
      fun a t => encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ)) a (other,t) := by
  funext a t
  rw [encodeRegister_focus v n π k i, splitAt_symm_same]
  have h : (fun j : Off i => (splitAt i (Report v)).symm (a,other) j.1) = other :=
    funext fun j => splitAt_symm_off i a other j
  rw [h]

/-- Strict direct raw computational readout, with the exact logical branch
and the pad removed from the actually measured block. -/
theorem readAuthenticatedBlock_z {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ)
    (raw : Report v) (other : Off i → Report v) (r : Ref) :
    readAuthenticatedBlock i .z raw (encodeRegister v n π k ψ) other r =
      match decodeRawZ (strictDecZ (Steane.checks v)) π (k i) raw with
      | none => 0
      | some b => zBranchScale v (k i) raw *
          focusEncodedRegister v n π k i ψ b (other,r) := by
  unfold readAuthenticatedBlock
  rw [cvqcPrivate6_readFocus π k i ψ other]
  exact decodeRawZ_branch v π (k i) (focusEncodedRegister v n π k i ψ) raw (other,r)

/-- Strict direct raw X readout on the actual addressed ciphertext.
Unconsumed wires and arbitrary prover memory can remain entangled. -/
theorem readAuthenticatedBlock_x {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ)
    (raw : Report v) (other : Off i → Report v) (r : Ref) :
    readAuthenticatedBlock i .x raw (encodeRegister v n π k ψ) other r =
      match decodeRawX (strictDecX (Steane.checks v)) π (k i) raw with
      | none => 0
      | some b => xBranchScale v (k i) raw *
          logicalHadamard (focusEncodedRegister v n π k i ψ) b (other,r) := by
  unfold readAuthenticatedBlock
  rw [cvqcPrivate6_readFocus π k i ψ other]
  dsimp only
  have h : fourier (fun a t => encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ))
      a (other,t)) raw r =
      fourier (encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ))) raw (other,r) := rfl
  rw [h]
  exact decodeRawX_branch v π (k i) (focusEncodedRegister v n π k i ψ) raw (other,r)

/-- The logical Pauli correction used in a verifier-only frame update. -/
noncomputable def logicalFrameAt {Ref : Type*} {n : ℕ} (i : Fin n) (x z : Bool)
    (ψ : Qubits n → Ref → ℂ) (q : Qubits n) (r : Ref) : ℂ :=
  (if z && xor (q i) x then -1 else 1) * ψ (Function.update q i (xor (q i) x)) r

private theorem cvqcPrivate6_focusEncodedRegister_frame {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (x z : Bool) (ψ : Qubits n → Ref → ℂ) :
    focusEncodedRegister v n π k i (logicalFrameAt i x z ψ) = logicalFrame x z (focusEncodedRegister v n π k i ψ) := by
  funext b ar
  unfold focusEncodedRegister logicalFrameAt logicalFrame
  simp only [splitAt_symm_same, splitAt_update, splitAt_symm_off, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- A Pauli correction changes only the exact selected key. Its scalar is the
physical authentication sign and can be tracked across coherent branches. -/
theorem encodeRegister_absorbFrame {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (x z : Bool) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k (logicalFrameAt i x z ψ) a r =
      sign ((k i).z ⬝ᵥ logicalPhysicalMask π x) *
        encodeRegister v n π (Function.update k i (absorbLogicalFrame π (k i) x z)) ψ a r := by
  rw [encodeRegister_focus v n π k i, cvqcPrivate6_focusEncodedRegister_frame, encrypt_encodeWithTraps_frame,
    encodeRegister_focus _ _ _ (Function.update k i (absorbLogicalFrame π (k i) x z)) i,
    focusEncodedRegister_update, Function.update_self]

end QSampVerif.TrapCode

end


