-- Prove2me | Definitions.hex_f7.hex_a6.Def_CVQC_Cryptography_3b64088586
-- name    : CVQC_Cryptography_3b64088586
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T20:26:13.303008+00:00
-- url     : https://prove2.me/theorems/f7a6b34d-c9a5-5675-8028-2f47d022d8b6
-- title:
--   Compiled CHSH key experiment and low-weight encrypted routing
-- statement:
--   - **Compiled CHSH Key Experiment.** The first response record includes the fresh key and encryption coins, and the actual measured ciphertext answer. The question settings share one wire width.
--   - **Forgotten CHSH.** A single native circuit evaluates the anticommutator effect after forgetting an earlier report. Its final event reads only the added control wire and leaves the copied report as an internal reference.
--   - **Distillation Ciphertext Tree.** A binary (XZ) mask on the survivor, acting trivially on its auxiliary register.
--   - **Encrypted Garden Hose Low Weight.** Both layers' measured packets, keeping the encrypted endpoint registers and an arbitrary reference. The fixed route selects the actual resource before consumption.
--
--   The corresponding formal source files are [Lem_QSampVerif_CompiledCHSHKeyExperiment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledCHSHKeyExperiment.lean), [Lem_QSampVerif_NativeForgottenCHSH](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeForgottenCHSH.lean), [Lem_QSampVerif_DistillationCiphertextTree](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationCiphertextTree.lean), [Lem_QSampVerif_EncryptedGardenHoseLowWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedGardenHoseLowWeight.lean), [Lem_QSampVerif_EncryptedGardenHoseRawRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedGardenHoseRawRecord.lean), [Lem_QSampVerif_EncryptedControlledCNOTRaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedControlledCNOTRaw.lean), [Lem_QSampVerif_EncryptedHadamardRawRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedHadamardRawRecord.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledCHSHKeyExperiment.lean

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

import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Mathlib.LinearAlgebra.Matrix.RowCol
import Definitions.hex_89.hex_72.Def_CVQC_Authentication_e05bbf2760


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CompiledCHSHKeyExperiment


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- The first response record includes the fresh key and encryption coins, and the
actual measured ciphertext answer. The question settings share one wire width. -/
abbrev CompiledCHSHRecord (S : QFHEScheme) (κ L width answers : ℕ) :=
  Qubits (S.genCoins κ L) × Qubits (S.encCoins κ width) × Qubits answers

/-- The physical first response on a given record, with the correct amplitude
normalization for the two independent private coin choices. -/
noncomputable def compiledCHSHFirstState {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (question : Str) (ψ : QState n)
    (record : CompiledCHSHRecord S κ L width first.outW.length) : QState n :=
  let (g, e, α) := record
  let (sk, ek) := S.gen κ L (List.ofFn g)
  let ct := S.enc κ sk question (List.ofFn e)
  let c := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ width)⁻¹
  Complex.ofReal (Real.sqrt c) •
    project first.outW α (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ))

def compiledCHSHFirstLabel {answers : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (record : CompiledCHSHRecord S κ L width answers) (question : Str) (decode : RSPFirstDecoder) : Str :=
  let (sk, ek) := S.gen κ L (List.ofFn record.1)
  let ct := S.enc κ sk question (List.ofFn record.2.1)
  decode S sk question (tup [ek, ct]) (List.ofFn record.2.2)

/-- The sign bit for Alice's CHSH outcome is a function of the verifier's decoded report. -/
def compiledCHSHFirstBit {answers : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (decodeBit : Str → Bool) (record : CompiledCHSHRecord S κ L width answers)
    (question : Str := []) (decode : RSPFirstDecoder := rspDefaultDecoder) : Bool :=
  decodeBit (compiledCHSHFirstLabel S κ L width record question decode)

theorem bornWeight_scaleSqrt {A : Type*} [Fintype A]
    (c : ℝ) (hc : 0 ≤ c) (ψ : A → ℂ) :
    bornWeight (Complex.ofReal (Real.sqrt c) • ψ) = c * bornWeight ψ := by
  simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hc, Finset.mul_sum]

/-- All ciphertext outcomes and all key and encryption coin choices account for
the complete input probability mass. -/
theorem compiledCHSHFirstState_sum {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (question : Str) (ψ : QState n) :
    (∑ record, bornWeight (compiledCHSHFirstState S κ L width first question ψ record)) = bornWeight ψ := by
  have hc : 0 ≤ ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ width)⁻¹ := by positivity
  simp only [compiledCHSHFirstState, Fintype.sum_prod_type,
    bornWeight_scaleSqrt _ hc, ← Finset.mul_sum, bornWeight_sum_project]
  simp_rw [show ∀ (m : Str), bornWeight (runLayered first.circ (loadX first.inW (padEnc m) ψ)) =
    bornWeight ψ from fun m => (runLayered_preserves_born_weight first.circ _).trans (bornWeight_loadX first.inW _ ψ)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hg : (2 : ℝ) ^ S.genCoins κ L ≠ 0 := by positivity
  have he : (2 : ℝ) ^ S.encCoins κ width ≠ 0 := by positivity
  field_simp

open scoped Matrix in
/-- The physical key experiment's winning probability is bounded by the single
outcome-forgotten indistinguishability inequality used for compiled CHSH. -/
theorem compiledCHSH_keyExperiment_le {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (a b : Bool → Str) (decodeBit reportBit : Str → Bool)
    (ψ : QState n) (hψ : bornWeight ψ = 1) (η : ℝ)
    (hHide :
      let F := second.responseSign (b false) reportBit
      let G := second.responseSign (b true) reportBit
      let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
      let ρ (x : Bool) := ∑ r : CompiledCHSHRecord S κ L width first.outW.length,
        let φ := compiledCHSHFirstState S κ L width first (a x) ψ r
        Matrix.vecMulVec φ (star φ)
      |chshExpect E (ρ false) - chshExpect E (ρ true)| ≤ η)
    (decode : RSPFirstDecoder := rspDefaultDecoder) :
    compiledCHSHReportWin second b reportBit
      (fun x r => compiledCHSHFirstBit S κ L width decodeBit r (a x) decode)
      (fun x => compiledCHSHFirstState S κ L width first (a x) ψ) ≤
        1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by
  let φ (x : Bool) := compiledCHSHFirstState S κ L width first (a x) ψ
  have hTotal (x : Bool) : (∑ r, bornWeight (φ x r)) = 1 :=
    (compiledCHSHFirstState_sum S κ L width first (a x) ψ).trans hψ
  exact compiledCHSHReportWin_le second b reportBit
    (fun x r => compiledCHSHFirstBit S κ L width decodeBit r (a x) decode) φ hTotal η hHide

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeForgottenCHSH


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

abbrev shiftedReportWires {n : ℕ} (out : List (Fin n)) : List (Fin (n + 1)) :=
  out.map Fin.succ

private def cvqcPrivate2_shiftedReportEquiv {n : ℕ} (out : List (Fin n)) :
    Qubits out.length ≃ Qubits (shiftedReportWires out).length :=
  Equiv.arrowCongr (finCongr (by simp [shiftedReportWires])) (Equiv.refl Bool)

private theorem cvqcPrivate2_shiftedReportWires_length {n : ℕ} (out : List (Fin n)) :
    (shiftedReportWires out).length = out.length := List.length_map _

private theorem cvqcPrivate2_shiftedReportWires_get {n : ℕ} (out : List (Fin n)) (j : Fin (shiftedReportWires out).length) :
    (shiftedReportWires out).get j = (out.get (Fin.cast (cvqcPrivate2_shiftedReportWires_length out) j)).succ := by
  change (out.map Fin.succ).get ⟨j.val, j.isLt⟩ = _
  simp [List.get_eq_getElem, Fin.cast]

private theorem cvqcPrivate2_shiftedReportEquiv_apply {n : ℕ} (out : List (Fin n)) (a : Qubits out.length)
    (j : Fin (shiftedReportWires out).length) :
    cvqcPrivate2_shiftedReportEquiv out a j = a (Fin.cast (cvqcPrivate2_shiftedReportWires_length out) j) := rfl

def zeroControlInput {n : ℕ} (ψ : QState n) : QState (n + 1) :=
  fun x => if x 0 then 0 else ψ (Fin.tail x)

private theorem cvqcPrivate2_project_shiftedReport {n : ℕ} (out : List (Fin n)) (a : Qubits out.length) (ψ : QState n) :
    project (shiftedReportWires out) (cvqcPrivate2_shiftedReportEquiv out a) (zeroControlInput ψ) =
      zeroControlInput (project out a ψ) := by
  funext x
  have hMap : (∀ j : Fin (shiftedReportWires out).length,
      x ((shiftedReportWires out).get j) = cvqcPrivate2_shiftedReportEquiv out a j) ↔
      ∀ j : Fin out.length, Fin.tail x (out.get j) = a j := by
    simp only [cvqcPrivate2_shiftedReportWires_get, cvqcPrivate2_shiftedReportEquiv_apply, Fin.tail]
    constructor
    · intro h j
      have h' := h (Fin.cast (cvqcPrivate2_shiftedReportWires_length out).symm j)
      simpa using h'
    · intro h j
      exact h (Fin.cast (cvqcPrivate2_shiftedReportWires_length out) j)
  unfold project zeroControlInput
  simp only [hMap]
  split <;> simp_all

def controlSplit (n : ℕ) : Qubits (n + 1) ≃ Bool × Qubits n where
  toFun y := (y 0, Fin.tail y)
  invFun p := controlCons p.1 p.2
  left_inv := fun y => Fin.cons_self_tail y
  right_inv := by rintro ⟨b, y⟩; rfl

private theorem cvqcPrivate2_controlZero_event {n : ℕ} (ψ : QState (n + 1)) :
    (∑ y : Qubits (n + 1), if !y 0 then ‖ψ y‖ ^ 2 else 0) =
      bornWeight (fun x => ψ (controlCons false x)) := by
  have h := Fintype.sum_equiv (controlSplit n)
    (fun y => if !y 0 then ‖ψ y‖ ^ 2 else 0)
    (fun p => if !p.1 then ‖ψ (controlCons p.1 p.2)‖ ^ 2 else 0)
    (by intro y; simp [controlSplit, controlCons, Fin.cons_self_tail])
  rw [h, Fintype.sum_prod_type]
  simp [bornWeight]

/-- A single native circuit evaluates the anticommutator effect after
forgetting an earlier report. Its final event reads only the added control
wire and leaves the copied report as an internal reference. -/
def forgottenCHSHCircuit {n : ℕ} (firstWires : List (Fin n))
    (second : RoundStep n) (msgF msgG : Str) (wire : Fin n) :
    Layered (n + 1 + (shiftedReportWires firstWires).length) :=
  NativeForgottenReport.runWithForgottenReport (shiftedReportWires firstWires)
    (second.nativeCHSHInterference msgF msgG wire)

theorem forgottenCHSHCircuit_value {n : ℕ} (firstWires : List (Fin n))
    (second : RoundStep n) (msgF msgG : Str) (wire : Fin n)
    (hHead : second.outW.head? = some wire) (ψ : QState n) :
    let out := shiftedReportWires firstWires
    let W := forgottenCHSHCircuit firstWires second msgF msgG wire
    let F := second.responseSign msgF (fun r => r.getD 0 false)
    let G := second.responseSign msgG (fun r => r.getD 0 false)
    let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
    (∑ x : Qubits (n + 1 + out.length), if !(x (NativeForgottenReport.dataWire (n + 1) out.length 0)) then
      ‖runLayered W (NativeForgottenReport.freshReport out (zeroControlInput ψ)) x‖ ^ 2 else 0) =
      ∑ a : Qubits firstWires.length, let φ := project firstWires a ψ
        chshExpect E (Matrix.vecMulVec φ (star φ)) := by
  dsimp only
  unfold forgottenCHSHCircuit
  let M := second.nativeCHSHInterference msgF msgG wire
  let branch (a : Qubits (shiftedReportWires firstWires).length) : ℝ :=
    ∑ y : Qubits (n + 1), if !y 0 then
      ‖runLayered M (project (shiftedReportWires firstWires) a (zeroControlInput ψ)) y‖ ^ 2 else 0
  calc
    _ = ∑ a, branch a := NativeForgottenReport.runWithForgottenReport_event (shiftedReportWires firstWires)
      M (zeroControlInput ψ) (fun y => !y 0)
    _ = ∑ a : Qubits firstWires.length, branch (cvqcPrivate2_shiftedReportEquiv firstWires a) :=
      (Equiv.sum_comp (cvqcPrivate2_shiftedReportEquiv firstWires) branch).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      unfold branch
      rw [cvqcPrivate2_project_shiftedReport, cvqcPrivate2_controlZero_event]
      exact second.nativeCHSHInterference_weight msgF msgG wire hHead (project firstWires a ψ)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationCiphertextTree


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate3_Pad (n : ℕ) := cvqcPrivate3_Word n × cvqcPrivate3_Word n

private theorem cvqcPrivate3_add_self {n : ℕ} (x : cvqcPrivate3_Word n) : x + x = 0 := by
  funext j
  exact (by decide : ∀ b : ZMod 2, b + b = 0) (x j)

private theorem cvqcPrivate3_sign_norm {b : ZMod 2} : ‖PauliBinary.sign b‖ = 1 := by
  obtain h | h := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b
  all_goals simp [h]

private theorem cvqcPrivate3_sign_star {b : ZMod 2} : star (PauliBinary.sign b) = PauliBinary.sign b := by
  obtain h | h := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b
  all_goals simp [h]

private theorem cvqcPrivate3_sign_sq {b : ZMod 2} : PauliBinary.sign b * PauliBinary.sign b = 1 := by
  rw [← PauliBinary.sign_add, (by decide : ∀ b : ZMod 2, b + b = 0) b]
  simp

/-- A binary (XZ) mask on the survivor, acting trivially on its auxiliary register. -/
def rootPad {n : ℕ} {S : Type*} (p : cvqcPrivate3_Pad n) (ψ : cvqcPrivate3_Word n × S → ℂ) (x : cvqcPrivate3_Word n × S) : ℂ :=
  PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1)) * ψ (x.1 + p.1, x.2)

private theorem cvqcPrivate3_rootPad_weight {n : ℕ} {S : Type*} [Fintype S] (p : cvqcPrivate3_Pad n) (ψ : cvqcPrivate3_Word n × S → ℂ) :
    (∑ x, ‖rootPad p ψ x‖ ^ 2) = ∑ x, ‖ψ x‖ ^ 2 := by
  simp only [rootPad, norm_mul, cvqcPrivate3_sign_norm, one_mul]
  exact Equiv.sum_comp ((Equiv.addRight p.1).prodCongr (Equiv.refl S)) (fun x => ‖ψ x‖ ^ 2)

/-- Absorb a fixed, key-independent Pauli byproduct into the ciphertext residual map. -/
def residualWithRootPauli {n : ℕ} {S B : Type*} (A : Matrix B (cvqcPrivate3_Word n × S) ℂ) (p : cvqcPrivate3_Pad n) :
    Matrix B (cvqcPrivate3_Word n × S) ℂ :=
  Matrix.of fun b x => A b (x.1 + p.1, x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1)

theorem residualWithRootPauli_apply {n : ℕ} {S B : Type*} [Fintype S]
    (A : Matrix B (cvqcPrivate3_Word n × S) ℂ) (p : cvqcPrivate3_Pad n) (ψ : cvqcPrivate3_Word n × S → ℂ) :
    residualWithRootPauli A p *ᵥ ψ = A *ᵥ rootPad p ψ := by
  funext b
  have he := Equiv.sum_comp ((Equiv.addRight p.1).prodCongr (Equiv.refl S))
    (fun x => A b x * rootPad p ψ x)
  unfold Matrix.mulVec dotProduct
  rw [← he]
  apply Finset.sum_congr rfl
  intro x _
  change _ = A b (x.1 + p.1, x.2) * rootPad p ψ (x.1 + p.1, x.2)
  simp [residualWithRootPauli, rootPad, add_assoc, cvqcPrivate3_add_self, mul_assoc]

theorem residualWithRootPauli_contract {n : ℕ} {S B : Type*} [Fintype S] [Fintype B]
    (A : Matrix B (cvqcPrivate3_Word n × S) ℂ) (p : cvqcPrivate3_Pad n)
    (hA : ∀ ψ, (∑ b, ‖(A *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) (ψ : cvqcPrivate3_Word n × S → ℂ) :
    (∑ b, ‖(residualWithRootPauli A p *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2 := by
  rw [residualWithRootPauli_apply, ← cvqcPrivate3_rootPad_weight p ψ]
  exact hA (rootPad p ψ)

theorem rootPad_commute {n : ℕ} {S : Type*} (q p : cvqcPrivate3_Pad n) (ψ : cvqcPrivate3_Word n × S → ℂ) :
    rootPad p (rootPad q ψ) = padCharacter q p • rootPad q (rootPad p ψ) := by
  funext x
  have hArg : (x.1 + p.1 + q.1) = x.1 + q.1 + p.1 := by abel
  simp only [rootPad, padCharacter, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← PauliBinary.sign_add, hArg, dotProduct_add]
  congr 2
  have hp : p.2 ⬝ᵥ q.1 = q.1 ⬝ᵥ p.2 := dotProduct_comm _ _
  rw [← hp]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

theorem rootPad_css {n : ℕ} {S : Type*} (V : AddSubgroup (cvqcPrivate3_Word n)) (s : ℂ)
    (q : cvqcPrivate3_Pad n) (aux : S → ℂ) :
    rootPad q (fun x : cvqcPrivate3_Word n × S => cssAmplitudes V s x.1 * aux x.2) =
      fun x : cvqcPrivate3_Word n × S => cssWithPauli V s q.1 q.2 x.1 * aux x.2 := by
  funext x
  simp [rootPad, cssWithPauli, mul_assoc]

private theorem cvqcPrivate3_dyad_mulVec {A B : Type*} [Fintype A] (L : Matrix B A ℂ) (x : A → ℂ) :
    Matrix.vecMulVec (L *ᵥ x) (star (L *ᵥ x)) = L * Matrix.vecMulVec x (star x) * Lᴴ := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem rootPad_density_map {n : ℕ} {R S B : Type*} [Fintype R] [Fintype S]
    (A : Matrix B (cvqcPrivate3_Word n × S) ℂ) (p : cvqcPrivate3_Pad n) (aux : S → ℂ) (μ : R → cvqcPrivate3_Word n → ℂ)
    (kept : cvqcPrivate3_Word n → ℂ) (mass : ℂ)
    (h : ∀ u u', (∑ r, μ r u * star (μ r u')) = (kept u * star (kept u')) * mass) :
    let out := fun r => A *ᵥ rootPad p (fun x => μ r x.1 * aux x.2)
    let target := A *ᵥ rootPad p (fun x => kept x.1 * aux x.2)
    (∑ r, Matrix.vecMulVec (out r) (star (out r))) =
      mass • Matrix.vecMulVec target (star target) := by
  dsimp only
  let embed := fun (ψ : cvqcPrivate3_Word n → ℂ) => rootPad p (fun x => ψ x.1 * aux x.2)
  have hEmbed : (∑ r, Matrix.vecMulVec (embed (μ r)) (star (embed (μ r)))) =
      mass • Matrix.vecMulVec (embed kept) (star (embed kept)) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
      embed, rootPad, star_mul]
    calc
      _ = (∑ r, μ r (x.1 + p.1) * star (μ r (y.1 + p.1))) *
          (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1)) * aux x.2 *
            star (PauliBinary.sign (p.2 ⬝ᵥ (y.1 + p.1)) * aux y.2)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        rw [star_mul]
        ring
      _ = _ := by rw [h]; rw [star_mul]; ring
  change (∑ r, Matrix.vecMulVec (A *ᵥ embed (μ r)) (star (A *ᵥ embed (μ r)))) = _
  simp only [cvqcPrivate3_dyad_mulVec, ← Matrix.sum_mul, ← Matrix.mul_sum, hEmbed, Matrix.mul_smul, Matrix.smul_mul]
  rfl

open Classical in
/-- For every surviving pad key, the full correlated plaintext density can be passed
through an arbitrary common ciphertext map and retained auxiliary register. The
fixed byproduct is absorbed into a single key-independent residual map. -/
theorem CSSOuterTree.correlated_ciphertext_density_below_threshold {n h : ℕ}
    {α S B : Type*} [Fintype α] [Fintype S] [Fintype B]
    (V : AddSubgroup (cvqcPrivate3_Word n)) (s : ℂ) (hs : s ≠ 0) (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (H : CSSOuterTree n h) (hLeaves : H.supportTree.badLeafCount < 2 ^ h)
    (K : α → LeafOperators n h)
    (hKraus : (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1)
    (A : Matrix B (cvqcPrivate3_Word n × S) ℂ)
    (hA : ∀ ψ, (∑ b, ‖(A *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) (aux : S → ℂ) :
    let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
    let mass := ∑ a, treeMass V s (T a)
    let Aout := residualWithRootPauli A H.rootReplacement
    (∀ ψ, (∑ b, ‖(Aout *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) ∧ 0 ≤ mass ∧ mass ≤ 1 ∧
      ∀ p : cvqcPrivate3_Pad n,
        let out := fun a r => A *ᵥ rootPad p (fun x => rawTreeRoot V s (T a) r x.1 * aux x.2)
        let target := Aout *ᵥ rootPad p (fun x => cssAmplitudes V s x.1 * aux x.2)
        (∑ a, ∑ r : TreeReports n h, Matrix.vecMulVec (out a r) (star (out a r))) =
          (mass : ℂ) • Matrix.vecMulVec target (star target) := by
  dsimp only
  let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
  let mass := ∑ a, treeMass V s (T a)
  let kept := cssWithPauli V s H.rootReplacement.1 H.rootReplacement.2
  obtain ⟨hD, hMass0, hMass1⟩ := H.correlated_density_below_threshold V s hs hNorm hLeaves K hKraus
  refine ⟨residualWithRootPauli_contract A H.rootReplacement hA, hMass0, hMass1, fun p => ?_⟩
  let μ := fun r : α × TreeReports n h => rawTreeRoot V s (T r.1) r.2
  have h : ∀ u u', (∑ r, μ r u * star (μ r u')) = (kept u * star (kept u')) * (mass : ℂ) := by
    intro u u'
    rw [Fintype.sum_prod_type]
    exact hD u u'
  have hMap := rootPad_density_map A p aux μ kept (mass : ℂ) h
  dsimp only [kept, μ] at hMap
  rw [Fintype.sum_prod_type] at hMap
  rw [← rootPad_css, rootPad_commute, Matrix.mulVec_smul, ← residualWithRootPauli_apply] at hMap
  rw [hMap]
  congr 1
  ext b b'
  let z := residualWithRootPauli A H.rootReplacement *ᵥ
    rootPad p (fun x => cssAmplitudes V s x.1 * aux x.2)
  let σ := PauliBinary.sign (H.rootReplacement.2 ⬝ᵥ p.1 + H.rootReplacement.1 ⬝ᵥ p.2)
  change (σ * z b) * star (σ * z b') = z b * star (z b')
  rw [star_mul, cvqcPrivate3_sign_star]
  calc
    _ = (σ * σ) * (z b * star (z b')) := by ring
    _ = _ := by rw [cvqcPrivate3_sign_sq, one_mul]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedGardenHoseLowWeight


set_option autoImplicit false

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Both layers' measured packets, keeping the encrypted endpoint registers and an
arbitrary reference. The fixed route selects the actual resource before consumption. -/
noncomputable def controlledBellInput {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (u : Fin N → BellLabel)
    (out : (Fin n → Report v) × Ref) : ℂ :=
  encodeTracks tr v π k (fun z t => gadgetInputs split tr c E (tensorTracks ψ χ) u (z,t))
    out.1 out.2

/-- Independent X and Z mask components for each consumed packet in the two layers. -/
abbrev ConsumedKeys (v N : ℕ) := Fin N → (Report v × Report v) × (Report v × Report v)

private def cvqcPrivate4_asPadTable (v N : ℕ) :
    ConsumedKeys v N ≃ (Fin N → Pad (Positions v) × Pad (Positions v)) :=
  Equiv.piCongrRight fun _ => (padComponents (Positions v)).prodCongr (padComponents (Positions v))

/-- On a fixed raw report and decoded label, a low-weight history in the measured
packets of the actual two-layer encrypted gadget is the matching honest instrument
or zero. Endpoint ciphertexts, their keys, and the reference are retained. -/
theorem controlledGadget_lowWeight_raw {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (e f : Fin N → Pad (Positions v))
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3 ^ v)
    (raw : Fin N → BellRecord v) (b : Fin N → BellLabel)
    (o o' : (Fin n → Report v) × Ref) :
    let U := controlledBellInput split tr π k c E ψ χ
    (∑ C : ConsumedKeys v N,
      let K := cvqcPrivate4_asPadTable v N C
      let p i := (K i).1
      let q i := (K i).2
      let A := attackedBellPairs v N π p q e f U raw
      if decodeBellPairs v N π p q raw = some b then A o * star (A o') else 0) =
    if bellPairHistoryPasses v N π e f then
      ∑ C : ConsumedKeys v N,
        let K := cvqcPrivate4_asPadTable v N C
        let p i := (K i).1
        let q i := (K i).2
        let H := measureRawPairs v N (encodeBellPairs v N π p q U) raw
        if decodeBellPairs v N π p q raw = some b then H o * star (H o') else 0
    else 0 :=
  sumAttackedBellPairs_rawDensity v N π e f _ raw b o o' he hf

/-- The coordinate of the accepted instrument with both Bell layers' raw records
summed and the consumed pads averaged. The output endpoint pads remain fixed. -/
noncomputable def controlledGadgetAttackedDensity {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (e f : Fin N → Pad (Positions v))
    (b : Fin N → BellLabel) (o o' : (Fin n → Report v) × Ref) : ℂ :=
  (Fintype.card (ConsumedKeys v N) : ℂ)⁻¹ *
    ∑ C : ConsumedKeys v N,
      let K := cvqcPrivate4_asPadTable v N C
      let p i := (K i).1
      let q i := (K i).2
      reportDensity (decodeBellPairs v N π p q)
        (attackedBellPairs v N π p q e f (controlledBellInput split tr π k c E ψ χ)) b o o'

private theorem cvqcPrivate4_reportDensity_eq_rawSum {Ω Ref B : Type*} [Fintype Ω] [DecidableEq B]
    (decode : Ω → Option B) (A : Ω → Ref → ℂ) (b : B) (r s : Ref) :
    reportDensity decode A b r s = ∑ raw, if decode raw = some b then A raw r * star (A raw s) else 0 := by
  rw [reportDensity, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro raw _
  by_cases h : decode raw = some b <;> simp [h]

/-- For a low-weight fixed Pauli history, the actual controlled gadget either
rejects or implements the selected Clifford action with its honest Born weight
and exact live endpoint frame. -/
theorem controlledGadget_lowWeight {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (hθ : ∀ p, θ p * star (θ p) = 1)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (eX eZ : Fin N → Pad (Positions v))
    (heX : ∀ i, (MeasurementBasis.x.flipSupport (eX i)).card < 3 ^ v)
    (heZ : ∀ i, (MeasurementBasis.z.flipSupport (eZ i)).card < 3 ^ v)
    (b : Fin N → BellLabel) (o o' : (Fin n → Report v) × Ref) :
    controlledGadgetAttackedDensity split tr π k c E ψ χ eX eZ b o o' =
    if bellPairHistoryPasses v N π eX eZ then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i j)
      let φ := idealControlledGadget c E ψ χ
      let σ := plusTrapScale (Fin m) ^ 8
      (σ * star σ) * (encodeTracks tr v π k' φ o.1 o.2 * star (encodeTracks tr v π k' φ o'.1 o'.2))
    else 0 := by
  let U := controlledBellInput split tr π k c E ψ χ
  let P (C : ConsumedKeys v N) (i : Fin N) := (cvqcPrivate4_asPadTable v N C i).1
  let Q (C : ConsumedKeys v N) (i : Fin N) := (cvqcPrivate4_asPadTable v N C i).2
  let D (C : ConsumedKeys v N) := decodeBellPairs v N π (P C) (Q C)
  let A (C : ConsumedKeys v N) := attackedBellPairs v N π (P C) (Q C) eX eZ U
  let H (C : ConsumedKeys v N) := measureRawPairs v N (encodeBellPairs v N π (P C) (Q C) U)
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i j)
  let φ := idealControlledGadget c E ψ χ
  let σ := plusTrapScale (Fin m) ^ 8
  let W := (σ * star σ) * (encodeTracks tr v π k' φ o.1 o.2 * star (encodeTracks tr v π k' φ o'.1 o'.2))
  change (Fintype.card (ConsumedKeys v N) : ℂ)⁻¹ * (∑ C, reportDensity (D C) (A C) b o o') =
    if bellPairHistoryPasses v N π eX eZ then W else 0
  have hA (raw : Fin N → BellRecord v) :
      (∑ C, if D C raw = some b then A C raw o * star (A C raw o') else 0) =
      if bellPairHistoryPasses v N π eX eZ then
        ∑ C, if D C raw = some b then H C raw o * star (H C raw o') else 0 else 0 :=
    controlledGadget_lowWeight_raw split tr π k c E ψ χ eX eZ heX heZ raw b o o'
  simp only [cvqcPrivate4_reportDensity_eq_rawSum]
  rw [Finset.sum_comm]
  have hh : (∑ raw : Fin N → BellRecord v, ∑ C : ConsumedKeys v N,
      if D C raw = some b then A C raw o * star (A C raw o') else 0) =
      ∑ raw : Fin N → BellRecord v, if bellPairHistoryPasses v N π eX eZ then
        ∑ C : ConsumedKeys v N,
          if D C raw = some b then H C raw o * star (H C raw o') else 0 else 0 :=
    Finset.sum_congr rfl (fun raw _ => hA raw)
  rw [hh]
  by_cases h : bellPairHistoryPasses v N π eX eZ
  · simp only [h, if_true]
    rw [Finset.sum_comm]
    simp only [← cvqcPrivate4_reportDensity_eq_rawSum]
    have hW (C : ConsumedKeys v N) : reportDensity (D C) (H C) b o o' = W := by
      have hmasked := reportDensity_encryptedControlledGadget split tr π (P C) (Q C) k
        c false E f θ hc hθ ψ χ b o.1 o'.1 o.2 o'.2
      simp only [Bool.xor_false, Prod.eta] at hmasked
      exact hmasked
    simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (ConsumedKeys v N) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · simp [h]

/-- The same low-weight identity survives the physical lower-track discard.
The retained track is exactly the chosen linear Clifford action on arbitrary
data entangled with the reference, encrypted under the updated output keys. -/
theorem controlledGadget_lowWeight_retainedTrack {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (hθ : ∀ p, θ p * star (θ p) = 1)
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (hχ : (∑ z, χ z * star (χ z)) = 1)
    (hE : (∑ z, trackGate E (fun a (_ : Unit) => χ a) z () *
      star (trackGate E (fun a (_ : Unit) => χ a) z ())) = 1)
    (eX eZ : Fin N → Pad (Positions v))
    (heX : ∀ i, (MeasurementBasis.x.flipSupport (eX i)).card < 3 ^ v)
    (heZ : ∀ i, (MeasurementBasis.z.flipSupport (eZ i)).card < 3 ^ v)
    (b : Fin N → BellLabel) (up up' : Fin m → Report v) (r s : Ref) :
    (∑ down : Fin m → Report v,
      controlledGadgetAttackedDensity split tr π k c E ψ (fun z _ => χ z) eX eZ b
        (joinCipherTracks tr up down, r) (joinCipherTracks tr up' down, s)) =
    if bellPairHistoryPasses v N π eX eZ then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i j)
      let φ := if c then trackGate E ψ else ψ
      let σ := plusTrapScale (Fin m) ^ 8
      (σ * star σ) *
        (encodeSingleTrack v π (trackKeys tr k' false) φ up r *
          star (encodeSingleTrack v π (trackKeys tr k' false) φ up' s))
    else 0 := by
  simp only [controlledGadget_lowWeight split tr π k c E f θ hc hθ ψ _ eX eZ heX heZ b]
  by_cases h : bellPairHistoryPasses v N π eX eZ
  · simp only [h, if_true, ← Finset.mul_sum, traceEncodedControlledLower tr π _ c E ψ χ hχ hE up up' r s]
  · simp [h]

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedGardenHoseRawRecord


set_option autoImplicit false

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Accepted density for the actual two-layer encrypted gadget at one fixed
physical record, averaged only over its consumed pads. -/
noncomputable def controlledGadgetRawDensity {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (eX eZ : Fin N → Pad (Positions v))
    (raw : Fin N → BellRecord v) (b : Fin N → BellLabel)
    (o o' : (Fin n → Report v) × Ref) : ℂ :=
  (Fintype.card (BellPads v N) : ℂ)⁻¹ * ∑ C : BellPads v N,
    let K := bellPads v N C
    let p i := (K i).1
    let q i := (K i).2
    let A := attackedBellPairs v N π p q eX eZ (controlledBellInput split tr π k c E ψ χ) raw
    if decodeBellPairs v N π p q raw = some b then A o * star (A o') else 0

/-- At each original physical record the fixed low-weight history either rejects or
has the exact encrypted Clifford density under the verifier's new endpoint keys.
The uniform physical report factor stays available when a residual reads that report. -/
theorem controlledGadgetRawDensity_eq {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (hθ : ∀ p, θ p * star (θ p) = 1)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (eX eZ : Fin N → Pad (Positions v))
    (heX : ∀ i, (MeasurementBasis.x.flipSupport (eX i)).card < 3 ^ v)
    (heZ : ∀ i, (MeasurementBasis.z.flipSupport (eZ i)).card < 3 ^ v)
    (raw : Fin N → BellRecord v) (b : Fin N → BellLabel)
    (o o' : (Fin n → Report v) × Ref) :
    controlledGadgetRawDensity split tr π k c E ψ χ eX eZ raw b o o' =
    if bellPairHistoryPasses v N π eX eZ then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i j)
      let φ := idealControlledGadget c E ψ χ
      let σ := plusTrapScale (Fin m) ^ 8
      (Fintype.card (Fin N → BellRecord v) : ℂ)⁻¹ *
        ((σ * star σ) * (encodeTracks tr v π k' φ o.1 o.2 * star (encodeTracks tr v π k' φ o'.1 o'.2)))
    else 0 := by
  let U := controlledBellInput split tr π k c E ψ χ
  have h := controlledGadget_lowWeight_raw split tr π k c E ψ χ eX eZ heX heZ raw b o o'
  dsimp only at h
  by_cases hPass : bellPairHistoryPasses v N π eX eZ
  · rw [if_pos hPass] at h ⊢
    have hRaw : controlledGadgetRawDensity split tr π k c E ψ χ eX eZ raw b o o' =
        honestRawBellDensity v N π U raw b o o' :=
      congrArg ((Fintype.card (BellPads v N) : ℂ)⁻¹ * ·) h
    rw [hRaw]
    rw [honestRawBellDensity_uniform]
    let p (_ : Fin N) : Pad (Positions v) := ⟨0, 0⟩
    rw [← reportDensity_parallelEncryptedBell v N π p p U b o o']
    congr 1
    have hIdeal := reportDensity_encryptedControlledGadget split tr π p p k
      c false E f θ hc hθ ψ χ b o.1 o'.1 o.2 o'.2
    simp only [Bool.xor_false, Prod.eta] at hIdeal
    exact hIdeal
  · rw [if_neg hPass] at h ⊢
    exact (congrArg ((Fintype.card (BellPads v N) : ℂ)⁻¹ * ·) h).trans (mul_zero _)

/-- Retain the complete controlled-gate record while physically discarding its lower
track. The upper track's encrypted density preserves any data/reference entanglement. -/
theorem controlledGadgetRawDensity_retainedTrack {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (hθ : ∀ p, θ p * star (θ p) = 1)
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (hχ : (∑ z, χ z * star (χ z)) = 1)
    (hE : (∑ z, trackGate E (fun a (_ : Unit) => χ a) z () *
      star (trackGate E (fun a (_ : Unit) => χ a) z ())) = 1)
    (eX eZ : Fin N → Pad (Positions v))
    (heX : ∀ i, (MeasurementBasis.x.flipSupport (eX i)).card < 3 ^ v)
    (heZ : ∀ i, (MeasurementBasis.z.flipSupport (eZ i)).card < 3 ^ v)
    (raw : Fin N → BellRecord v) (b : Fin N → BellLabel) (up up' : Fin m → Report v) (r s : Ref) :
    (∑ down : Fin m → Report v,
      controlledGadgetRawDensity split tr π k c E ψ (fun z _ => χ z) eX eZ raw b
        (joinCipherTracks tr up down, r) (joinCipherTracks tr up' down, s)) =
    if bellPairHistoryPasses v N π eX eZ then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i j)
      let φ := if c then trackGate E ψ else ψ
      let σ := plusTrapScale (Fin m) ^ 8
      (Fintype.card (Fin N → BellRecord v) : ℂ)⁻¹ * ((σ * star σ) *
        (encodeSingleTrack v π (trackKeys tr k' false) φ up r *
          star (encodeSingleTrack v π (trackKeys tr k' false) φ up' s)))
    else 0 := by
  simp only [controlledGadgetRawDensity_eq split tr π k c E f θ hc hθ ψ _ eX eZ heX heZ raw b]
  by_cases h : bellPairHistoryPasses v N π eX eZ
  · simp only [h, if_true, ← Finset.mul_sum, traceEncodedControlledLower tr π _ c E ψ χ hχ hE up up' r s]
  · simp [h]

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedControlledCNOTRaw


set_option autoImplicit false

namespace QSampVerif.GardenHose

open PauliBinary TrapCode
open scoped Matrix Classical

/-- Two independent freshly prepared zero ancillas occupy the lower CNOT track. -/
noncomputable def cnotLowerTrack (x : BinaryWord (Fin 2)) : ℂ := if x = 0 then 1 else 0

private theorem cvqcPrivate6_cnotLowerTrack_norm :
    (∑ z, cnotLowerTrack z * star (cnotLowerTrack z)) = 1 := by
  simp only [cnotLowerTrack, apply_ite (star : ℂ → ℂ), star_zero, star_one, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem cvqcPrivate6_bundleCNOTWord_eq_zero (z : BinaryWord (Fin 2)) :
    bundleCNOTWord z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h0 : z 0 = 0 := congrFun h 0
    have h1 : z 1 + z 0 = 0 := congrFun h 1
    rw [h0, add_zero] at h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    funext i
    fin_cases i <;> simp [bundleCNOTWord]

/-- Each of the three actual controlled CNOT corrections in one CCZ-use circuit
keeps all eight physical Bell pairs' raw reports. The low-weight accepted branch
is the ideal selected CNOT on the retained track and its exact updated live pads. -/
theorem controlledCNOTRawDensity_retainedTrack {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : BinaryWord (Fin 2) → Ref → ℂ) (eX eZ : Fin 8 → Pad (Positions v))
    (heX : ∀ i, (MeasurementBasis.x.flipSupport (eX i)).card < 3 ^ v)
    (heZ : ∀ i, (MeasurementBasis.z.flipSupport (eZ i)).card < 3 ^ v)
    (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel) (up up' : Fin 2 → Report v) (r s : Ref) :
    (∑ down : Fin 2 → Report v,
      controlledGadgetRawDensity split tr π k c bundleCNOT ψ (fun z _ => cnotLowerTrack z)
        eX eZ raw b (joinCipherTracks tr up down, r) (joinCipherTracks tr up' down, s)) =
    if bellPairHistoryPasses v 8 π eX eZ then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames cnotFrameUpdate c i j)
      let φ := if c then trackGate bundleCNOT ψ else ψ
      let σ := plusTrapScale (Fin 2) ^ 8
      (Fintype.card (Fin 8 → BellRecord v) : ℂ)⁻¹ * ((σ * star σ) *
        (encodeSingleTrack v π (trackKeys tr k' false) φ up r *
          star (encodeSingleTrack v π (trackKeys tr k' false) φ up' s)))
    else 0 := by
  have hχ : (∑ z, trackGate bundleCNOT (fun a (_ : Unit) => cnotLowerTrack a) z () *
      star (trackGate bundleCNOT (fun a (_ : Unit) => cnotLowerTrack a) z ())) = 1 := by
    simp only [trackGate_bundleCNOT, cnotLowerTrack, cvqcPrivate6_bundleCNOTWord_eq_zero]
    exact cvqcPrivate6_cnotLowerTrack_norm
  exact controlledGadgetRawDensity_retainedTrack split tr π k c bundleCNOT cnotFrameUpdate
    (fun _ => 1) (fun p φ a t => by simpa only [one_mul] using bundleCNOT_frame p φ a t)
    (fun _ => by simp) ψ cnotLowerTrack cvqcPrivate6_cnotLowerTrack_norm hχ eX eZ heX heZ raw b up up' r s

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedHadamardRawRecord


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

private theorem cvqcPrivate7_logicalBellPairs_one {Ref : Type*} (ψ : BellLabel → Ref → ℂ)
    (b : BellLabel) (r : Ref) :
    logicalBellPairs 1 (fun u => ψ (u 0)) (fun _ => b) r = logicalBell ψ b r := by
  unfold logicalBellPairs
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) BellLabel).symm]
  simp only [Equiv.funUnique, Equiv.piUnique_symm_apply, Fin.prod_univ_one,
    logicalBellKernel, logicalBell, Fintype.sum_prod_type, ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ y : Bool, if y = xor i b.2 then hadamard b.1 i * ψ (i,y) r else 0) = _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Native homomorphic H consumption, with its actual raw X/Z reports retained.
Only the two measured packet pads are averaged here. -/
noncomputable def encryptedHadamardRawDensity {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (eX eZ : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (u w : Report v × Ref) : ℂ :=
  (Fintype.card (BellPads v 1) : ℂ)⁻¹ * ∑ C : BellPads v 1,
    let K := bellPads v 1 C
    let p i := (K i).1
    let q i := (K i).2
    let h := attackedBellPairs v 1 π p q (fun _ => eX) (fun _ => eZ)
      (fun x => hadamardMagicInput v π k ψ (x 0)) (fun _ => raw)
    if decodeBellPairs v 1 π p q (fun _ => raw) = some (fun _ => b) then h u * star (h w) else 0

/-- At each original raw report, the literal H injection with a fixed low-weight
history gives the ideal H and the exact updated live key, or yields rejection. -/
theorem encryptedHadamardRawDensity_eq {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (eX eZ : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (u w : Report v × Ref)
    (heX : (MeasurementBasis.x.flipSupport eX).card < 3 ^ v)
    (heZ : (MeasurementBasis.z.flipSupport eZ).card < 3 ^ v) :
    encryptedHadamardRawDensity v π k ψ eX eZ raw b u w =
      if MeasurementBasis.x.undetectedFlip v π eX ∧ MeasurementBasis.z.undetectedFlip v π eZ then
        let k' := absorbLogicalFrame π k b.1 b.2
        let φ o t := ∑ d, hadamard o d * ψ d t
        (Fintype.card (BellRecord v) : ℂ)⁻¹ * ((4 : ℂ)⁻¹ *
          (encrypt π k' (encodeWithTraps v φ) u.1 u.2 *
            star (encrypt π k' (encodeWithTraps v φ) w.1 w.2)))
      else 0 := by
  let hψ := hadamardMagicInput v π k ψ
  let U (x : Fin 1 → BellLabel) := hψ (x 0)
  let a (_ : Fin 1) := raw
  let z (_ : Fin 1) := b
  have he : bellPairHistoryPasses v 1 π (fun _ => eX) (fun _ => eZ) ↔
      MeasurementBasis.x.undetectedFlip v π eX ∧ MeasurementBasis.z.undetectedFlip v π eZ :=
    ⟨fun h => h 0, fun h _ => h⟩
  have h := sumAttackedBellPairs_rawDensity v 1 π (fun _ => eX) (fun _ => eZ)
    U a z u w (fun _ => heX) (fun _ => heZ)
  by_cases hPass : MeasurementBasis.x.undetectedFlip v π eX ∧ MeasurementBasis.z.undetectedFlip v π eZ
  · rw [if_pos (he.2 hPass)] at h
    rw [if_pos hPass]
    have hRaw : encryptedHadamardRawDensity v π k ψ eX eZ raw b u w =
        honestRawBellDensity v 1 π U a z u w :=
      congrArg ((Fintype.card (BellPads v 1) : ℂ)⁻¹ * ·) h
    rw [hRaw, honestRawBellDensity_uniform, cvqcPrivate7_logicalBellPairs_one, cvqcPrivate7_logicalBellPairs_one]
    have hc : Fintype.card (Fin 1 → BellRecord v) = Fintype.card (BellRecord v) :=
      Fintype.card_congr (Equiv.funUnique (Fin 1) (BellRecord v))
    rw [hc]
    let p : Pad (Positions v) := ⟨0,0⟩
    have hBell := reportDensity_encryptedBell v π p p hψ b u w
    rw [← hBell]
    have hIdeal := reportDensity_encryptedHadamard v π p p k ψ b u.1 w.1 u.2 w.2
    simpa only [Prod.eta] using congrArg ((Fintype.card (BellRecord v) : ℂ)⁻¹ * ·) hIdeal
  · rw [if_neg (mt he.1 hPass)] at h
    rw [if_neg hPass]
    exact (congrArg ((Fintype.card (BellPads v 1) : ℂ)⁻¹ * ·) h).trans (mul_zero _)

end QSampVerif.TrapCode

end


