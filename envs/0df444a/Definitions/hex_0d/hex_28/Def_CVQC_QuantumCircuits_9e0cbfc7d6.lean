-- Prove2me | Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
-- name    : CVQC_QuantumCircuits_9e0cbfc7d6
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T18:56:42.373367+00:00
-- url     : https://prove2.me/theorems/0d289e59-bda9-51c9-94e4-8c2122bf4b53
-- title:
--   Brickwork compilation and readout of live distillation registers
-- statement:
--   - **Distillation Live Reference.** The reference for all live ciphertext coordinates, tensored with the unchanged auxiliary reference.
--   - **Eval Program Support.** Both immutable programs and clean scratch spaces are ready for Eval.
--   - **Real Copy Column.** One occupied row and its fresh successor in the real-copy horizontal sweep.
--   - **Real Copy Sweep.** The vertical operation updates its two pads without acting on the remaining workspace. Its global phase is common to every reference basis coordinate.
--
--   The corresponding formal source files are [Lem_QSampVerif_DistillationLiveReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationLiveReference.lean), [Lem_QSampVerif_NativeEvalProgramSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeEvalProgramSupport.lean), [Lem_QSampVerif_RealCopyColumn](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCopyColumn.lean), [Lem_QSampVerif_RealCopySweep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCopySweep.lean), [Lem_QSampVerif_BrickworkTiles](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkTiles.lean), [Lem_QSampVerif_BrickworkSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkSchedule.lean), [Lem_QSampVerif_BrickworkStrip](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkStrip.lean), [Lem_QSampVerif_DistillationTerminalCNOT](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationTerminalCNOT.lean), [Lem_QSampVerif_BrickworkRowLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkRowLayout.lean), [Lem_QSampVerif_RealCopyBrickworkVertical](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCopyBrickworkVertical.lean), [Lem_QSampVerif_BrickworkNativeTiles](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkNativeTiles.lean), [Lem_QSampVerif_BrickworkRouting](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkRouting.lean), [Lem_QSampVerif_BrickworkPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkPlacement.lean), [Lem_QSampVerif_BrickworkProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkProgram.lean), [Lem_QSampVerif_RealCopyBrickworkHorizontal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCopyBrickworkHorizontal.lean), [Lem_QSampVerif_BrickworkCompilation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkCompilation.lean), [Lem_QSampVerif_RealCopyBrickworkRun](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCopyBrickworkRun.lean), [Lem_QSampVerif_RealCopyBrickworkSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCopyBrickworkSchedule.lean), [Lem_QSampVerif_RealCopyCompiledRun](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCopyCompiledRun.lean), [Lem_QSampVerif_DistillationAdaptiveTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationAdaptiveTwirl.lean), [Lem_QSampVerif_RealCopyCompiledReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCopyCompiledReadout.lean), [Lem_QSampVerif_DistillationOuterSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationOuterSchedule.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationLiveReference.lean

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

import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_2b.hex_22.Def_CVQC_ExistingTheory_ebceed0806
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationLiveReference


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker

private abbrev cvqcPrivate1_Word (m : ℕ) := Fin m → ZMod 2

/-- The reference for all live ciphertext coordinates, tensored with the
unchanged auxiliary reference. -/
noncomputable def liveReference (L : Type*) [Fintype L] [DecidableEq L] {S : Type*}
    (Ω : Matrix S S ℂ) : Matrix (L × S) (L × S) ℂ :=
  (((Fintype.card L : ℂ)⁻¹) • (1 : Matrix L L ℂ)) ⊗ₖ Ω

/-- Any honest unitary on the live ciphertext leaves the reference unchanged. -/
theorem liveReference_unitary {L S : Type*} [Fintype L] [Fintype S] [DecidableEq L] [DecidableEq S]
    (U : Matrix L L ℂ) (hU : U * Uᴴ = 1) (Ω : Matrix S S ℂ) :
    (U ⊗ₖ (1 : Matrix S S ℂ)) * liveReference L Ω * (U ⊗ₖ (1 : Matrix S S ℂ))ᴴ =
      liveReference L Ω := by
  unfold liveReference
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

/-- Separate the consumed physical coordinates while leaving the auxiliary
basis untouched. -/
def liveBasisSplit {m : ℕ} {L₀ L S : Type*} (split : L₀ ≃ cvqcPrivate1_Word m × L) :
    cvqcPrivate1_Word m × (L × S) ≃ L₀ × S :=
  (Equiv.prodAssoc (cvqcPrivate1_Word m) L S).symm.trans (split.symm.prodCongr (Equiv.refl S))

/-- The live reference splits into an independent consumed register and the
reference on the smaller surviving ciphertext and auxiliary system. -/
theorem liveReference_split {m : ℕ} {L₀ L S : Type*}
    [Fintype L₀] [Fintype L] [DecidableEq L₀] [DecidableEq L]
    (split : L₀ ≃ cvqcPrivate1_Word m × L) (Ω : Matrix S S ℂ) :
    (liveReference L₀ Ω).submatrix (liveBasisSplit split) (liveBasisSplit split) =
      extendMeasuredReference m (liveReference L Ω) := by
  ext ⟨x,a,r⟩ ⟨y,b,s⟩
  have hCard : (Fintype.card L₀ : ℂ) = (Fintype.card (cvqcPrivate1_Word m) : ℂ) * Fintype.card L := by
    rw [Fintype.card_congr split, Fintype.card_prod, Nat.cast_mul]
  have hIndex : split.symm (x, a) = split.symm (y, b) ↔ x = y ∧ a = b := by
    simp only [split.symm.injective.eq_iff, Prod.mk.injEq]
  change ((liveReference L₀ Ω) (split.symm (x,a),r) (split.symm (y,b),s)) = _
  simp only [liveReference, extendMeasuredReference, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, hCard, mul_inv_rev, hIndex]
  by_cases hxy : x = y <;> by_cases hab : a = b <;> simp [hxy, hab]
  ring

private theorem cvqcPrivate1_basisPermutation_adjoint {L N : Type*} [DecidableEq L] [DecidableEq N] (e : N ≃ L) :
    (e.toPEquiv.toMatrix : Matrix N L ℂ)ᴴ = e.symm.toPEquiv.toMatrix := by
  rw [Matrix.conjTranspose, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm]
  ext i j
  simp only [Matrix.map_apply, Matrix.transpose_apply, PEquiv.toMatrix_apply, apply_ite, star_one, star_zero]
  split <;> simp_all

private theorem cvqcPrivate1_basisPermutation_isometry {L N : Type*} [Fintype N] [DecidableEq L] [DecidableEq N] (e : N ≃ L) :
    (e.toPEquiv.toMatrix : Matrix N L ℂ)ᴴ * (e.toPEquiv.toMatrix : Matrix N L ℂ) =
      (1 : Matrix L L ℂ) := by
  rw [cvqcPrivate1_basisPermutation_adjoint, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans,
    Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

private theorem cvqcPrivate1_basisPermutation_conjugate {L N : Type*} [Fintype L] [DecidableEq L] [DecidableEq N]
    (e : N ≃ L) (A : Matrix L L ℂ) :
    (e.toPEquiv.toMatrix : Matrix N L ℂ) * A * (e.toPEquiv.toMatrix : Matrix N L ℂ)ᴴ =
      A.submatrix e e := by
  rw [cvqcPrivate1_basisPermutation_adjoint, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Equiv.symm_symm, Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id]

/-- The exact honest transport needed by an adaptive outer reference step. It
runs the public live-ciphertext unitary and reindexes the chosen consumed wires. -/
def liveTransport {m : ℕ} {L₀ L S : Type*} [Fintype L₀] [Fintype S] [DecidableEq L₀] [DecidableEq S]
    (split : L₀ ≃ cvqcPrivate1_Word m × L) (U : Matrix L₀ L₀ ℂ) :
    Matrix (cvqcPrivate1_Word m × (L × S)) (L₀ × S) ℂ :=
  (liveBasisSplit split).toPEquiv.toMatrix * (U ⊗ₖ (1 : Matrix S S ℂ))

theorem liveTransport_isometry {m : ℕ} {L₀ L S : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (split : L₀ ≃ cvqcPrivate1_Word m × L) (U : Matrix L₀ L₀ ℂ) (hU : Uᴴ * U = 1) :
    (liveTransport (S := S) split U)ᴴ * liveTransport (S := S) split U = 1 := by
  let P : Matrix (cvqcPrivate1_Word m × (L × S)) (L₀ × S) ℂ := (liveBasisSplit split).toPEquiv.toMatrix
  let G := U ⊗ₖ (1 : Matrix S S ℂ)
  change (P * G)ᴴ * (P * G) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc _ Pᴴ _, ← Matrix.mul_assoc Pᴴ P G]
  rw [show Pᴴ * P = 1 from cvqcPrivate1_basisPermutation_isometry (liveBasisSplit split), Matrix.one_mul]
  dsimp only [G]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hU, Matrix.one_mul, Matrix.one_kronecker_one]

/-- The physical live-wire transport supplies the product-reference compatibility
witness for every round. -/
theorem liveTransport_reference {m : ℕ} {L₀ L S : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (split : L₀ ≃ cvqcPrivate1_Word m × L) (U : Matrix L₀ L₀ ℂ) (hU : U * Uᴴ = 1) (Ω : Matrix S S ℂ) :
    liveTransport (S := S) split U * liveReference L₀ Ω * (liveTransport (S := S) split U)ᴴ =
      extendMeasuredReference m (liveReference L Ω) := by
  let e : cvqcPrivate1_Word m × (L × S) ≃ L₀ × S := liveBasisSplit split
  let P : Matrix (cvqcPrivate1_Word m × (L × S)) (L₀ × S) ℂ := e.toPEquiv.toMatrix
  let G := U ⊗ₖ (1 : Matrix S S ℂ)
  change P * G * liveReference L₀ Ω * (P * G)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = P * (G * liveReference L₀ Ω * Gᴴ) * Pᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show G * liveReference L₀ Ω * Gᴴ = liveReference L₀ Ω from liveReference_unitary U hU Ω]
      exact (cvqcPrivate1_basisPermutation_conjugate e (liveReference L₀ Ω)).trans (liveReference_split split Ω)

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeEvalProgramSupport


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeProgramInterpreter

noncomputable section

variable {m n gates reports : ℕ}

private theorem cvqcPrivate2_interpreter_static {data slots bits : ℕ}
    (x y : Qubits (NativeProgramInterpreter.width data slots bits))
    (h : ∀ i, data ≤ i.val → y i = x i) :
    (NativeProgramInterpreter.dirty x ↔ NativeProgramInterpreter.dirty y) ∧
      ∀ s, NativeProgramInterpreter.readRecord (n := data) y s =
        NativeProgramInterpreter.readRecord (n := data) x s := by
  have hZero : y (zeroWire data slots bits) = x (zeroWire data slots bits) := h _ (by
    change data ≤ data + slots * bits + bits + 3
    omega)
  have hCarry (i : Fin (bits + 2)) : y (carryWire data slots bits i) = x (carryWire data slots bits i) := h _ (by
    change data ≤ data + slots * bits + 1 + i.val
    omega)
  have hSelect : y (selectionWire data slots bits) = x (selectionWire data slots bits) := h _ (by
    change data ≤ data + slots * bits
    omega)
  refine ⟨?_, fun s => ?_⟩
  · simp only [NativeProgramInterpreter.dirty, hZero, hCarry, hSelect]
  · funext j
    exact h (recordWire data slots bits s j) (by change data ≤ data + s.val * bits + j.val; omega)

/-- Both immutable programs and clean scratch spaces are ready for Eval. -/
def installed (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) : Prop :=
  ¬gateDirty L x ∧ ¬readoutDirty L x ∧ hasGateCode L word x ∧ hasReadout L route x

theorem installed_static (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x y : Qubits m)
    (hG : ∀ i, n ≤ i.val → y (L.program i) = x (L.program i))
    (hR : ∀ i, n + reports ≤ i.val → y (L.readout i) = x (L.readout i)) :
    installed L word route y ↔ installed L word route x := by
  obtain ⟨hg, hgCode⟩ := cvqcPrivate2_interpreter_static (x ∘ L.program) (y ∘ L.program) hG
  obtain ⟨hr, hrCode⟩ := cvqcPrivate2_interpreter_static (x ∘ L.readout) (y ∘ L.readout) hR
  simp only [installed, gateDirty, readoutDirty, hasGateCode, hasReadout, ← hg, ← hr, hgCode, hrCode]

private theorem cvqcPrivate2_installed_data (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) (y : Qubits n) :
    installed L word route (Steane.replaceBits (NativeEvalProgram.dataWire L) x y) ↔
      installed L word route x := by
  apply installed_static
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have hh := congrArg Fin.val (L.program.injective hi)
    change i.val = j.val at hh
    have hI := i.isLt
    omega
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have h := (L.dataAgreement i).symm.trans hi
    have hh := congrArg Fin.val (L.readout.injective h)
    change i.val = j.val at hh
    have hI := i.isLt
    omega

private theorem cvqcPrivate2_installed_readout (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) (y : Qubits (n + reports)) :
    installed L word route (Steane.replaceBits (readoutMutable L) x y) ↔
      installed L word route x := by
  apply installed_static
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    obtain ⟨q, hq, _⟩ := L.disjointBanks j _ hi.symm
    have hh := congrArg Fin.val hq
    change j.val = q.val at hh
    have hQ := q.isLt
    omega
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have hh := congrArg Fin.val (L.readout.injective hi)
    change i.val = j.val at hh
    have hI := i.isLt
    omega

/-- No nonzero amplitude moves outside its installed program and clean
workspace during the complete native interpreter. -/
theorem circuit_installed {L : Layout m n gates reports} {word : List (Instr n)}
    {route : Fin reports → Option (Fin n)} (ψ : QState m)
    (hψ : ∀ x, ψ x ≠ 0 → installed L word route x)
    (x : Qubits m) (hx : runLayered (circuit L) ψ x ≠ 0) : installed L word route x := by
  classical
  have hGate (y : Qubits m) (h : gateDirty L y) : ψ y = 0 := by
    by_contra hy
    exact (hψ y hy).1 h
  have hRead (y : Qubits m) (h : readoutDirty L y) : ψ y = 0 := by
    by_contra hy
    exact (hψ y hy).2.1 h
  by_contra hBad
  apply hx
  refine circuit_preserves_support L ψ hGate hRead (fun y => ¬installed L word route y)
    (fun y u h => fun hy => h ((cvqcPrivate2_installed_data L word route y u).mp hy))
    (fun y u h => fun hy => h ((cvqcPrivate2_installed_readout L word route y u).mp hy))
    (fun y h => by by_contra hy; exact h (hψ y hy)) x hBad

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCopyColumn


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- One occupied row and its fresh successor in the real-copy horizontal sweep. -/
structure RealTeleportSite where
  angle : ZMod 8
  leftBit : ZMod 2
  rightBit : ZMod 2
  mask : ZMod 2
  leftPhase : ZMod 8
  rightPhase : ZMod 8
  report : Bool

namespace RealTeleportSite

private abbrev cvqcPrivate3_Pair := Bool × Bool

noncomputable def physicalGate (site : RealTeleportSite) : Matrix cvqcPrivate3_Pair cvqcPrivate3_Pair ℂ :=
  let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
  let δ := teleportInstruction site.angle k.1 k.2.1 site.mask
  ((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ *
    (padXT site.leftBit site.leftPhase ⊗ₖ padXT site.rightBit site.rightPhase)

/-- On an already encrypted left wire, the only newly applied pad belongs to
the fresh right wire. The same raw report controls the retained pad. -/
noncomputable def ciphertextGate (site : RealTeleportSite) : Matrix cvqcPrivate3_Pair cvqcPrivate3_Pair ℂ :=
  let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
  let δ := teleportInstruction site.angle k.1 k.2.1 site.mask
  ((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ padXT site.rightBit site.rightPhase)

/-- The successor is initialized in `|+⟩` before either of the two pads acts. -/
noncomputable def withSuccessor : Matrix cvqcPrivate3_Pair Bool ℂ :=
  Matrix.of fun p q => if p.1 = q then equatorialState 0 p.2 else 0

/-- Retain the second wire at the specified raw computational-basis result. -/
def readLeft (report : Bool) : Matrix Bool cvqcPrivate3_Pair ℂ :=
  Matrix.of fun q p => if p = (report, q) then 1 else 0

private theorem cvqcPrivate3_withSuccessor_mulVec (ψ : Bool → ℂ) :
    withSuccessor *ᵥ ψ = fun p : cvqcPrivate3_Pair => ψ p.1 * equatorialState 0 p.2 := by
  funext ⟨a, b⟩
  cases a <;> simp [withSuccessor, Matrix.mulVec, dotProduct, mul_comm]

private theorem cvqcPrivate3_readLeft_mulVec (report : Bool) (ψ : cvqcPrivate3_Pair → ℂ) (q : Bool) :
    (readLeft report *ᵥ ψ) q = ψ (report, q) := by
  simp only [readLeft, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A local raw branch of the literal preparation, gates, and readout. -/
noncomputable def branch (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  readLeft site.report * site.physicalGate * withSuccessor

noncomputable def ciphertextBranch (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  readLeft site.report * site.ciphertextGate * withSuccessor

noncomputable def incomingPad (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  padXT site.leftBit site.leftPhase

noncomputable def outgoingPad (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
  let new := teleportOutputKeyEquiv (decodedTeleportBit site.report site.mask) (k.2.2.1, k.2.2.2)
  padXT new.1 new.2

noncomputable def logicalGate (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  hadamard * gateT ^ site.angle.val

/-- The logical gate on this row, with the exact new retained pad. -/
noncomputable def paddedLogical (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  site.outgoingPad * site.logicalGate

private theorem cvqcPrivate3_successor_commutes_left (B : Matrix Bool Bool ℂ) :
    withSuccessor * B = (B ⊗ₖ (1 : Matrix Bool Bool ℂ)) * withSuccessor := by
  ext ⟨a, b⟩ c
  simp [Matrix.mul_apply, withSuccessor, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul, mul_comm]

theorem ciphertextBranch_incomingPad (site : RealTeleportSite) :
    site.ciphertextBranch * site.incomingPad = site.branch := by
  have hPad : site.ciphertextGate * (site.incomingPad ⊗ₖ (1 : Matrix Bool Bool ℂ)) = site.physicalGate := by
    unfold ciphertextGate physicalGate incomingPad
    dsimp only
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  unfold ciphertextBranch branch
  rw [Matrix.mul_assoc, cvqcPrivate3_successor_commutes_left, ← Matrix.mul_assoc,
    Matrix.mul_assoc (readLeft site.report), hPad]

theorem branch_eq (site : RealTeleportSite) : ∃ phase : ℂ, ‖phase‖ = 1 ∧
    site.branch = (phase * (Real.sqrt 2 : ℂ)⁻¹) • site.paddedLogical := by
  obtain ⟨phase, hNorm, h⟩ := encryptedRealTeleport_branch site.angle site.leftBit site.rightBit site.mask
    site.leftPhase site.rightPhase site.report
  have hAction (ψ : Bool → ℂ) (q : Bool) : (site.branch *ᵥ ψ) q =
      encryptedRealTeleport site.angle site.leftBit site.rightBit site.mask site.leftPhase site.rightPhase
        ψ (site.report, q) := by
    simp only [branch, ← Matrix.mulVec_mulVec, cvqcPrivate3_withSuccessor_mulVec, cvqcPrivate3_readLeft_mulVec]
    simp only [physicalGate, encryptedRealTeleport, ← Matrix.mulVec_mulVec]
  refine ⟨phase, hNorm, ?_⟩
  ext q p
  have he := (hAction (Pi.single p 1) q).trans (h (Pi.single p 1) q)
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul,
    paddedLogical, outgoingPad, logicalGate] using he

theorem paddedLogical_unitary (site : RealTeleportSite) : site.paddedLogicalᴴ * site.paddedLogical = 1 := by
  have hMul (U V : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
    calc
      _ = Vᴴ * ((Uᴴ * U) * V) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, hV]
  have hPow (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (p : ℕ) : (U ^ p)ᴴ * U ^ p = 1 := by
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ]; exact hMul _ _ ih hU
  have hX : (pauliXᴴ * pauliX : Matrix Bool Bool ℂ) = 1 := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]
  have hPhase : star eighthRoot * eighthRoot = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, eighthRoot_norm]
    norm_num
  have hT : gateTᴴ * gateT = 1 := by
    have hExp : Complex.exp (Complex.I * Real.pi / 4) = eighthRoot := rfl
    ext a b
    cases a <;> cases b <;> simp [gateT, Matrix.mul_apply, hExp,
      show (starRingEnd ℂ) eighthRoot * eighthRoot = 1 from hPhase]
  have hH : hadamardᴴ * hadamard = 1 := by
    have hh : hadamardᴴ = hadamard := by
      ext a b
      cases a <;> cases b <;> simp [hadamard, Complex.conj_ofReal, ← Complex.ofReal_inv]
    rw [hh, hadamard_mul_self]
  unfold paddedLogical outgoingPad logicalGate padXT
  apply hMul
  · exact hMul _ _ (hPow _ hX _) (hPow _ hT _)
  · exact hMul _ _ hH (hPow _ hT _)

end RealTeleportSite

/-- Apply one matrix independently on each row of the register. -/
noncomputable def rowTensor {I A B : Type*} [Fintype I] (M : I → Matrix B A ℂ) :
    Matrix (I → B) (I → A) ℂ := Matrix.of fun x y => ∏ i, M i (x i) (y i)

theorem rowTensor_mul {I A B C : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    (M : I → Matrix C B ℂ) (N : I → Matrix B A ℂ) :
    rowTensor M * rowTensor N = rowTensor fun i => M i * N i := by
  ext x y
  simp only [rowTensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem rowTensor_smul {I A B : Type*} [Fintype I] (c : I → ℂ) (M : I → Matrix B A ℂ) :
    rowTensor (fun i => c i • M i) = (∏ i, c i) • rowTensor M := by
  ext x y
  simp only [rowTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem rowTensor_one {I A : Type*} [Fintype I] [DecidableEq A] :
    rowTensor (fun _ : I => (1 : Matrix A A ℂ)) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [rowTensor]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- A whole horizontal column, with arbitrary entanglement in the input row register.
Rowwise preparation, the physical gates and the raw report are all explicit. -/
noncomputable def realCopyColumn {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  rowTensor (fun i => RealTeleportSite.readLeft (site i).report) *
    rowTensor (fun i => (site i).physicalGate) *
    rowTensor (fun _ : I => RealTeleportSite.withSuccessor)

noncomputable def realCopyColumn_logical {I : Type*} [Fintype I] (site : I → RealTeleportSite) :
    Matrix (I → Bool) (I → Bool) ℂ := rowTensor fun i => (site i).paddedLogical

/-- The column as applied to an already encrypted row register. -/
noncomputable def realCopyColumnCiphertext {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  rowTensor (fun i => RealTeleportSite.readLeft (site i).report) *
    rowTensor (fun i => (site i).ciphertextGate) *
    rowTensor (fun _ : I => RealTeleportSite.withSuccessor)

theorem realCopyColumnCiphertext_incomingPad {I : Type*} [Fintype I] [DecidableEq I]
    (site : I → RealTeleportSite) :
    realCopyColumnCiphertext site * rowTensor (fun i => (site i).incomingPad) = realCopyColumn site := by
  simp only [realCopyColumnCiphertext, realCopyColumn, rowTensor_mul]
  change rowTensor (fun i => (site i).ciphertextBranch * (site i).incomingPad) =
    rowTensor (fun i => (site i).branch)
  simp only [RealTeleportSite.ciphertextBranch_incomingPad]

/-- Every raw column report implements the intended padded logical column. One
global amplitude has squared modulus `2^(-number of rows)`, even with a reference. -/
theorem realCopyColumn_branch {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite) :
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ Fintype.card I)⁻¹ ∧
      realCopyColumn site = c • realCopyColumn_logical site := by
  classical
  choose phase hNorm hMatrix using fun i => (site i).branch_eq
  let coefficient (i : I) := phase i * (Real.sqrt 2 : ℂ)⁻¹
  refine ⟨∏ i, coefficient i, ?_, ?_⟩
  · have hLocal (i : I) : ‖coefficient i‖ ^ 2 = (2 : ℝ)⁻¹ := by
      simp only [coefficient, norm_mul, hNorm, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    rw [norm_prod, ← Finset.prod_pow]
    simp only [hLocal, Finset.prod_const, Finset.card_univ, inv_pow]
  · unfold realCopyColumn realCopyColumn_logical
    rw [rowTensor_mul, rowTensor_mul]
    change rowTensor (fun i => (site i).branch) = _
    simp only [hMatrix, rowTensor_smul, coefficient]

/-- The same raw report factor multiplies the branch mass of every input density. -/
theorem realCopyColumn_refMass {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite)
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    refMass ρ (realCopyColumn site) = ((2 : ℝ) ^ Fintype.card I)⁻¹ * refMass ρ (realCopyColumn_logical site) := by
  obtain ⟨c, hNorm, hEq⟩ := realCopyColumn_branch site
  have hScalar : star c * c = Complex.ofReal (((2 : ℝ) ^ Fintype.card I)⁻¹) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm]
  rw [hEq]
  simp only [refMass, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hScalar, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Each honest horizontal column report has the same probability, including on
mixed inputs. A normalized input gives exactly one uniform bit per row. -/
theorem realCopyColumn_reportMass {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite)
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    refMass ρ (realCopyColumn site) = ((2 : ℝ) ^ Fintype.card I)⁻¹ * ρ.trace.re := by
  have hAdj : (realCopyColumn_logical site)ᴴ = rowTensor fun i => ((site i).paddedLogical)ᴴ := by
    ext x y
    simp only [realCopyColumn_logical, rowTensor, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
  have hUnit : (realCopyColumn_logical site)ᴴ * realCopyColumn_logical site = 1 := by
    rw [hAdj, realCopyColumn_logical, rowTensor_mul]
    simp only [RealTeleportSite.paddedLogical_unitary, rowTensor_one]
  rw [realCopyColumn_refMass, refMass, Matrix.trace_mul_comm (realCopyColumn_logical site * ρ),
    ← Matrix.mul_assoc, hUnit, Matrix.one_mul]

/-- One ciphertext column transports the old pad to its exact outgoing pad. The
operator equation permits direct composition with the next physical column. -/
theorem realCopyColumnCiphertext_transport {I : Type*} [Fintype I] [DecidableEq I]
    (site : I → RealTeleportSite) :
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ Fintype.card I)⁻¹ ∧
      realCopyColumnCiphertext site * rowTensor (fun i => (site i).incomingPad) =
        c • (rowTensor (fun i => (site i).outgoingPad) * rowTensor (fun i => (site i).logicalGate)) := by
  obtain ⟨c, hNorm, h⟩ := realCopyColumn_branch site
  refine ⟨c, hNorm, ?_⟩
  rw [realCopyColumnCiphertext_incomingPad, h, rowTensor_mul]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCopySweep


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- The vertical operation updates its two pads without acting on the remaining
workspace. Its global phase is common to every reference basis coordinate. -/
theorem encryptedVerticalCZ_transport {R : Type*} [Fintype R] [DecidableEq R]
    (x y : ZMod 2) (t u : ZMod 8) (rest : Matrix R R ℂ) :
    let k := updateCZ x t y u
    let CZ := controlled pauliZ ⊗ₖ (1 : Matrix R R ℂ)
    ∃ c : ℂ, ‖c‖ = 1 ∧
      CZ * ((padXT x t ⊗ₖ padXT y u) ⊗ₖ rest) =
        c • (((padXT k.1 k.2.1 ⊗ₖ padXT k.2.2.1 k.2.2.2) ⊗ₖ rest) * CZ) := by
  obtain ⟨c, hNorm, h⟩ := encryptedCZ_pad_order x y t u
  refine ⟨c, hNorm, ?_⟩
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.smul_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Matrices are applied in increasing sweep order. -/
noncomputable def realSweepProduct {A : Type*} [Fintype A] [DecidableEq A]
    (M : ℕ → Matrix A A ℂ) : ℕ → Matrix A A ℂ
  | 0 => 1
  | n + 1 => M n * realSweepProduct M n

/-- Combine the local horizontal and vertical operator identities along the
ordered sweep. This uses the precise updated pad after each earlier raw report. -/
theorem realSweep_transport {A : Type*} [Fintype A] [DecidableEq A]
    (physical logical pad : ℕ → Matrix A A ℂ) (coeff : ℕ → ℂ) (n : ℕ)
    (step : ∀ j < n, physical j * pad j = coeff j • (pad (j + 1) * logical j)) :
    realSweepProduct physical n * pad 0 =
      (∏ j ∈ Finset.range n, coeff j) • (pad n * realSweepProduct logical n) := by
  induction n with
  | zero => simp [realSweepProduct]
  | succ n ih =>
    have h := ih (fun j hj => step j (by omega))
    simp only [realSweepProduct, Finset.prod_range_succ]
    calc
      _ = physical n * (realSweepProduct physical n * pad 0) := by rw [Matrix.mul_assoc]
      _ = (∏ j ∈ Finset.range n, coeff j) • ((physical n * pad n) * realSweepProduct logical n) := by
        rw [h, Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by rw [step n (by omega), Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

/-- The transport equation is exact on an arbitrary unnormalized density, with
the product of the raw report probabilities and the final retained pad explicit. -/
theorem realSweep_density {A : Type*} [Fintype A] [DecidableEq A]
    (physical logical pad : ℕ → Matrix A A ℂ) (coeff : ℕ → ℂ) (n : ℕ)
    (step : ∀ j < n, physical j * pad j = coeff j • (pad (j + 1) * logical j))
    (ρ : Matrix A A ℂ) :
    let W := realSweepProduct physical n * pad 0
    let L := pad n * realSweepProduct logical n
    W * ρ * Wᴴ = (∏ j ∈ Finset.range n, Complex.ofReal (‖coeff j‖ ^ 2)) • (L * ρ * Lᴴ) := by
  let W := realSweepProduct physical n * pad 0
  let L := pad n * realSweepProduct logical n
  let c := ∏ j ∈ Finset.range n, coeff j
  have hTransport : W = c • L := realSweep_transport physical logical pad coeff n step
  have hScale : star c * c = ∏ j ∈ Finset.range n, Complex.ofReal (‖coeff j‖ ^ 2) := by
    have h (a : ℂ) : star a * a = Complex.ofReal (‖a‖ ^ 2) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [c, star_prod, ← Finset.prod_mul_distrib, h]
  change W * ρ * Wᴴ = _
  simp only [hTransport, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hScale, L]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkTiles


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

private abbrev cvqcPrivate5_QubitPair := Bool × Bool

/-- The unpadded gate implemented by one horizontal teleportation. -/
noncomputable def brickworkStep (θ : ZMod 8) : Matrix Bool Bool ℂ := hadamard * gateT ^ θ.val

/-- Four horizontal transitions on a neighboring row pair. The two public CZ
edges are at the third column and at the shared output column, as in Appendix B
of Broadbent, Fitzsimons, and Kashefi's Universal Blind Quantum Computation. -/
noncomputable def brickworkTile (upper lower : Fin 4 → ZMod 8) : Matrix cvqcPrivate5_QubitPair cvqcPrivate5_QubitPair ℂ :=
  let J (j : Fin 4) := brickworkStep (upper j) ⊗ₖ brickworkStep (lower j)
  let CZ := controlled pauliZ
  CZ * (J 3 * J 2) * CZ * (J 1 * J 0)

private theorem cvqcPrivate5_brickworkTile_blocks (u l : Fin 4 → ZMod 8) :
    brickworkTile u l =
      controlled pauliZ * ((brickworkStep (u 3) * brickworkStep (u 2)) ⊗ₖ
        (brickworkStep (l 3) * brickworkStep (l 2))) * controlled pauliZ *
        ((brickworkStep (u 1) * brickworkStep (u 0)) ⊗ₖ (brickworkStep (l 1) * brickworkStep (l 0))) := by
  simp only [brickworkTile, ← Matrix.mul_kronecker_mul]

private theorem cvqcPrivate5_brickworkTwo_zero (a : ZMod 8) : brickworkStep 0 * brickworkStep a = gateT ^ a.val := by
  simp only [brickworkStep, ZMod.val_zero, pow_zero, Matrix.mul_one, ← Matrix.mul_assoc,
    hadamard_mul_self, Matrix.one_mul]

private def cvqcPrivate5_czSign (q : cvqcPrivate5_QubitPair) : ℂ := if q.1 && q.2 then -1 else 1

private theorem cvqcPrivate5_cz_diagonal : controlled pauliZ = Matrix.diagonal cvqcPrivate5_czSign := by
  ext ⟨a, x⟩ ⟨b, y⟩
  cases a <;> cases b <;> cases x <;> cases y <;> simp [controlled, pauliZ, cvqcPrivate5_czSign]

private theorem cvqcPrivate5_cz_keeps_diagonal (d : cvqcPrivate5_QubitPair → ℂ) :
    controlled pauliZ * Matrix.diagonal d * controlled pauliZ = Matrix.diagonal d := by
  rw [cvqcPrivate5_cz_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [cvqcPrivate5_czSign]

private theorem cvqcPrivate5_cz_twice : controlled pauliZ * controlled pauliZ = (1 : Matrix cvqcPrivate5_QubitPair cvqcPrivate5_QubitPair ℂ) := by
  have h := cvqcPrivate5_cz_keeps_diagonal (fun _ => 1)
  rwa [Matrix.diagonal_one, Matrix.mul_one] at h

theorem brickworkT_squared : gateT ^ 2 = phaseS := by
  have h : Complex.exp (Complex.I * Real.pi / 4) ^ 2 = Complex.I := eighthRoot_sq
  ext a b
  cases a <;> cases b <;> simp [gateT, phaseS, Matrix.diagonal_pow, h]

private theorem cvqcPrivate5_tz_six : gateT ^ 6 = Matrix.diagonal (fun b : Bool => if b then -Complex.I else 1) := by
  have h : Complex.exp (Complex.I * Real.pi / 4) ^ 6 = -Complex.I := by
    change eighthRoot ^ 6 = -Complex.I
    rw [show 6 = 4 + 2 by decide, pow_add, eighthRoot_four, eighthRoot_sq, neg_one_mul]
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.diagonal_pow, h]

theorem brickworkTile_identity : brickworkTile ![0, 0, 0, 0] ![0, 0, 0, 0] = 1 := by
  rw [cvqcPrivate5_brickworkTile_blocks]
  change controlled pauliZ * ((brickworkStep 0 * brickworkStep 0) ⊗ₖ
    (brickworkStep 0 * brickworkStep 0)) * controlled pauliZ *
      ((brickworkStep 0 * brickworkStep 0) ⊗ₖ (brickworkStep 0 * brickworkStep 0)) = 1
  simp only [cvqcPrivate5_brickworkTwo_zero, ZMod.val_zero, pow_zero, Matrix.one_kronecker_one, Matrix.mul_one, cvqcPrivate5_cz_twice]

theorem brickworkTile_upper_T : brickworkTile ![1, 0, 0, 0] ![0, 0, 0, 0] =
    gateT ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  rw [cvqcPrivate5_brickworkTile_blocks]
  change controlled pauliZ * ((brickworkStep 0 * brickworkStep 0) ⊗ₖ
    (brickworkStep 0 * brickworkStep 0)) * controlled pauliZ *
      ((brickworkStep 0 * brickworkStep 1) ⊗ₖ (brickworkStep 0 * brickworkStep 0)) = _
  have hOne : (1 : ZMod 8).val = 1 := by decide
  simp only [cvqcPrivate5_brickworkTwo_zero, ZMod.val_zero, hOne, pow_zero, pow_one,
    Matrix.one_kronecker_one, Matrix.mul_one, cvqcPrivate5_cz_twice, Matrix.one_mul]

/-- The harmless phase generated by the four-angle Hadamard tile. -/
noncomputable def brickworkHadamardPhase : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I)

theorem brickworkHadamardPhase_norm : ‖brickworkHadamardPhase‖ = 1 := by
  have hSq : Complex.normSq (1 + Complex.I) = 2 := by norm_num [Complex.normSq_apply]
  have hAbs : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    calc
      _ = Real.sqrt (‖(1 : ℂ) + Complex.I‖ ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      _ = _ := by rw [Complex.sq_norm, hSq]
  rw [brickworkHadamardPhase, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hAbs, inv_mul_cancel₀ (by positivity)]

private theorem cvqcPrivate5_s_h_s_h_s : phaseS * ((hadamard * phaseS) * (hadamard * phaseS)) =
    brickworkHadamardPhase • hadamard := by
  ext a b
  cases a <;> cases b <;>
    simp [phaseS, hadamard, brickworkHadamardPhase, Matrix.mul_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem brickworkTile_upper_H : brickworkTile ![2, 2, 2, 0] ![0, 0, 0, 0] =
    brickworkHadamardPhase • (hadamard ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
  rw [cvqcPrivate5_brickworkTile_blocks]
  change controlled pauliZ * ((brickworkStep 0 * brickworkStep 2) ⊗ₖ
    (brickworkStep 0 * brickworkStep 0)) * controlled pauliZ *
      ((brickworkStep 2 * brickworkStep 2) ⊗ₖ (brickworkStep 0 * brickworkStep 0)) = _
  have hPhase : controlled pauliZ * (phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ =
      phaseS ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
    rw [phaseS, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, cvqcPrivate5_cz_keeps_diagonal]
  have hTwo : (2 : ZMod 8).val = 2 := by decide
  simp only [cvqcPrivate5_brickworkTwo_zero, ZMod.val_zero, pow_zero, hTwo, brickworkT_squared, hPhase]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [brickworkStep, hTwo, brickworkT_squared, cvqcPrivate5_s_h_s_h_s, Matrix.smul_kronecker]

private theorem cvqcPrivate5_cnot_core :
    controlled pauliZ * (phaseS ⊗ₖ (hadamard * Matrix.diagonal (fun b : Bool => if b then -Complex.I else 1) * hadamard)) *
      controlled pauliZ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ (hadamard * phaseS * hadamard)) = cnot := by
  have h₂ : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    rw [inv_pow, h, one_div]
  have h₄ : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = 1 / 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, h₂]
    norm_num
  ext ⟨a, x⟩ ⟨b, y⟩
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp [cvqcPrivate5_cz_diagonal, cvqcPrivate5_czSign, cnot, phaseS, hadamard, Matrix.mul_apply, Fintype.sum_prod_type] <;>
    ring_nf <;> simp [h₄, Complex.I_sq] <;> ring

theorem brickworkTile_cnot : brickworkTile ![0, 0, 2, 0] ![0, 2, 0, 6] = cnot := by
  rw [cvqcPrivate5_brickworkTile_blocks]
  change controlled pauliZ * ((brickworkStep 0 * brickworkStep 2) ⊗ₖ
    (brickworkStep 6 * brickworkStep 0)) * controlled pauliZ *
      ((brickworkStep 0 * brickworkStep 0) ⊗ₖ (brickworkStep 2 * brickworkStep 0)) = _
  have hTwo : (2 : ZMod 8).val = 2 := by decide
  have hSix : (6 : ZMod 8).val = 6 := by decide
  have hHS : hadamard * (hadamard * phaseS) = phaseS := by
    rw [← Matrix.mul_assoc, hadamard_mul_self, Matrix.one_mul]
  simp only [ZMod.val_zero, pow_zero, hTwo, hSix, brickworkStep, Matrix.mul_one, brickworkT_squared, cvqcPrivate5_tz_six,
    hadamard_mul_self, hHS, cvqcPrivate5_cnot_core]

private def cvqcPrivate5_swapRows (M : Matrix cvqcPrivate5_QubitPair cvqcPrivate5_QubitPair ℂ) : Matrix cvqcPrivate5_QubitPair cvqcPrivate5_QubitPair ℂ :=
  M.submatrix (Equiv.prodComm Bool Bool) (Equiv.prodComm Bool Bool)

private theorem cvqcPrivate5_swapRows_mul (M N : Matrix cvqcPrivate5_QubitPair cvqcPrivate5_QubitPair ℂ) : cvqcPrivate5_swapRows (M * N) = cvqcPrivate5_swapRows M * cvqcPrivate5_swapRows N :=
  (Matrix.submatrix_mul_equiv M N (Equiv.prodComm Bool Bool) (Equiv.prodComm Bool Bool)
    (Equiv.prodComm Bool Bool)).symm

private theorem cvqcPrivate5_swapRows_tensor (A B : Matrix Bool Bool ℂ) : cvqcPrivate5_swapRows (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [cvqcPrivate5_swapRows, mul_comm]

private theorem cvqcPrivate5_swapRows_smul (c : ℂ) (M : Matrix cvqcPrivate5_QubitPair cvqcPrivate5_QubitPair ℂ) :
    cvqcPrivate5_swapRows (c • M) = c • cvqcPrivate5_swapRows M := rfl

private theorem cvqcPrivate5_swapRows_cz : cvqcPrivate5_swapRows (controlled pauliZ) = controlled pauliZ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  cases a <;> cases b <;> cases x <;> cases y <;> simp [cvqcPrivate5_swapRows, controlled, pauliZ]

private theorem cvqcPrivate5_swapRows_tile (u l : Fin 4 → ZMod 8) : cvqcPrivate5_swapRows (brickworkTile u l) = brickworkTile l u := by
  simp only [brickworkTile, cvqcPrivate5_swapRows_mul, cvqcPrivate5_swapRows_cz, cvqcPrivate5_swapRows_tensor]

theorem brickworkTile_lower_T : brickworkTile ![0, 0, 0, 0] ![1, 0, 0, 0] =
    (1 : Matrix Bool Bool ℂ) ⊗ₖ gateT := by
  have h := congrArg cvqcPrivate5_swapRows brickworkTile_upper_T
  simpa only [cvqcPrivate5_swapRows_tile, cvqcPrivate5_swapRows_tensor] using h

theorem brickworkTile_lower_H : brickworkTile ![0, 0, 0, 0] ![2, 2, 2, 0] =
    brickworkHadamardPhase • ((1 : Matrix Bool Bool ℂ) ⊗ₖ hadamard) := by
  have h := congrArg cvqcPrivate5_swapRows brickworkTile_upper_H
  simpa only [cvqcPrivate5_swapRows_tile, cvqcPrivate5_swapRows_smul, cvqcPrivate5_swapRows_tensor] using h

/-- Exact CNOT with the lower row as its control. -/
theorem brickworkTile_cnot_lowerControl : brickworkTile ![0, 2, 0, 6] ![0, 0, 2, 0] =
    Matrix.of fun (x y : cvqcPrivate5_QubitPair) => if x.2 = y.2 ∧ x.1 = xor y.1 y.2 then 1 else 0 := by
  rw [← cvqcPrivate5_swapRows_tile, brickworkTile_cnot]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkSchedule


set_option autoImplicit false

namespace QSampVerif

/-- One edge of the public brickwork template, using zero-based coordinates. -/
inductive BrickworkEdge where
  | vertical (row column : ℕ)
  | horizontal (row column : ℕ)
  deriving DecidableEq

namespace BrickworkEdge

def left : BrickworkEdge → ℕ × ℕ
  | .vertical row column | .horizontal row column => (row, column)

def right : BrickworkEdge → ℕ × ℕ
  | .vertical row column => (row + 1, column)
  | .horizontal row column => (row, column + 1)

def inGrid (rows columns : ℕ) (edge : BrickworkEdge) : Prop :=
  edge.left.1 < rows ∧ edge.left.2 < columns ∧ edge.right.1 < rows ∧ edge.right.2 < columns

end BrickworkEdge

/-- In zero-based coordinates the first matching appears at columns 2 and 4,
and the shifted matching appears at columns 6 and 8, with period 8. -/
def brickworkVertical (row column : ℕ) : Bool :=
  if row % 2 = 0 then decide (column % 8 = 2 ∨ column % 8 = 4)
  else decide (column % 8 = 6 ∨ column % 8 = 0 ∧ column ≠ 0)

/-- Sweep a column by taking all its vertical edges first, in row order, and then
all its outgoing horizontal edges in row order. The output column has no outgoing edges. -/
def brickworkColumnEdges (rows columns column : ℕ) : List BrickworkEdge :=
  (((List.range (rows - 1)).filter fun row => brickworkVertical row column).map
      fun row => .vertical row column) ++
    (if column + 1 < columns then (List.range rows).map (fun row => .horizontal row column) else [])

/-- The entire public edge schedule, determined by the two dimensions. -/
def brickworkEdges (rows columns : ℕ) : List BrickworkEdge :=
  (List.range columns).flatMap (brickworkColumnEdges rows columns)

theorem brickworkEdges_inGrid (rows columns : ℕ) {edge : BrickworkEdge}
    (he : edge ∈ brickworkEdges rows columns) : edge.inGrid rows columns := by
  obtain ⟨column, hColumn, he⟩ := List.mem_flatMap.mp he
  have hc : column < columns := List.mem_range.mp hColumn
  rw [brickworkColumnEdges, List.mem_append] at he
  rcases he with hv | hh
  · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hv
    have hRow : row < rows - 1 := List.mem_range.mp (List.mem_filter.mp hr).1
    change row < rows ∧ column < columns ∧ row + 1 < rows ∧ column < columns
    omega
  · split at hh
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hh
      have hRow : row < rows := List.mem_range.mp hr
      exact ⟨hRow, hc, hRow, by assumption⟩
    · simp at hh

theorem brickworkColumnEdges_length_le (rows columns column : ℕ) :
    (brickworkColumnEdges rows columns column).length ≤ 2 * rows := by
  have hVertical := List.length_filter_le (fun row => brickworkVertical row column) (List.range (rows - 1))
  unfold brickworkColumnEdges
  split <;> simp only [List.length_append, List.length_map, List.length_nil, List.length_range] at * <;> omega

theorem brickworkEdges_length_le (rows columns : ℕ) : (brickworkEdges rows columns).length ≤ 2 * rows * columns := by
  have h (cs : List ℕ) : (cs.flatMap (brickworkColumnEdges rows columns)).length ≤ 2 * rows * cs.length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      exact (Nat.add_le_add (brickworkColumnEdges_length_le rows columns c) ih).trans_eq (Nat.add_comm _ _)
  simpa only [brickworkEdges, List.length_range] using h (List.range columns)

private def cvqcPrivate6_advanceWire (col : ℕ) (active : ℕ → ℕ) (row : ℕ) : ℕ → ℕ :=
  Function.update active row (col + 1)

private theorem cvqcPrivate6_advanceWires (rows : List ℕ) (column row : ℕ) (active : ℕ → ℕ) :
    (rows.foldl (cvqcPrivate6_advanceWire column) active) row = if row ∈ rows then column + 1 else active row := by
  induction rows generalizing active with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    by_cases h : row ∈ ys
    · simp [h]
    · by_cases he : row = y
      · subst y
        simp [h, cvqcPrivate6_advanceWire]
      · simp [h, he, cvqcPrivate6_advanceWire, Function.update_of_ne he]

/-- In a column's horizontal prefix, rows not yet processed still address the
original live register, and rows already processed address their fresh successor. -/
theorem brickworkHorizontalPrefix (processed : List ℕ) (column row : ℕ) :
    (processed.foldl (cvqcPrivate6_advanceWire column) (fun _ => column)) row =
      if row ∈ processed then column + 1 else column := cvqcPrivate6_advanceWires _ _ _ _

/-- Each row leaves the column after exactly its own horizontal operation. -/
theorem brickworkHorizontalSweep (rows column row : ℕ) (h : row < rows) :
    ((List.range rows).foldl (cvqcPrivate6_advanceWire column) (fun _ => column)) row = column + 1 := by
  rw [brickworkHorizontalPrefix, if_pos (List.mem_range.mpr h)]

/-- The physical verifier starts the next column with every row at its own fresh
successor, so all vertical edges in that column are between live inputs. -/
theorem brickworkLiveColumn (rows column : ℕ) :
    (fun row : Fin rows => ((List.range rows).foldl (cvqcPrivate6_advanceWire column) (fun _ => column)) row.val) =
      fun _ => column + 1 := by
  funext row
  exact brickworkHorizontalSweep rows column row.val row.isLt

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkStrip


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- All instructions share the identical public four-transition tile. -/
inductive BrickworkTileInstruction where
  | identity | upperH | lowerH | upperT | lowerT | upperCNOT | lowerCNOT
  deriving DecidableEq

namespace BrickworkTileInstruction

def angles : BrickworkTileInstruction → (Fin 4 → ZMod 8) × (Fin 4 → ZMod 8)
  | .identity => (![0, 0, 0, 0], ![0, 0, 0, 0])
  | .upperH => (![2, 2, 2, 0], ![0, 0, 0, 0])
  | .lowerH => (![0, 0, 0, 0], ![2, 2, 2, 0])
  | .upperT => (![1, 0, 0, 0], ![0, 0, 0, 0])
  | .lowerT => (![0, 0, 0, 0], ![1, 0, 0, 0])
  | .upperCNOT => (![0, 0, 2, 0], ![0, 2, 0, 6])
  | .lowerCNOT => (![0, 2, 0, 6], ![0, 0, 2, 0])

noncomputable def ideal : BrickworkTileInstruction → Matrix (Bool × Bool) (Bool × Bool) ℂ
  | .identity => 1
  | .upperH => hadamard ⊗ₖ (1 : Matrix Bool Bool ℂ)
  | .lowerH => (1 : Matrix Bool Bool ℂ) ⊗ₖ hadamard
  | .upperT => gateT ⊗ₖ (1 : Matrix Bool Bool ℂ)
  | .lowerT => (1 : Matrix Bool Bool ℂ) ⊗ₖ gateT
  | .upperCNOT => cnot
  | .lowerCNOT => Matrix.of fun (x y : Bool × Bool) =>
      if x.2 = y.2 ∧ x.1 = xor y.1 y.2 then 1 else 0

noncomputable def phase : BrickworkTileInstruction → ℂ
  | .upperH | .lowerH => brickworkHadamardPhase
  | _ => 1

theorem phase_norm (g : BrickworkTileInstruction) : ‖g.phase‖ = 1 := by
  cases g <;> simp [phase, brickworkHadamardPhase_norm]

theorem tile_eq (g : BrickworkTileInstruction) : brickworkTile g.angles.1 g.angles.2 = g.phase • g.ideal := by
  cases g
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_identity
  · exact brickworkTile_upper_H
  · exact brickworkTile_lower_H
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_upper_T
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_lower_T
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_cnot
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_cnot_lowerControl

end BrickworkTileInstruction

private abbrev cvqcPrivate7_StripBasis (Pairs Unpaired : Type*) := (Pairs → Bool × Bool) × (Unpaired → Bool)

noncomputable def brickworkStripHorizontal {Pairs Unpaired : Type*} [Fintype Pairs] [Fintype Unpaired]
    (g : Pairs → BrickworkTileInstruction) (column : Fin 4) :
    Matrix (cvqcPrivate7_StripBasis Pairs Unpaired) (cvqcPrivate7_StripBasis Pairs Unpaired) ℂ :=
  rowTensor (fun i => brickworkStep ((g i).angles.1 column) ⊗ₖ brickworkStep ((g i).angles.2 column)) ⊗ₖ
    rowTensor (fun _ : Unpaired => hadamard)

noncomputable def brickworkStripVertical (Pairs Unpaired : Type*) [Fintype Pairs] [Fintype Unpaired] [DecidableEq Unpaired] :
    Matrix (cvqcPrivate7_StripBasis Pairs Unpaired) (cvqcPrivate7_StripBasis Pairs Unpaired) ℂ :=
  rowTensor (fun _ : Pairs => controlled pauliZ) ⊗ₖ (1 : Matrix (Unpaired → Bool) (Unpaired → Bool) ℂ)

/-- One strip of the physical public template, with a matching of disjoint adjacent
pairs and explicit identity propagation on endpoint rows outside the matching. -/
noncomputable def brickworkStrip {Pairs Unpaired : Type*}
    [Fintype Pairs] [Fintype Unpaired] [DecidableEq Pairs] [DecidableEq Unpaired]
    (g : Pairs → BrickworkTileInstruction) :
    Matrix (cvqcPrivate7_StripBasis Pairs Unpaired) (cvqcPrivate7_StripBasis Pairs Unpaired) ℂ :=
  let V := brickworkStripVertical Pairs Unpaired
  let J := brickworkStripHorizontal (Unpaired := Unpaired) g
  V * (J 3 * J 2) * V * (J 1 * J 0)

/-- Every strip implements the prescribed gates on its disjoint pairs and the
identity on all remaining rows, with one global unit phase. The matrix identity
applies directly to arbitrary entangled inputs on the entire strip. -/
theorem brickworkStrip_eq {Pairs Unpaired : Type*}
    [Fintype Pairs] [Fintype Unpaired] [DecidableEq Pairs] [DecidableEq Unpaired]
    (g : Pairs → BrickworkTileInstruction) :
    let c := ∏ i, (g i).phase
    ‖c‖ = 1 ∧
      brickworkStrip (Unpaired := Unpaired) g = c •
        (rowTensor (fun i => (g i).ideal) ⊗ₖ (1 : Matrix (Unpaired → Bool) (Unpaired → Bool) ℂ)) := by
  have hPair : brickworkStrip (Unpaired := Unpaired) g =
      rowTensor (fun i => brickworkTile (g i).angles.1 (g i).angles.2) ⊗ₖ
        (1 : Matrix (Unpaired → Bool) (Unpaired → Bool) ℂ) := by
    simp only [brickworkStrip, brickworkStripVertical, brickworkStripHorizontal, ← Matrix.mul_kronecker_mul,
      rowTensor_mul, hadamard_mul_self, rowTensor_one, Matrix.one_mul, Matrix.mul_one, brickworkTile]
  constructor
  · simp only [Complex.norm_prod, BrickworkTileInstruction.phase_norm, Finset.prod_const_one]
  · simp only [hPair, BrickworkTileInstruction.tile_eq, rowTensor_smul, Matrix.smul_kronecker]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationTerminalCNOT


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate8_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate8_Both (n : ℕ) (S : Type*) := cvqcPrivate8_Word n × (cvqcPrivate8_Word n × S)

private theorem cvqcPrivate8_add_self_word {n : ℕ} (x : cvqcPrivate8_Word n) : x + x = 0 := by
  funext i
  exact (by decide : ∀ z : ZMod 2, z + z = 0) (x i)

/-- Coordinatewise CNOT on two designated endpoint blocks, with every other
live block and the entire ciphertext memory in the spectator basis. -/
def terminalCNOTBasis (n : ℕ) (S : Type*) : Equiv.Perm (cvqcPrivate8_Both n S) where
  toFun x := (x.1, (x.2.1 + x.1, x.2.2))
  invFun x := (x.1, (x.2.1 + x.1, x.2.2))
  left_inv x := by simp [add_assoc, cvqcPrivate8_add_self_word]
  right_inv x := by simp [add_assoc, cvqcPrivate8_add_self_word]

/-- Exact physical two-block CNOT in its designated endpoint coordinates. -/
def terminalCNOTMatrix (n : ℕ) (S : Type*) [DecidableEq S] : Matrix (cvqcPrivate8_Both n S) (cvqcPrivate8_Both n S) ℂ :=
  (terminalCNOTBasis n S).permMatrix ℂ

theorem terminalCNOTMatrix_isometry (n : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    (terminalCNOTMatrix n S)ᴴ * terminalCNOTMatrix n S = 1 := by
  unfold terminalCNOTMatrix
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

theorem terminalCNOTMatrix_unitary (n : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    terminalCNOTMatrix n S * (terminalCNOTMatrix n S)ᴴ = 1 :=
  mul_eq_one_comm.mp (terminalCNOTMatrix_isometry n S)

/-- The key update is bijective on the original two independently uniform pads. -/
def terminalCNOTKeyEquiv (n : ℕ) : Equiv.Perm (TrapCode.Pad (Fin n) × TrapCode.Pad (Fin n)) where
  toFun p := TrapCode.cnotPadUpdate p.1 p.2
  invFun p := TrapCode.cnotPadUpdate p.1 p.2
  left_inv p := by
    rcases p with ⟨⟨ax,az⟩,⟨bx,bz⟩⟩
    simp [TrapCode.cnotPadUpdate, add_assoc, cvqcPrivate8_add_self_word]
  right_inv p := by
    rcases p with ⟨⟨ax,az⟩,⟨bx,bz⟩⟩
    simp [TrapCode.cnotPadUpdate, add_assoc, cvqcPrivate8_add_self_word]

/-- Place the prescribed two pads and common trap permutation on two words
of an arbitrary amplitude, leaving every other register unchanged. -/
noncomputable def terminalPairEncrypt {n : ℕ} {S : Type*} (π : Equiv.Perm (Fin n))
    (p : TrapCode.Pad (Fin n) × TrapCode.Pad (Fin n)) (ψ : cvqcPrivate8_Both n S → ℂ) : cvqcPrivate8_Both n S → ℂ :=
  fun x => TrapCode.encryptPair π p.1 p.2 (fun a b t => ψ (a,(b,t))) x.1 x.2.1 x.2.2

/-- Physical CNOT and the paper's classical key update agree exactly, even
when the blocks are entangled with the rest of the gadget and memory. -/
theorem terminalCNOTMatrix_encrypt {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : Equiv.Perm (Fin n)) (p : TrapCode.Pad (Fin n) × TrapCode.Pad (Fin n)) (ψ : cvqcPrivate8_Both n S → ℂ) :
    terminalCNOTMatrix n S *ᵥ terminalPairEncrypt π p ψ =
      terminalPairEncrypt π (terminalCNOTKeyEquiv n p) (terminalCNOTMatrix n S *ᵥ ψ) := by
  unfold terminalCNOTMatrix
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  funext x
  exact TrapCode.cnot_encryptPair π p.1 p.2 (fun a b t => ψ (a,(b,t))) x.1 x.2.1 x.2.2

/-- Applying the free final CNOT to a ciphertext-level component preserves its
form. The beforehand residual is conjugated by the same public CNOT, and
the two verifier keys receive their exact bijective update. -/
theorem terminalCNOT_after_outer {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : Equiv.Perm (Fin n)) (p : TrapCode.Pad (Fin n) × TrapCode.Pad (Fin n)) (ψ : cvqcPrivate8_Both n S → ℂ)
    (A : Matrix (cvqcPrivate8_Both n S) (cvqcPrivate8_Both n S) ℂ) (hA : IsKrausContraction A) :
    let U := terminalCNOTMatrix n S
    let Aout := U * A * Uᴴ
    U *ᵥ (A *ᵥ terminalPairEncrypt π p ψ) =
      Aout *ᵥ terminalPairEncrypt π (terminalCNOTKeyEquiv n p) (U *ᵥ ψ) ∧
      IsKrausContraction Aout := by
  dsimp only
  let U := terminalCNOTMatrix n S
  let Aout := U * A * Uᴴ
  have hU := terminalCNOTMatrix_isometry n S
  have hU' := terminalCNOTMatrix_unitary n S
  refine ⟨?_, IsKrausContraction.mul _ _ (IsKrausContraction.mul _ _ hU.le hA) ?_⟩
  · rw [← terminalCNOTMatrix_encrypt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (U * A) *ᵥ terminalPairEncrypt π p ψ = (Aout * U) *ᵥ terminalPairEncrypt π p ψ
    have he : Aout * U = U * A := by
      dsimp only [Aout]
      rw [Matrix.mul_assoc (U * A), hU, Matrix.mul_one]
    rw [he]
  · unfold IsKrausContraction
    rw [Matrix.conjTranspose_conjTranspose, hU']

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkRowLayout


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

private def cvqcPrivate9_ungroupRowAddresses (leading pairs trailing : ℕ) :
    ((Fin pairs × Bool) ⊕ (Fin leading ⊕ Fin trailing)) ≃
      (Fin leading ⊕ ((Fin pairs × Bool) ⊕ Fin trailing)) where
  toFun
    | .inl p => .inr (.inl p)
    | .inr (.inl r) => .inl r
    | .inr (.inr r) => .inr (.inr r)
  invFun
    | .inl r => .inr (.inl r)
    | .inr (.inl p) => .inl p
    | .inr (.inr r) => .inr (.inr r)
  left_inv := by rintro (p | (l | r)) <;> rfl
  right_inv := by rintro (l | (p | r)) <;> rfl

/-- Row addresses for one matching. Leading and trailing unmatched rows keep
their actual positions, and the two endpoints of a pair are consecutive. -/
def brickworkRowAddresses (leading pairs trailing : ℕ) :
    ((Fin pairs × Bool) ⊕ (Fin leading ⊕ Fin trailing)) ≃ Fin (leading + (pairs * 2 + trailing)) :=
  (cvqcPrivate9_ungroupRowAddresses leading pairs trailing).trans <|
    (Equiv.sumCongr (Equiv.refl (Fin leading))
      ((Equiv.sumCongr
        ((Equiv.prodCongr (Equiv.refl (Fin pairs)) finTwoEquiv.symm).trans finProdFinEquiv)
        (Equiv.refl (Fin trailing))).trans finSumFinEquiv)).trans finSumFinEquiv

theorem brickworkRowAddresses_pair (leading pairs trailing : ℕ) (j : Fin pairs) (b : Bool) :
    (brickworkRowAddresses leading pairs trailing (.inl (j, b))).val = leading + 2 * j.val + b.toNat := by
  cases b <;>
    change leading + ((finTwoEquiv.symm _).val + 2 * j.val) = _ <;>
    simp [finTwoEquiv, Bool.toNat] <;> omega

theorem brickworkRowAddresses_leading (leading pairs trailing : ℕ) (j : Fin leading) :
    (brickworkRowAddresses leading pairs trailing (.inr (.inl j))).val = j.val := rfl

theorem brickworkRowAddresses_trailing (leading pairs trailing : ℕ) (j : Fin trailing) :
    (brickworkRowAddresses leading pairs trailing (.inr (.inr j))).val = leading + (pairs * 2 + j.val) := rfl

/-- Reindex the physical strip without changing any bit values. -/
def brickworkRowGrouping (leading pairs trailing : ℕ) :
    Qubits (leading + (pairs * 2 + trailing)) ≃
      ((Fin pairs → Bool × Bool) × ((Fin leading ⊕ Fin trailing) → Bool)) :=
  (Equiv.arrowCongr (brickworkRowAddresses leading pairs trailing).symm (Equiv.refl Bool)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ Bool).trans <|
      Equiv.prodCongr
        ((Equiv.curry (Fin pairs) Bool Bool).trans
          (Equiv.piCongrRight fun _ : Fin pairs => Equiv.boolArrowEquivProd Bool))
        (Equiv.refl _)

theorem brickworkRowGrouping_pair (leading pairs trailing : ℕ)
    (x : Qubits (leading + (pairs * 2 + trailing))) (j : Fin pairs) :
    (brickworkRowGrouping leading pairs trailing x).1 j =
      (x (brickworkRowAddresses leading pairs trailing (.inl (j, false))),
        x (brickworkRowAddresses leading pairs trailing (.inl (j, true)))) := rfl

theorem brickworkRowGrouping_unpaired (leading pairs trailing : ℕ)
    (x : Qubits (leading + (pairs * 2 + trailing))) (j : Fin leading ⊕ Fin trailing) :
    (brickworkRowGrouping leading pairs trailing x).2 j =
      x (brickworkRowAddresses leading pairs trailing (.inr j)) := rfl

/-- Independent operations on the physical rows can be grouped into the same
pair-and-endpoint basis as the public vertical matching. -/
theorem brickworkRowGrouping_rowTensor (leading pairs trailing : ℕ)
    (U : Fin (leading + (pairs * 2 + trailing)) → Matrix Bool Bool ℂ) :
    let e := brickworkRowGrouping leading pairs trailing
    let a := brickworkRowAddresses leading pairs trailing
    rowTensor U = ((rowTensor fun j => U (a (.inl (j, false))) ⊗ₖ U (a (.inl (j, true)))) ⊗ₖ
      (rowTensor fun j => U (a (.inr j)))).submatrix e e := by
  let a := brickworkRowAddresses leading pairs trailing
  ext x y
  change (∏ j, U j (x j) (y j)) = _
  rw [← a.prod_comp (fun j => U j (x j) (y j)), Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, rowTensor, Matrix.of_apply,
    brickworkRowGrouping_pair, brickworkRowGrouping_unpaired]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.prod_bool, mul_comm]

/-- The brickwork strip on the actual ordered circuit wires. -/
noncomputable def orderedBrickworkStrip (leading pairs trailing : ℕ) (g : Fin pairs → BrickworkTileInstruction) :
    Matrix (Qubits (leading + (pairs * 2 + trailing))) (Qubits (leading + (pairs * 2 + trailing))) ℂ :=
  (brickworkStrip (Unpaired := Fin leading ⊕ Fin trailing) g).submatrix
    (brickworkRowGrouping leading pairs trailing) (brickworkRowGrouping leading pairs trailing)

/-- The exact strip identity applies in the original circuit's row order, so
disjoint-program placement does not change the meaning of an entangled state. -/
theorem orderedBrickworkStrip_eq (leading pairs trailing : ℕ) (g : Fin pairs → BrickworkTileInstruction) :
    let c := ∏ i, (g i).phase
    let e := brickworkRowGrouping leading pairs trailing
    ‖c‖ = 1 ∧ orderedBrickworkStrip leading pairs trailing g =
      c • ((rowTensor (fun i => (g i).ideal) ⊗ₖ
        (1 : Matrix ((Fin leading ⊕ Fin trailing) → Bool) ((Fin leading ⊕ Fin trailing) → Bool) ℂ)).submatrix e e) := by
  have h := brickworkStrip_eq (Unpaired := Fin leading ⊕ Fin trailing) g
  refine ⟨h.1, ?_⟩
  rw [orderedBrickworkStrip, h.2, Matrix.submatrix_smul]
  rfl

theorem orderedBrickworkStrip_identity (leading pairs trailing : ℕ) :
    orderedBrickworkStrip leading pairs trailing (fun _ => .identity) = 1 := by
  simpa only [BrickworkTileInstruction.phase, Finset.prod_const_one, one_smul,
    BrickworkTileInstruction.ideal, rowTensor_one, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv] using
    (orderedBrickworkStrip_eq leading pairs trailing (fun _ => .identity)).2

/-- Strip `s` uses the two public vertical edge columns with the parity matching
of `s`. This is the coordinate congruence connecting the tile to the public sweep. -/
theorem brickworkVertical_strip (s row : ℕ) :
    brickworkVertical row (4 * s + 2) = decide (row % 2 = s % 2) ∧
      brickworkVertical row (4 * s + 4) = decide (row % 2 = s % 2) := by
  unfold brickworkVertical
  by_cases hr : row % 2 = 0 <;> by_cases hs : s % 2 = 0
  all_goals
    simp only [hr, if_false, if_true]
    constructor <;> apply Bool.decide_congr <;> omega

def brickworkPairs (rows leading : ℕ) : ℕ := (rows - leading) / 2

def brickworkTrailing (rows leading : ℕ) : ℕ := (rows - leading) % 2

theorem brickworkRowLayout_width (rows leading : ℕ) (h : leading ≤ rows) :
    leading + (brickworkPairs rows leading * 2 + brickworkTrailing rows leading) = rows := by
  unfold brickworkPairs brickworkTrailing
  have hDiv := Nat.div_add_mod (rows - leading) 2
  omega

/-- Every allowed vertical edge belongs to the adjacent row pair indexed by the
integer quotient of its upper row after the leading endpoint. -/
theorem brickworkRowLayout_find_pair (rows row leading : ℕ) (h : row + 1 < rows)
    (hlead : leading ≤ 1) (hparity : row % 2 = leading) :
    ∃ i : Fin (brickworkPairs rows leading), row = leading + 2 * i.val := by
  have hsub : leading ≤ row := by omega
  have heven : (row - leading) % 2 = 0 := by omega
  have hquot : (row - leading) / 2 < brickworkPairs rows leading := by unfold brickworkPairs; omega
  refine ⟨⟨(row - leading) / 2, hquot⟩, ?_⟩
  change row = leading + 2 * ((row - leading) / 2)
  omega

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCopyBrickworkVertical


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- A retained real-copy wire carries its exact physical X and T exponents. -/
abbrev RealCopyWireKey := ZMod 2 × ZMod 8

noncomputable def realCopyWirePad (k : RealCopyWireKey) : Matrix Bool Bool ℂ := padXT k.1 k.2

/-- The product pad on all the live wires, in their original row order. -/
noncomputable def realCopyRowPad {rows : ℕ} (key : Fin rows → RealCopyWireKey) :
    Matrix (Qubits rows) (Qubits rows) ℂ := rowTensor fun row => realCopyWirePad (key row)

/-- Physical CZ on each disjoint pair in the current matching. -/
noncomputable def realCopyVerticalMatching (leading pairs trailing : ℕ) :
    Matrix (Qubits (leading + (pairs * 2 + trailing))) (Qubits (leading + (pairs * 2 + trailing))) ℂ :=
  let e := brickworkRowGrouping leading pairs trailing
  ((rowTensor fun _ : Fin pairs => controlled pauliZ) ⊗ₖ
    (1 : Matrix ((Fin leading ⊕ Fin trailing) → Bool) _ ℂ)).submatrix e e

private def cvqcPrivate10_matchingKeys (p q : RealCopyWireKey) : RealCopyWireKey × RealCopyWireKey :=
  let k := updateCZ p.1 p.2 q.1 q.2
  ((k.1, k.2.1), (k.2.2.1, k.2.2.2))

/-- A vertical matching updates the two exponents at each paired endpoint and
leaves the unpaired leading and trailing rows at their existing pads. -/
def realCopyVerticalMatchingKey (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) :
    Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey :=
  let a := brickworkRowAddresses leading pairs trailing
  fun row => match a.symm row with
    | .inl (j, side) =>
      let k := cvqcPrivate10_matchingKeys (key (a (.inl (j, false)))) (key (a (.inl (j, true))))
      if side then k.2 else k.1
    | .inr _ => key row

private theorem cvqcPrivate10_verticalKey_upper (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) (j : Fin pairs) :
    let a := brickworkRowAddresses leading pairs trailing
    realCopyVerticalMatchingKey leading pairs trailing key (a (.inl (j, false))) =
      (cvqcPrivate10_matchingKeys (key (a (.inl (j, false)))) (key (a (.inl (j, true))))).1 := by
  simp [realCopyVerticalMatchingKey]

private theorem cvqcPrivate10_verticalKey_lower (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) (j : Fin pairs) :
    let a := brickworkRowAddresses leading pairs trailing
    realCopyVerticalMatchingKey leading pairs trailing key (a (.inl (j, true))) =
      (cvqcPrivate10_matchingKeys (key (a (.inl (j, false)))) (key (a (.inl (j, true))))).2 := by
  simp [realCopyVerticalMatchingKey]

private theorem cvqcPrivate10_verticalKey_unpaired (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) (j : Fin leading ⊕ Fin trailing) :
    let a := brickworkRowAddresses leading pairs trailing
    realCopyVerticalMatchingKey leading pairs trailing key (a (.inr j)) = key (a (.inr j)) := by
  simp [realCopyVerticalMatchingKey]

/-- The complete vertical matching transports the physical pads by the published
CZ rule. Its phase is independent of the quantum state, including all entangled rows. -/
theorem realCopyVerticalMatching_transport (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) :
    let V := realCopyVerticalMatching leading pairs trailing
    ∃ c : ℂ, ‖c‖ = 1 ∧ V * realCopyRowPad key =
      c • (realCopyRowPad (realCopyVerticalMatchingKey leading pairs trailing key) * V) := by
  classical
  let a := brickworkRowAddresses leading pairs trailing
  let p j := key (a (.inl (j, false)))
  let q j := key (a (.inl (j, true)))
  let CZ := controlled pauliZ
  have hPair (j : Fin pairs) : ∃ c : ℂ, ‖c‖ = 1 ∧
      CZ * (realCopyWirePad (p j) ⊗ₖ realCopyWirePad (q j)) =
        c • ((realCopyWirePad (cvqcPrivate10_matchingKeys (p j) (q j)).1 ⊗ₖ
          realCopyWirePad (cvqcPrivate10_matchingKeys (p j) (q j)).2) * CZ) :=
    encryptedCZ_pad_order (p j).1 (q j).1 (p j).2 (q j).2
  choose co hNorm hEq using hPair
  refine ⟨∏ j, co j, by simp only [Complex.norm_prod, hNorm, Finset.prod_const_one], ?_⟩
  simp only [realCopyVerticalMatching, realCopyRowPad, brickworkRowGrouping_rowTensor,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    cvqcPrivate10_verticalKey_upper, cvqcPrivate10_verticalKey_lower, cvqcPrivate10_verticalKey_unpaired, rowTensor_mul]
  simp only [p, q, CZ, a] at hEq
  simp only [hEq, rowTensor_smul, Matrix.smul_kronecker]
  ext x y
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkNativeTiles


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker

private abbrev cvqcPrivate11_Pair := Bool × Bool

private def cvqcPrivate11_pairedWire (upper : Bool) (B : Matrix Bool Bool ℂ) : Matrix cvqcPrivate11_Pair cvqcPrivate11_Pair ℂ :=
  if upper then B ⊗ₖ (1 : Matrix Bool Bool ℂ) else (1 : Matrix Bool Bool ℂ) ⊗ₖ B

private theorem cvqcPrivate11_pairedWire_mul (upper : Bool) (A B : Matrix Bool Bool ℂ) :
    cvqcPrivate11_pairedWire upper A * cvqcPrivate11_pairedWire upper B = cvqcPrivate11_pairedWire upper (A * B) := by
  cases upper <;> simp [cvqcPrivate11_pairedWire, ← Matrix.mul_kronecker_mul]

private theorem cvqcPrivate11_pairedWire_pow (upper : Bool) (A : Matrix Bool Bool ℂ) (n : ℕ) :
    cvqcPrivate11_pairedWire upper A ^ n = cvqcPrivate11_pairedWire upper (A ^ n) := by
  induction n with
  | zero => cases upper <;> simp [cvqcPrivate11_pairedWire]
  | succ n ih => rw [pow_succ, pow_succ, ih, cvqcPrivate11_pairedWire_mul]

private def cvqcPrivate11_tileH (upper : Bool) : BrickworkTileInstruction := if upper then .upperH else .lowerH

private def cvqcPrivate11_tileT (upper : Bool) : BrickworkTileInstruction := if upper then .upperT else .lowerT

private def cvqcPrivate11_tileCNOT (upper : Bool) : BrickworkTileInstruction := if upper then .upperCNOT else .lowerCNOT

/-- Exact brickwork words for every native gate acting on a pair. Phase S uses
two T tiles. X uses a Hadamard, four T tiles, and a final Hadamard. -/
def brickworkNativeTileWord : Instr 2 → List BrickworkTileInstruction
  | .h i => [cvqcPrivate11_tileH (i == 0)]
  | .s i => List.replicate 2 (cvqcPrivate11_tileT (i == 0))
  | .t i => [cvqcPrivate11_tileT (i == 0)]
  | .x i => [cvqcPrivate11_tileH (i == 0)] ++ List.replicate 4 (cvqcPrivate11_tileT (i == 0)) ++ [cvqcPrivate11_tileH (i == 0)]
  | .cnot i _ _ => [cvqcPrivate11_tileCNOT (i == 0)]

theorem brickworkNativeTileWord_length_le (g : Instr 2) : (brickworkNativeTileWord g).length ≤ 6 := by
  cases g <;> simp [brickworkNativeTileWord]

noncomputable def nativePairOperator : Instr 2 → Matrix cvqcPrivate11_Pair cvqcPrivate11_Pair ℂ
  | .h i => cvqcPrivate11_pairedWire (i == 0) hMat
  | .s i => cvqcPrivate11_pairedWire (i == 0) sMat
  | .t i => cvqcPrivate11_pairedWire (i == 0) tMat
  | .x i => cvqcPrivate11_pairedWire (i == 0) xMat
  | .cnot i _ _ => (cvqcPrivate11_tileCNOT (i == 0)).ideal

noncomputable def brickworkTileProduct (f : BrickworkTileInstruction → Matrix cvqcPrivate11_Pair cvqcPrivate11_Pair ℂ)
    (g : List BrickworkTileInstruction) : Matrix cvqcPrivate11_Pair cvqcPrivate11_Pair ℂ := (g.reverse.map f).prod

private theorem cvqcPrivate11_chronologicalProduct_append (f : BrickworkTileInstruction → Matrix cvqcPrivate11_Pair cvqcPrivate11_Pair ℂ)
    (a b : List BrickworkTileInstruction) : brickworkTileProduct f (a ++ b) =
      brickworkTileProduct f b * brickworkTileProduct f a := by
  simp [brickworkTileProduct, List.reverse_append, List.prod_append]

private theorem cvqcPrivate11_chronologicalProduct_repeat (f : BrickworkTileInstruction → Matrix cvqcPrivate11_Pair cvqcPrivate11_Pair ℂ)
    (g : BrickworkTileInstruction) (n : ℕ) :
    brickworkTileProduct f (List.replicate n g) = (f g) ^ n := by
  simp [brickworkTileProduct]

private theorem cvqcPrivate11_chronologicalProduct_singleton (f : BrickworkTileInstruction → Matrix cvqcPrivate11_Pair cvqcPrivate11_Pair ℂ)
    (g : BrickworkTileInstruction) : brickworkTileProduct f [g] = f g := by
  simp [brickworkTileProduct]

private theorem cvqcPrivate11_hMat_eq : hMat = hadamard := by
  ext i j
  cases i <;> cases j <;> simp [hMat, hadamard, Complex.ofReal_inv]

private theorem cvqcPrivate11_sMat_eq : sMat = phaseS := by
  ext i j
  cases i <;> cases j <;> simp [sMat, phaseS]

private theorem cvqcPrivate11_tMat_eq : tMat = gateT := by
  ext i j
  cases i <;> cases j <;> simp [tMat, gateT]

private theorem cvqcPrivate11_xMat_eq : xMat = pauliX := rfl

private theorem cvqcPrivate11_hadamard_z_hadamard : hadamard * pauliZ * hadamard = pauliX := by
  have h₂ : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    rw [inv_pow, h, one_div]
  ext a b
  cases a <;> cases b <;> simp [hadamard, pauliZ, pauliX, Matrix.mul_apply] <;>
    ring_nf <;> simp [h₂]

private theorem cvqcPrivate11_tileH_ideal (upper : Bool) : (cvqcPrivate11_tileH upper).ideal = cvqcPrivate11_pairedWire upper hadamard := by
  cases upper <;> rfl

private theorem cvqcPrivate11_tileT_ideal (upper : Bool) : (cvqcPrivate11_tileT upper).ideal = cvqcPrivate11_pairedWire upper gateT := by
  cases upper <;> rfl

private theorem cvqcPrivate11_nativeTileWord_ideal (g : Instr 2) :
    brickworkTileProduct BrickworkTileInstruction.ideal (brickworkNativeTileWord g) = nativePairOperator g := by
  cases g with
  | h i => simp [brickworkNativeTileWord, nativePairOperator, brickworkTileProduct, cvqcPrivate11_tileH_ideal, cvqcPrivate11_hMat_eq]
  | s i =>
    rw [brickworkNativeTileWord, cvqcPrivate11_chronologicalProduct_repeat, cvqcPrivate11_tileT_ideal, cvqcPrivate11_pairedWire_pow, brickworkT_squared]
    simp only [nativePairOperator, cvqcPrivate11_sMat_eq]
  | t i => simp [brickworkNativeTileWord, nativePairOperator, brickworkTileProduct, cvqcPrivate11_tileT_ideal, cvqcPrivate11_tMat_eq]
  | x i =>
    simp only [brickworkNativeTileWord, nativePairOperator, cvqcPrivate11_chronologicalProduct_append,
      cvqcPrivate11_chronologicalProduct_repeat, cvqcPrivate11_chronologicalProduct_singleton]
    rw [← Matrix.mul_assoc]
    simp only [cvqcPrivate11_tileH_ideal, cvqcPrivate11_tileT_ideal, cvqcPrivate11_pairedWire_pow, gateT_pow_four_eq_pauliZ,
      cvqcPrivate11_pairedWire_mul, cvqcPrivate11_hadamard_z_hadamard, cvqcPrivate11_xMat_eq]
  | cnot i j h => simp [brickworkNativeTileWord, nativePairOperator, brickworkTileProduct]

noncomputable def brickworkPhysicalTile (g : BrickworkTileInstruction) : Matrix cvqcPrivate11_Pair cvqcPrivate11_Pair ℂ :=
  brickworkTile g.angles.1 g.angles.2

private theorem cvqcPrivate11_tileWord_phase (gs : List BrickworkTileInstruction) :
    brickworkTileProduct brickworkPhysicalTile gs = (gs.map BrickworkTileInstruction.phase).prod •
      brickworkTileProduct BrickworkTileInstruction.ideal gs := by
  induction gs with
  | nil => simp [brickworkTileProduct]
  | cons g gs ih =>
    rw [show g :: gs = [g] ++ gs from rfl, cvqcPrivate11_chronologicalProduct_append, cvqcPrivate11_chronologicalProduct_append, ih]
    simp only [brickworkTileProduct, List.reverse_singleton, List.map_singleton, List.prod_singleton,
       brickworkPhysicalTile, BrickworkTileInstruction.tile_eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [mul_comm]

/-- The full pair pattern computes the selected native instruction with a unit
global phase. This includes every gate in the published Clifford+T instruction type. -/
theorem brickworkNativeTileWord_exact (g : Instr 2) :
    let a := ((brickworkNativeTileWord g).map BrickworkTileInstruction.phase).prod
    ‖a‖ = 1 ∧
      brickworkTileProduct brickworkPhysicalTile (brickworkNativeTileWord g) = a • nativePairOperator g := by
  refine ⟨?_, ?_⟩
  · generalize brickworkNativeTileWord g = gs
    induction gs with
    | nil => simp
    | cons g gs ih => simp [g.phase_norm, ih]
  · exact (cvqcPrivate11_tileWord_phase _).trans (congrArg (fun A => _ • A) (cvqcPrivate11_nativeTileWord_ideal _))

/-- The upper row is wire zero and the lower row is wire one. -/
def brickworkPairBits (p : cvqcPrivate11_Pair) : Qubits 2 := ![p.1, p.2]

@[simp] private theorem cvqcPrivate11_pairBits_zero (p : cvqcPrivate11_Pair) : brickworkPairBits p 0 = p.1 := rfl

@[simp] private theorem cvqcPrivate11_pairBits_one (p : cvqcPrivate11_Pair) : brickworkPairBits p 1 = p.2 := rfl

private theorem cvqcPrivate11_pairBits_update_zero (p : cvqcPrivate11_Pair) (b : Bool) :
    Function.update (brickworkPairBits p) 0 b = brickworkPairBits (b, p.2) := by
  funext i
  fin_cases i <;> simp [brickworkPairBits]

private theorem cvqcPrivate11_pairBits_update_one (p : cvqcPrivate11_Pair) (b : Bool) :
    Function.update (brickworkPairBits p) 1 b = brickworkPairBits (p.1, b) := by
  funext i
  fin_cases i <;> simp [brickworkPairBits]

private theorem cvqcPrivate11_pairedWire_apply (U : Matrix Bool Bool ℂ) (i : Fin 2)
    (ψ : QState 2) (p : cvqcPrivate11_Pair) :
    (cvqcPrivate11_pairedWire (i == 0) U).mulVec (ψ ∘ brickworkPairBits) p = apply1 U i ψ (brickworkPairBits p) := by
  rcases p with ⟨a, b⟩
  fin_cases i
  · simp [cvqcPrivate11_pairedWire, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, apply1, cvqcPrivate11_pairBits_update_zero]
  · cases a <;> simp [cvqcPrivate11_pairedWire, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, apply1, cvqcPrivate11_pairBits_update_one]

/-- The pair matrix acts on amplitudes with the exact native instruction convention. -/
theorem nativePairOperator_apply (g : Instr 2) (ψ : QState 2) (p : cvqcPrivate11_Pair) :
    (nativePairOperator g).mulVec (ψ ∘ brickworkPairBits) p = g.apply ψ (brickworkPairBits p) := by
  cases g with
  | h i => exact cvqcPrivate11_pairedWire_apply _ i ψ p
  | s i => exact cvqcPrivate11_pairedWire_apply _ i ψ p
  | t i => exact cvqcPrivate11_pairedWire_apply _ i ψ p
  | x i => exact cvqcPrivate11_pairedWire_apply _ i ψ p
  | cnot i j hij =>
    rcases p with ⟨a, b⟩
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      cases a <;> cases b <;>
        simp [nativePairOperator, cvqcPrivate11_tileCNOT, BrickworkTileInstruction.ideal, QAlgorithms.cnot,
          Instr.apply, cnotState, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          cvqcPrivate11_pairBits_update_zero, cvqcPrivate11_pairBits_update_one]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkRouting


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Relabel circuit wires by a permutation while leaving their amplitudes intact. -/
def permuteCircuitState {n : ℕ} (e : Equiv.Perm (Fin n)) (ψ : QState n) : QState n :=
  fun x => ψ (x ∘ e)

private theorem cvqcPrivate12_update_permute {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Qubits n) (i : Fin n) (b : Bool) :
    Function.update x (e i) b ∘ e = Function.update (x ∘ e) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h, Function.update_of_ne (show e j ≠ e i from fun he => h (e.injective he))]

/-- Every native gate respects the same wire embedding, including the ordered
control and target of CNOT. -/
theorem permuteCircuitState_instr {n : ℕ} (e : Equiv.Perm (Fin n)) (g : Instr n) (ψ : QState n) :
    (Steane.embedInstr e.toEmbedding g).apply (permuteCircuitState e ψ) = permuteCircuitState e (g.apply ψ) := by
  funext x
  cases g <;> simp [Steane.embedInstr, Instr.apply, permuteCircuitState, apply1, cnotState, cvqcPrivate12_update_permute]

theorem permuteCircuitState_mul {n : ℕ} (e f : Equiv.Perm (Fin n)) (ψ : QState n) :
    permuteCircuitState e (permuteCircuitState f ψ) = permuteCircuitState (e * f) ψ := by
  funext x
  rfl

theorem permuteCircuitState_one {n : ℕ} (ψ : QState n) : permuteCircuitState 1 ψ = ψ := by
  funext x
  rfl

/-- Three native CNOT operations implement a wire transposition. -/
def brickworkSwap {n : ℕ} (i j : Fin n) (h : i ≠ j) : List (Instr n) :=
  [.cnot i j h, .cnot j i h.symm, .cnot i j h]

theorem brickworkSwap_run {n : ℕ} (i j : Fin n) (h : i ≠ j) (ψ : QState n) :
    runLayer (brickworkSwap i j h) ψ = permuteCircuitState (Equiv.swap i j) ψ := by
  funext x
  let flip (x : Qubits n) (a b : Fin n) := Function.update x b (xor (x b) (x a))
  change ψ (flip (flip (flip x i j) j i) i j) = ψ (x ∘ Equiv.swap i j)
  apply congrArg ψ
  funext k
  by_cases hki : k = i
  · subst k
    simp only [flip, Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_self,
      Function.comp_apply, Equiv.swap_apply_left]
    cases x i <;> cases x j <;> rfl
  · by_cases hkj : k = j
    · subst k
      simp only [flip, Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_self,
        Function.comp_apply, Equiv.swap_apply_right]
      cases x i <;> cases x j <;> rfl
    · simp [flip, Function.update_of_ne hki, Function.update_of_ne hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem cvqcPrivate12_runLayer_append {n : ℕ} (u v : List (Instr n)) (ψ : QState n) :
    runLayer (u ++ v) ψ = runLayer v (runLayer u ψ) := List.foldl_append

/-- A transposition between the endpoints of a row interval, expressed entirely
as swaps between consecutive rows. The center case uses only one swap. -/
def brickworkSwapInterval {n : ℕ} (start distance : ℕ) (h : start + distance < n) : List (Instr n) :=
  match distance with
  | 0 => []
  | 1 => brickworkSwap ⟨start, by omega⟩ ⟨start + 1, h⟩ (by
      intro he
      have hv := congrArg Fin.val he
      change start = start + 1 at hv
      omega)
  | d + 2 =>
      let edge := brickworkSwap ⟨start, by omega⟩ ⟨start + 1, by omega⟩
        (by
          intro he
          have hv := congrArg Fin.val he
          change start = start + 1 at hv
          omega)
      edge ++ brickworkSwapInterval (start + 1) (d + 1) (by omega) ++ edge
termination_by distance

private theorem cvqcPrivate12_related_swaps {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
  apply Equiv.ext
  intro x
  by_cases hxa : x = a
  · subst x
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · by_cases hxb : x = b
    · subst x
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac,
        Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
    · by_cases hxc : x = c
      · subst x
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxc]

theorem brickworkSwapInterval_run {n : ℕ} (start distance : ℕ) (h : start + distance < n)
    (ψ : QState n) : runLayer (brickworkSwapInterval start distance h) ψ =
      permuteCircuitState (Equiv.swap ⟨start, by omega⟩ ⟨start + distance, h⟩) ψ := by
  induction distance using Nat.strong_induction_on generalizing start ψ with
  | h distance ih =>
    cases distance with
    | zero =>
      rw [brickworkSwapInterval]
      simp [runLayer, Equiv.swap_self] <;> rfl
    | succ distance =>
      cases distance with
      | zero => rw [brickworkSwapInterval]; exact brickworkSwap_run _ _ _ _
      | succ d =>
        rw [brickworkSwapInterval, cvqcPrivate12_runLayer_append, cvqcPrivate12_runLayer_append, brickworkSwap_run]
        rw [ih (d + 1) (by omega), brickworkSwap_run, permuteCircuitState_mul, permuteCircuitState_mul]
        congr 1
        let a : Fin n := ⟨start, by omega⟩
        let b : Fin n := ⟨start + 1, by omega⟩
        let c : Fin n := ⟨start + 1 + (d + 1), by omega⟩
        let z : Fin n := ⟨start + (d + 1 + 1), h⟩
        have hc : c = z := Fin.ext (by change start + 1 + (d + 1) = start + (d + 1 + 1); omega)
        have hab : a ≠ b := by intro he; have hv := congrArg Fin.val he; dsimp only [a, b] at hv; omega
        have hbc : b ≠ c := by intro he; have hv := congrArg Fin.val he; dsimp only [b, c] at hv; omega
        have hac : a ≠ c := by intro he; have hv := congrArg Fin.val he; dsimp only [a, c] at hv; omega
        change Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a z
        rw [← hc]
        exact cvqcPrivate12_related_swaps a b c hab hbc hac

/-- The vertical compiler only needs CNOTs between adjacent rows. -/
def BrickworkAdjacent {n : ℕ} : Instr n → Prop
  | .cnot i j _ => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _ => True

theorem brickworkSwap_adjacent {n : ℕ} (i j : Fin n) (h : i ≠ j) (next : i.val + 1 = j.val)
    {g : Instr n} (hg : g ∈ brickworkSwap i j h) : BrickworkAdjacent g := by
  simp only [brickworkSwap, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [BrickworkAdjacent, next]

theorem brickworkSwapInterval_adjacent {n : ℕ} (start distance : ℕ) (h : start + distance < n) :
    ∀ g ∈ brickworkSwapInterval start distance h, BrickworkAdjacent g := by
  induction distance using Nat.strong_induction_on generalizing start with
  | h distance ih =>
    cases distance with
    | zero => simp [brickworkSwapInterval]
    | succ distance =>
      cases distance with
      | zero =>
        rw [brickworkSwapInterval]
        exact fun _ hg => brickworkSwap_adjacent _ _ _ rfl hg
      | succ d =>
        rw [brickworkSwapInterval]
        simp only [List.mem_append]
        intro g hg
        rcases hg with (hFirst | hMiddle) | hLast
        · exact brickworkSwap_adjacent _ _ _ rfl hFirst
        · exact ih (d + 1) (by omega) (start + 1) (by omega) g hMiddle
        · exact brickworkSwap_adjacent _ _ _ rfl hLast

theorem brickworkSwapInterval_length_le {n : ℕ} (start distance : ℕ) (h : start + distance < n) :
    (brickworkSwapInterval start distance h).length ≤ 6 * distance := by
  induction distance using Nat.strong_induction_on generalizing start with
  | h distance ih =>
    cases distance with
    | zero => simp [brickworkSwapInterval]
    | succ distance =>
      cases distance with
      | zero => simp [brickworkSwapInterval, brickworkSwap]
      | succ d =>
        rw [brickworkSwapInterval]
        have he := ih (d + 1) (by omega) (start + 1) (by omega)
        simp only [List.length_append, brickworkSwap, List.length_cons, List.length_nil]
        omega

/-- Route either ordering of the same two coordinates. -/
def brickworkWireSwap {n : ℕ} (i j : Fin n) : List (Instr n) :=
  if h : i.val ≤ j.val then brickworkSwapInterval i.val (j.val - i.val) (by have := j.isLt; omega)
  else brickworkSwapInterval j.val (i.val - j.val) (by have := i.isLt; omega)

theorem brickworkWireSwap_run {n : ℕ} (i j : Fin n) (ψ : QState n) :
    runLayer (brickworkWireSwap i j) ψ = permuteCircuitState (Equiv.swap i j) ψ := by
  unfold brickworkWireSwap
  split
  · next hij =>
    rw [brickworkSwapInterval_run]
    have hEnd : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin n) = j :=
      Fin.ext (by change i.val + (j.val - i.val) = j.val; omega)
    rw [hEnd]
  · next hij =>
    rw [brickworkSwapInterval_run]
    have hEnd : (⟨j.val + (i.val - j.val), by have := i.isLt; omega⟩ : Fin n) = i :=
      Fin.ext (by change j.val + (i.val - j.val) = i.val; omega)
    rw [hEnd, Equiv.swap_comm j i]

theorem brickworkWireSwap_adjacent {n : ℕ} (i j : Fin n) (g : Instr n) (hg : g ∈ brickworkWireSwap i j) :
    BrickworkAdjacent g := by
  unfold brickworkWireSwap at hg
  split at hg <;> exact brickworkSwapInterval_adjacent _ _ _ _ hg

theorem brickworkWireSwap_length_le {n : ℕ} (i j : Fin n) : (brickworkWireSwap i j).length ≤ 6 * n := by
  unfold brickworkWireSwap
  split
  · exact (brickworkSwapInterval_length_le _ _ _).trans (by have := j.isLt; omega)
  · exact (brickworkSwapInterval_length_le _ _ _).trans (by have := i.isLt; omega)

/-- The neighbor of the control on the same side as the target. -/
def nearControl {n : ℕ} (control target : Fin n) (_h : control ≠ target) : Fin n :=
  if hh : control.val < target.val then ⟨control.val + 1, by have := target.isLt; omega⟩
  else ⟨control.val - 1, by have := control.isLt; omega⟩

private theorem cvqcPrivate12_nearControl_adjacent {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    control.val + 1 = (nearControl control target h).val ∨ (nearControl control target h).val + 1 = control.val := by
  have hNe : control.val ≠ target.val := fun he => h (Fin.ext he)
  unfold nearControl
  split
  · exact Or.inl rfl
  · apply Or.inr
    change control.val - 1 + 1 = control.val
    omega

private theorem cvqcPrivate12_nearControl_ne {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    control ≠ nearControl control target h := by
  intro he
  have he' := congrArg Fin.val he
  rcases cvqcPrivate12_nearControl_adjacent _ _ h with hh | hh <;> omega

/-- Move only the target coordinate next to the control and uncompute that
permutation after applying a single neighboring CNOT. -/
def brickworkRouteCNOT {n : ℕ} (control target : Fin n) (h : control ≠ target) : List (Instr n) :=
  let near := nearControl control target h
  let route := brickworkWireSwap target near
  route ++ [.cnot control near (cvqcPrivate12_nearControl_ne _ _ h)] ++ route

theorem brickworkRouteCNOT_run {n : ℕ} (control target : Fin n) (h : control ≠ target) (ψ : QState n) :
    runLayer (brickworkRouteCNOT control target h) ψ = (Instr.cnot control target h).apply ψ := by
  let near := nearControl control target h
  let p := Equiv.swap target near
  let g := Instr.cnot control target h
  let route := brickworkWireSwap target near
  have hFixed : p control = control := Equiv.swap_apply_of_ne_of_ne h (cvqcPrivate12_nearControl_ne _ _ h)
  have hMove : p target = near := Equiv.swap_apply_left _ _
  have hGate : Steane.embedInstr p.toEmbedding g = Instr.cnot control near (cvqcPrivate12_nearControl_ne _ _ h) := by
    change Instr.cnot (p control) (p target) _ = _
    simp only [hFixed, hMove]
  change runLayer (route ++ [Instr.cnot control near (cvqcPrivate12_nearControl_ne control target h)] ++ route) ψ = g.apply ψ
  rw [cvqcPrivate12_runLayer_append, cvqcPrivate12_runLayer_append]
  change runLayer route ((Instr.cnot control near (cvqcPrivate12_nearControl_ne control target h)).apply (runLayer route ψ)) =
    g.apply ψ
  simp only [route, brickworkWireSwap_run]
  rw [← hGate, permuteCircuitState_instr, permuteCircuitState_mul]
  have hInv : p * p = 1 := Equiv.swap_mul_self _ _
  rw [hInv, permuteCircuitState_one]

theorem brickworkRouteCNOT_adjacent {n : ℕ} (control target : Fin n) (h : control ≠ target)
    (g : Instr n) (hg : g ∈ brickworkRouteCNOT control target h) : BrickworkAdjacent g := by
  simp only [brickworkRouteCNOT, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hh | rfl) | hh
  · exact brickworkWireSwap_adjacent _ _ _ hh
  · exact cvqcPrivate12_nearControl_adjacent _ _ h
  · exact brickworkWireSwap_adjacent _ _ _ hh

theorem brickworkRouteCNOT_length_le {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    (brickworkRouteCNOT control target h).length ≤ 12 * n + 1 := by
  simp only [brickworkRouteCNOT, List.length_append, List.length_cons, List.length_nil]
  have he := brickworkWireSwap_length_le target (nearControl control target h)
  omega

/-- The nearest-row word for one native instruction. -/
def brickworkRouteInstruction {n : ℕ} (g : Instr n) : List (Instr n) :=
  match g with
  | .cnot i j h => brickworkRouteCNOT i j h
  | g => [g]

/-- A native circuit can be recompiled onto the original ordered rows using
adjacent CNOT gates and the same single-wire operations. All SWAPs are undone. -/
def brickworkNearestCircuit {n : ℕ} (c : Layered n) : Layered n :=
  singletonLayers [c.flatten.flatMap brickworkRouteInstruction]

theorem brickworkNearestCircuit_flatten {n : ℕ} (c : Layered n) :
    (brickworkNearestCircuit c).flatten = c.flatten.flatMap brickworkRouteInstruction := by
  simpa only [brickworkNearestCircuit,singletonLayers,List.flatten_cons,List.flatten_nil,List.append_nil,List.flatMap]
    using List.flatMap_singleton' (c.flatten.flatMap brickworkRouteInstruction)

theorem brickworkNearestCircuit_run {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered (brickworkNearestCircuit c) ψ = runLayered c ψ := by
  have hGate (g : Instr n) (φ : QState n) : runLayer (brickworkRouteInstruction g) φ = g.apply φ := by
    cases g
    · rfl
    · rfl
    · rfl
    · rfl
    · exact brickworkRouteCNOT_run _ _ _ _
  have hWord (w : List (Instr n)) (φ : QState n) :
      runLayer (w.flatMap brickworkRouteInstruction) φ = runLayer w φ := by
    induction w generalizing φ with
    | nil => rfl
    | cons g w ih =>
      rw [List.flatMap_cons, cvqcPrivate12_runLayer_append, hGate, ih]
      rfl
  rw [brickworkNearestCircuit, singletonLayers_run, runLayered_eq_runLayer_flatten c]
  exact hWord c.flatten ψ

theorem brickworkNearestCircuit_adjacency {n : ℕ} (c : Layered n) :
    ∀ l ∈ brickworkNearestCircuit c, ∀ g ∈ l, BrickworkAdjacent g := by
  intro l hl g hg
  unfold brickworkNearestCircuit singletonLayers at hl
  have hFlat : ([c.flatten.flatMap brickworkRouteInstruction] : Layered n).flatten =
      c.flatten.flatMap brickworkRouteInstruction := by simp
  rw [hFlat] at hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  simp only [List.mem_singleton] at hg
  subst g
  obtain ⟨original, _, hj⟩ := List.mem_flatMap.mp hj
  cases original
  · simp [brickworkRouteInstruction] at hj
    subst j
    trivial
  · simp [brickworkRouteInstruction] at hj
    subst j
    trivial
  · simp [brickworkRouteInstruction] at hj
    subst j
    trivial
  · simp [brickworkRouteInstruction] at hj
    subst j
    trivial
  · exact brickworkRouteCNOT_adjacent _ _ _ j hj

theorem brickworkNearestCircuit_numInstr_le {n : ℕ} (c : Layered n) :
    numInstr (brickworkNearestCircuit c) ≤ (12 * n + 1) * numInstr c := by
  have hi (g : Instr n) : (brickworkRouteInstruction g).length ≤ 12 * n + 1 := by
    cases g
    · simp [brickworkRouteInstruction]
    · simp [brickworkRouteInstruction]
    · simp [brickworkRouteInstruction]
    · simp [brickworkRouteInstruction]
    · exact brickworkRouteCNOT_length_le _ _ _
  have hw (w : List (Instr n)) : (w.flatMap brickworkRouteInstruction).length ≤ (12 * n + 1) * w.length := by
    induction w with
    | nil => simp
    | cons g w ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      exact (Nat.add_le_add (hi g) ih).trans_eq (Nat.add_comm _ _)
  rw [brickworkNearestCircuit, singletonLayers_numInstr]
  simpa only [numInstr, List.map_cons, List.map_nil, List.sum_singleton, List.length_flatten] using hw c.flatten

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkPlacement


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker

private abbrev cvqcPrivate13_Pair := Bool × Bool

private abbrev cvqcPrivate13_Outside (leading pairs trailing : ℕ) (j : Fin pairs) :=
  ({ i : Fin pairs // i ≠ j } → cvqcPrivate13_Pair) × ((Fin leading ⊕ Fin trailing) → Bool)

private def cvqcPrivate13_splitPair (leading pairs trailing : ℕ) (j : Fin pairs) :
    Qubits (leading + (pairs * 2 + trailing)) ≃ cvqcPrivate13_Pair × cvqcPrivate13_Outside leading pairs trailing j :=
  (brickworkRowGrouping leading pairs trailing).trans
    ((Equiv.prodCongr (Equiv.funSplitAt j cvqcPrivate13_Pair) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The upper row of an embedded gate is followed by its lower row in the actual
circuit order. -/
def brickworkPairEmbedding (leading pairs trailing : ℕ) (j : Fin pairs) :
    Fin 2 ↪ Fin (leading + (pairs * 2 + trailing)) where
  toFun b := brickworkRowAddresses leading pairs trailing (.inl (j, finTwoEquiv b))
  inj' := by
    intro a b h
    have he := (brickworkRowAddresses leading pairs trailing).injective h
    exact finTwoEquiv.injective ((Prod.mk.inj (Sum.inl.inj he)).2)

theorem brickworkPairEmbedding_val (leading pairs trailing : ℕ) (j : Fin pairs) (b : Fin 2) :
    (brickworkPairEmbedding leading pairs trailing j b).val = leading + 2 * j.val + b.val := by
  change (brickworkRowAddresses leading pairs trailing (.inl (j, finTwoEquiv b))).val = _
  rw [brickworkRowAddresses_pair]
  fin_cases b <;> rfl

private noncomputable def cvqcPrivate13_placedPair (leading pairs trailing : ℕ) (j : Fin pairs)
    (A : Matrix cvqcPrivate13_Pair cvqcPrivate13_Pair ℂ) :
    Matrix (Qubits (leading + (pairs * 2 + trailing))) (Qubits (leading + (pairs * 2 + trailing))) ℂ :=
  let e := cvqcPrivate13_splitPair leading pairs trailing j
  (A ⊗ₖ (1 : Matrix (cvqcPrivate13_Outside leading pairs trailing j) _ ℂ)).submatrix e e

private theorem cvqcPrivate13_placedPair_one (leading pairs trailing : ℕ) (j : Fin pairs) :
    cvqcPrivate13_placedPair leading pairs trailing j 1 = 1 := by
  unfold cvqcPrivate13_placedPair
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem cvqcPrivate13_placedPair_mul (leading pairs trailing : ℕ) (j : Fin pairs) (A B : Matrix cvqcPrivate13_Pair cvqcPrivate13_Pair ℂ) :
    cvqcPrivate13_placedPair leading pairs trailing j A * cvqcPrivate13_placedPair leading pairs trailing j B =
      cvqcPrivate13_placedPair leading pairs trailing j (A * B) := by
  simp only [cvqcPrivate13_placedPair, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem cvqcPrivate13_placedPair_smul (leading pairs trailing : ℕ) (j : Fin pairs) (a : ℂ) (A : Matrix cvqcPrivate13_Pair cvqcPrivate13_Pair ℂ) :
    cvqcPrivate13_placedPair leading pairs trailing j (a • A) = a • cvqcPrivate13_placedPair leading pairs trailing j A := by
  ext x y
  simp [cvqcPrivate13_placedPair, Matrix.kroneckerMap_apply, mul_assoc]

private theorem cvqcPrivate13_prod_one_eq {ι β : Type*} [Fintype ι] [DecidableEq β] (x y : ι → β) :
    (∏ i, (1 : Matrix β β ℂ) (x i) (y i)) = (1 : Matrix (ι → β) _ ℂ) x y := by
  classical
  exact congrFun (congrFun (rowTensor_one (I := ι) (A := β)) x) y

/-- Only one adjacent pair carries a gate. All other pairs use the identity
angles and the same public vertical edges. -/
def brickworkPlacedInstruction {pairs : ℕ} (j : Fin pairs) (g : BrickworkTileInstruction) :
    Fin pairs → BrickworkTileInstruction := Function.update (fun _ => .identity) j g

private theorem cvqcPrivate13_placedInstruction_same {pairs : ℕ} (j : Fin pairs) (g : BrickworkTileInstruction) :
    brickworkPlacedInstruction j g j = g := by simp [brickworkPlacedInstruction]

private theorem cvqcPrivate13_placedInstruction_other {pairs : ℕ} (j : Fin pairs) (g : BrickworkTileInstruction)
    (i : { i : Fin pairs // i ≠ j }) : brickworkPlacedInstruction j g i.1 = .identity :=
  Function.update_of_ne i.2 _ _

private theorem cvqcPrivate13_orderedBrickworkStrip_place (leading pairs trailing : ℕ) (j : Fin pairs)
    (g : BrickworkTileInstruction) :
    orderedBrickworkStrip leading pairs trailing (brickworkPlacedInstruction j g) =
      cvqcPrivate13_placedPair leading pairs trailing j (brickworkPhysicalTile g) := by
  classical
  let p := brickworkPlacedInstruction j g
  have hp : (∏ i, (p i).phase) = g.phase := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
    simp only [p, cvqcPrivate13_placedInstruction_same, cvqcPrivate13_placedInstruction_other, BrickworkTileInstruction.phase]
    rw [Finset.prod_const_one, mul_one]
  have h := (orderedBrickworkStrip_eq leading pairs trailing p).2
  rw [hp] at h
  rw [h, brickworkPhysicalTile, BrickworkTileInstruction.tile_eq, cvqcPrivate13_placedPair_smul]
  congr 1
  ext x y
  simp only [cvqcPrivate13_placedPair, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, rowTensor, Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [p, cvqcPrivate13_placedInstruction_same, cvqcPrivate13_placedInstruction_other,
    BrickworkTileInstruction.ideal, cvqcPrivate13_prod_one_eq]
  simp only [cvqcPrivate13_splitPair, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem cvqcPrivate13_splitPair_bit (leading pairs trailing : ℕ) (j : Fin pairs)
    (x : Qubits (leading + (pairs * 2 + trailing))) :
    brickworkPairBits (cvqcPrivate13_splitPair leading pairs trailing j x).1 =
      x ∘ brickworkPairEmbedding leading pairs trailing j := by
  funext i
  fin_cases i <;> rfl

private theorem cvqcPrivate13_splitPair_replace (leading pairs trailing : ℕ) (j : Fin pairs)
    (x : Qubits (leading + (pairs * 2 + trailing))) (p : cvqcPrivate13_Pair) :
    (cvqcPrivate13_splitPair leading pairs trailing j).symm (p, (cvqcPrivate13_splitPair leading pairs trailing j x).2) =
      Steane.replaceBits (brickworkPairEmbedding leading pairs trailing j) x (brickworkPairBits p) := by
  let addr := brickworkRowAddresses leading pairs trailing
  let reg := brickworkPairEmbedding leading pairs trailing j
  apply (cvqcPrivate13_splitPair leading pairs trailing j).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · apply Prod.ext
    · change p.1 = Steane.replaceBits reg x (brickworkPairBits p) (reg 0)
      exact (Steane.replaceBits_inside reg x (brickworkPairBits p) 0).symm
    · change p.2 = Steane.replaceBits reg x (brickworkPairBits p) (reg 1)
      exact (Steane.replaceBits_inside reg x (brickworkPairBits p) 1).symm
  · apply Prod.ext
    · funext k
      apply Prod.ext
      · change x (addr (.inl (k.1, false))) =
          Steane.replaceBits reg x (brickworkPairBits p) (addr (.inl (k.1, false)))
        rw [Steane.replaceBits_outside]
        rintro ⟨i, hi⟩
        exact k.2 ((Prod.mk.inj (Sum.inl.inj (addr.injective hi))).1.symm)
      · change x (addr (.inl (k.1, true))) =
          Steane.replaceBits reg x (brickworkPairBits p) (addr (.inl (k.1, true)))
        rw [Steane.replaceBits_outside]
        rintro ⟨i, hi⟩
        exact k.2 ((Prod.mk.inj (Sum.inl.inj (addr.injective hi))).1.symm)
    · funext k
      change x (addr (.inr k)) = Steane.replaceBits reg x (brickworkPairBits p) (addr (.inr k))
      rw [Steane.replaceBits_outside]
      rintro ⟨i, hi⟩
      cases addr.injective hi

private theorem cvqcPrivate13_placedPair_apply (leading pairs trailing : ℕ) (j : Fin pairs)
    (g : Instr 2) (ψ : QState (leading + (pairs * 2 + trailing))) :
    (cvqcPrivate13_placedPair leading pairs trailing j (nativePairOperator g)).mulVec ψ =
      (Steane.embedInstr (brickworkPairEmbedding leading pairs trailing j) g).apply ψ := by
  classical
  let e := cvqcPrivate13_splitPair leading pairs trailing j
  let reg := brickworkPairEmbedding leading pairs trailing j
  funext x
  have hFiber (y : cvqcPrivate13_Pair) : ψ (e.symm (y, (e x).2)) = ψ (Steane.replaceBits reg x (brickworkPairBits y)) := by
    exact congrArg ψ (cvqcPrivate13_splitPair_replace leading pairs trailing j x y)
  have hMul : (cvqcPrivate13_placedPair leading pairs trailing j (nativePairOperator g)).mulVec ψ x =
      (nativePairOperator g).mulVec (fun y => ψ (Steane.replaceBits reg x (brickworkPairBits y))) (e x).1 := by
    unfold cvqcPrivate13_placedPair
    change ((nativePairOperator g ⊗ₖ (1 : Matrix (cvqcPrivate13_Outside leading pairs trailing j) _ ℂ)).submatrix e e).mulVec ψ x = _
    rw [Matrix.submatrix_mulVec_equiv]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, hFiber]
  rw [hMul]
  change (nativePairOperator g).mulVec ((fun y => ψ (Steane.replaceBits reg x y)) ∘ brickworkPairBits) (e x).1 = _
  rw [nativePairOperator_apply, cvqcPrivate13_splitPair_bit]
  have h := Steane.runEmbedded_apply reg [[g]] ψ x
  exact h.symm

/-- A chronological list of the physical strips with a common matching. A
compiler can separate any two with an identity strip of the other matching. -/
noncomputable def brickworkPlacedStripWord (leading pairs trailing : ℕ) (j : Fin pairs)
    (gs : List BrickworkTileInstruction) :
    Matrix (Qubits (leading + (pairs * 2 + trailing))) (Qubits (leading + (pairs * 2 + trailing))) ℂ :=
  (gs.reverse.map (orderedBrickworkStrip leading pairs trailing ∘ brickworkPlacedInstruction j)).prod

private theorem cvqcPrivate13_brickworkPlacedStripWord_operator (leading pairs trailing : ℕ) (j : Fin pairs)
    (gs : List BrickworkTileInstruction) :
    brickworkPlacedStripWord leading pairs trailing j gs =
      cvqcPrivate13_placedPair leading pairs trailing j (brickworkTileProduct brickworkPhysicalTile gs) := by
  induction gs with
  | nil => exact (cvqcPrivate13_placedPair_one leading pairs trailing j).symm
  | cons g gs ih =>
    simp only [brickworkPlacedStripWord, brickworkTileProduct, List.reverse_cons, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, Function.comp_apply]
    rw [cvqcPrivate13_orderedBrickworkStrip_place, ← cvqcPrivate13_placedPair_mul]
    exact congrArg (fun A => A * cvqcPrivate13_placedPair leading pairs trailing j (brickworkPhysicalTile g)) ih

/-- Running the public strips for one native pair instruction gives the exact
native action on the original ordered wires, up to a unit global phase. -/
theorem brickworkPlacedStripWord_apply (leading pairs trailing : ℕ) (j : Fin pairs)
    (g : Instr 2) (ψ : QState (leading + (pairs * 2 + trailing))) :
    let a := ((brickworkNativeTileWord g).map BrickworkTileInstruction.phase).prod
    ‖a‖ = 1 ∧ (brickworkPlacedStripWord leading pairs trailing j (brickworkNativeTileWord g)).mulVec ψ =
      a • (Steane.embedInstr (brickworkPairEmbedding leading pairs trailing j) g).apply ψ := by
  have h := brickworkNativeTileWord_exact g
  exact ⟨h.1, by rw [cvqcPrivate13_brickworkPlacedStripWord_operator, h.2, cvqcPrivate13_placedPair_smul,
    Matrix.smul_mulVec, cvqcPrivate13_placedPair_apply]⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkProgram


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- A gate confined to two adjacent rows. The upper row also specifies the
parity of the public vertical-edge matching carrying the gate. -/
structure BrickworkPairGate (rows : ℕ) where
  upper : Fin (rows - 1)
  instr : Instr 2

/-- The actual circuit wires occupied by one adjacent pair. -/
def consecutiveBrickworkWires {rows : ℕ} (upper : Fin (rows - 1)) : Fin 2 ↪ Fin rows where
  toFun i := ⟨upper.val + i.val, by have := upper.isLt; have := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change upper.val + i.val = upper.val + j.val at hv
    omega

def BrickworkPairGate.native {rows : ℕ} (g : BrickworkPairGate rows) : Instr rows :=
  Steane.embedInstr (consecutiveBrickworkWires g.upper) g.instr

private def cvqcPrivate14_onRow {rows : ℕ} (hRows : 2 ≤ rows) (i : Fin rows) (g : Fin 2 → Instr 2) :
    BrickworkPairGate rows :=
  if h : i.val + 1 < rows then ⟨⟨i.val, by omega⟩, g 0⟩
  else ⟨⟨i.val - 1, by have := i.isLt; omega⟩, g 1⟩

private theorem cvqcPrivate14_onRow_native {rows : ℕ} (hRows : 2 ≤ rows) (i : Fin rows)
    (g : Fin 2 → Instr 2) (G : Fin rows → Instr rows)
    (hg : ∀ (e : Fin 2 ↪ Fin rows) j, Steane.embedInstr e (g j) = G (e j)) :
    (cvqcPrivate14_onRow hRows i g).native = G i := by
  unfold cvqcPrivate14_onRow
  split
  · rw [BrickworkPairGate.native, hg]
    rfl
  · rw [BrickworkPairGate.native, hg]
    congr 1
    apply Fin.ext
    change i.val - 1 + 1 = i.val
    have := i.isLt
    omega

private def cvqcPrivate14_onAdjacentCNOT {rows : ℕ} (i j : Fin rows)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) : BrickworkPairGate rows :=
  if hij : i.val + 1 = j.val then
    ⟨⟨i.val, by have := j.isLt; omega⟩, .cnot 0 1 (by decide)⟩
  else
    ⟨⟨j.val, by have := i.isLt; omega⟩, .cnot 1 0 (by decide)⟩

private theorem cvqcPrivate14_onAdjacentCNOT_native {rows : ℕ} (i j : Fin rows) (hij : i ≠ j)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (cvqcPrivate14_onAdjacentCNOT i j h).native = .cnot i j hij := by
  unfold cvqcPrivate14_onAdjacentCNOT
  split
  · rename_i hNext
    change Instr.cnot _ _ _ = _
    have ha : consecutiveBrickworkWires (rows := rows) ⟨i.val, by have := j.isLt; omega⟩ 0 = i := rfl
    have hb : consecutiveBrickworkWires (rows := rows) ⟨i.val, by have := j.isLt; omega⟩ 1 = j := Fin.ext hNext
    congr 1
  · rename_i hNext
    have hRev := h.resolve_left hNext
    change Instr.cnot _ _ _ = _
    have ha : consecutiveBrickworkWires (rows := rows) ⟨j.val, by have := i.isLt; omega⟩ 1 = i := Fin.ext hRev
    have hb : consecutiveBrickworkWires (rows := rows) ⟨j.val, by have := i.isLt; omega⟩ 0 = j := rfl
    congr 1

/-- Assign a native nearest-row gate to a concrete public row pair. -/
def brickworkPairGate {rows : ℕ} (hRows : 2 ≤ rows) (g : Instr rows)
    (hg : BrickworkAdjacent g) : BrickworkPairGate rows :=
  match g with
  | .h i => cvqcPrivate14_onRow hRows i .h
  | .s i => cvqcPrivate14_onRow hRows i .s
  | .t i => cvqcPrivate14_onRow hRows i .t
  | .x i => cvqcPrivate14_onRow hRows i .x
  | .cnot i j _ => cvqcPrivate14_onAdjacentCNOT i j hg

theorem brickworkPairGate_native {rows : ℕ} (hRows : 2 ≤ rows) (g : Instr rows) (hg : BrickworkAdjacent g) :
    (brickworkPairGate hRows g hg).native = g := by
  cases g
  · exact cvqcPrivate14_onRow_native hRows _ _ _ (fun _ _ => rfl)
  · exact cvqcPrivate14_onRow_native hRows _ _ _ (fun _ _ => rfl)
  · exact cvqcPrivate14_onRow_native hRows _ _ _ (fun _ _ => rfl)
  · exact cvqcPrivate14_onRow_native hRows _ _ _ (fun _ _ => rfl)
  · exact cvqcPrivate14_onAdjacentCNOT_native _ _ _ hg

/-- Physical row count after adding two spare rows. Every original row can be
placed in an adjacent pair, including when the input has zero or one wire. -/
def brickworkPaddedCircuit {n : ℕ} (c : Layered n) : Layered (n + 2) :=
  Steane.embedCircuit (Fin.castLEEmb (Nat.le_add_right n 2)) c

def brickworkRoutedProgram {n : ℕ} (c : Layered n) : List (BrickworkPairGate (n + 2)) :=
  let r := brickworkNearestCircuit (brickworkPaddedCircuit c)
  r.flatten.attach.map fun g => brickworkPairGate (by omega) g.val (by
    obtain ⟨l, hl, hg⟩ := List.mem_flatten.mp g.property
    exact brickworkNearestCircuit_adjacency _ l hl g.val hg)

theorem brickworkRoutedProgram_native {n : ℕ} (c : Layered n) :
    (brickworkRoutedProgram c).map BrickworkPairGate.native =
      (brickworkNearestCircuit (brickworkPaddedCircuit c)).flatten := by
  simp [brickworkRoutedProgram, List.map_map, Function.comp_def, brickworkPairGate_native]

theorem brickworkRoutedProgram_length {n : ℕ} (c : Layered n) :
    (brickworkRoutedProgram c).length ≤ (12 * (n + 2) + 1) * numInstr c := by
  have hpad : numInstr (brickworkPaddedCircuit c) = numInstr c := by
    simp [brickworkPaddedCircuit, Steane.embedCircuit, numInstr, List.map_map, Function.comp_def]
  rw [← hpad]
  simpa only [brickworkRoutedProgram, List.length_map, List.length_attach, List.length_flatten, numInstr] using
    brickworkNearestCircuit_numInstr_le (brickworkPaddedCircuit c)


/-- A CNOT's public row pair and its tile order determine the direction
of the logical CNOT on those two neighboring rows. -/
theorem brickworkPairGate_cnot_tile {rows : ℕ} (hr : 2 ≤ rows) (i j : Fin rows) (h : i ≠ j)
    (ha : BrickworkAdjacent (.cnot i j h)) :
    let p := brickworkPairGate hr (.cnot i j h) ha
    p.upper.val = min i.val j.val ∧
      brickworkNativeTileWord p.instr = [if i.val < j.val then .upperCNOT else .lowerCNOT] := by
  change (cvqcPrivate14_onAdjacentCNOT i j ha).upper.val = _ ∧ brickworkNativeTileWord (cvqcPrivate14_onAdjacentCNOT i j ha).instr = _
  by_cases he : i.val+1 = j.val
  · have hLt : i.val < j.val := by omega
    unfold cvqcPrivate14_onAdjacentCNOT
    rw [dif_pos he,Nat.min_eq_left hLt.le,if_pos hLt]
    exact ⟨rfl,rfl⟩
  · have hLt : j.val < i.val := by
      have he' := ha.resolve_left he
      omega
    unfold cvqcPrivate14_onAdjacentCNOT
    rw [dif_neg he,Nat.min_eq_right hLt.le,if_neg hLt.not_gt]
    exact ⟨rfl,rfl⟩

/-- With a spare row below it, a single-wire gate is always on the upper
endpoint of the pair starting at its own row. -/
theorem brickworkPairGate_h_tile {rows : ℕ} (hr : 2 ≤ rows) (i : Fin rows) (hi : i.val+1 < rows) :
    let p := brickworkPairGate hr (.h i) (by trivial)
    p.upper.val = i.val ∧ brickworkNativeTileWord p.instr = [.upperH] := by
  change (cvqcPrivate14_onRow hr i .h).upper.val = _ ∧ brickworkNativeTileWord (cvqcPrivate14_onRow hr i .h).instr = _
  rw [cvqcPrivate14_onRow,dif_pos hi]
  exact ⟨rfl,rfl⟩

theorem brickworkPairGate_s_tile {rows : ℕ} (hr : 2 ≤ rows) (i : Fin rows) (hi : i.val+1 < rows) :
    let p := brickworkPairGate hr (.s i) (by trivial)
    p.upper.val = i.val ∧ brickworkNativeTileWord p.instr = [.upperT,.upperT] := by
  change (cvqcPrivate14_onRow hr i .s).upper.val = _ ∧ brickworkNativeTileWord (cvqcPrivate14_onRow hr i .s).instr = _
  rw [cvqcPrivate14_onRow,dif_pos hi]
  exact ⟨rfl,rfl⟩

theorem brickworkPairGate_t_tile {rows : ℕ} (hr : 2 ≤ rows) (i : Fin rows) (hi : i.val+1 < rows) :
    let p := brickworkPairGate hr (.t i) (by trivial)
    p.upper.val = i.val ∧ brickworkNativeTileWord p.instr = [.upperT] := by
  change (cvqcPrivate14_onRow hr i .t).upper.val = _ ∧ brickworkNativeTileWord (cvqcPrivate14_onRow hr i .t).instr = _
  rw [cvqcPrivate14_onRow,dif_pos hi]
  exact ⟨rfl,rfl⟩

theorem brickworkPairGate_x_tile {rows : ℕ} (hr : 2 ≤ rows) (i : Fin rows) (hi : i.val+1 < rows) :
    let p := brickworkPairGate hr (.x i) (by trivial)
    p.upper.val = i.val ∧ brickworkNativeTileWord p.instr =
      [.upperH,.upperT,.upperT,.upperT,.upperT,.upperH] := by
  change (cvqcPrivate14_onRow hr i .x).upper.val = _ ∧ brickworkNativeTileWord (cvqcPrivate14_onRow hr i .x).instr = _
  rw [cvqcPrivate14_onRow,dif_pos hi]
  exact ⟨rfl,rfl⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCopyBrickworkHorizontal


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- The fresh keys, masks and raw reports for one complete horizontal column.
The incoming keys are carried from the previous public sweep action. -/
structure RealCopyColumnRecord (rows : ℕ) where
  successorKey : Fin rows → RealCopyWireKey
  mask : Fin rows → ZMod 2
  report : Fin rows → Bool

def RealCopyColumnRecord.site {rows : ℕ} (record : RealCopyColumnRecord rows)
    (angle : Fin rows → ZMod 8) (key : Fin rows → RealCopyWireKey) (row : Fin rows) :
    RealTeleportSite :=
  ⟨angle row, (key row).1, (record.successorKey row).1, record.mask row,
    (key row).2, (record.successorKey row).2, record.report row⟩

/-- The exact updated X and T exponents after the decoded teleportation report
on each row. -/
def RealCopyColumnRecord.outgoingKey {rows : ℕ} (record : RealCopyColumnRecord rows)
    (key : Fin rows → RealCopyWireKey) : Fin rows → RealCopyWireKey := fun row =>
  let new := record.successorKey row
  let k := updateCZ (key row).1 (key row).2 new.1 new.2
  teleportOutputKeyEquiv (decodedTeleportBit (record.report row) (record.mask row)) (k.2.2.1, k.2.2.2)

noncomputable def realCopyLogicalHorizontal {rows : ℕ} (angle : Fin rows → ZMod 8) :
    Matrix (Qubits rows) (Qubits rows) ℂ := rowTensor fun row => brickworkStep (angle row)

/-- The horizontal transport with the row-wise retained key update as actual data.
Every raw report has probability two to the negative number of rows, also on
arbitrary entangled rows. -/
theorem realCopyBrickworkHorizontal_transport {rows : ℕ} (record : RealCopyColumnRecord rows)
    (angle : Fin rows → ZMod 8) (key : Fin rows → RealCopyWireKey) :
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ∧
      realCopyColumnCiphertext (record.site angle key) * realCopyRowPad key =
        c • (realCopyRowPad (record.outgoingKey key) * realCopyLogicalHorizontal angle) := by
  simpa only [Fintype.card_fin, RealTeleportSite.incomingPad, RealTeleportSite.outgoingPad,
    RealTeleportSite.logicalGate, RealCopyColumnRecord.site, RealCopyColumnRecord.outgoingKey,
    realCopyRowPad, realCopyWirePad, realCopyLogicalHorizontal, brickworkStep] using
    realCopyColumnCiphertext_transport (record.site angle key)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkCompilation


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- One even strip followed by one odd strip. Independently programmed
blocks can be concatenated while keeping the public matching sequence. -/
structure BrickworkStripPair (rows : ℕ) where
  even : Fin (brickworkPairs rows 0) → BrickworkTileInstruction
  odd : Fin (brickworkPairs rows 1) → BrickworkTileInstruction

def brickworkRowCast {width rows : ℕ} (h : width = rows) : Qubits rows ≃ Qubits width :=
  Equiv.arrowCongr (finCongr h.symm) (Equiv.refl Bool)

noncomputable def brickworkReindexStrip {width rows : ℕ} (h : width = rows)
    (M : Matrix (Qubits width) (Qubits width) ℂ) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  M.submatrix (brickworkRowCast h) (brickworkRowCast h)

private theorem cvqcPrivate16_reindexStrip_mul {width rows : ℕ} (h : width = rows)
    (A B : Matrix (Qubits width) (Qubits width) ℂ) :
    brickworkReindexStrip h (A * B) = brickworkReindexStrip h A * brickworkReindexStrip h B := by
  exact (Matrix.submatrix_mul_equiv A B _ _ _).symm

private theorem cvqcPrivate16_reindexStrip_one {width rows : ℕ} (h : width = rows) :
    brickworkReindexStrip h (1 : Matrix (Qubits width) (Qubits width) ℂ) = 1 :=
  Matrix.submatrix_one_equiv _

noncomputable def brickworkStripOn {rows leading : ℕ} (hLead : leading ≤ rows)
    (g : Fin (brickworkPairs rows leading) → BrickworkTileInstruction) :
    Matrix (Qubits rows) (Qubits rows) ℂ :=
  brickworkReindexStrip (brickworkRowLayout_width rows leading hLead)
    (orderedBrickworkStrip leading (brickworkPairs rows leading) (brickworkTrailing rows leading) g)

private theorem cvqcPrivate16_stripOn_idle {rows leading : ℕ} (hLead : leading ≤ rows) :
    brickworkStripOn hLead (fun _ => .identity) = 1 := by
  rw [brickworkStripOn, orderedBrickworkStrip_identity, cvqcPrivate16_reindexStrip_one]

/-- The operator on the public alternating matchings. -/
noncomputable def BrickworkStripPair.operator {rows : ℕ} (hr : 2 ≤ rows)
    (s : BrickworkStripPair rows) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  brickworkStripOn (by omega : 1 ≤ rows) s.odd * brickworkStripOn (Nat.zero_le rows) s.even

/-- Locate a gate’s adjacent pair in its public parity matching. -/
def activePair {rows : ℕ} (g : BrickworkPairGate rows) (leading : ℕ)
    (hLeading : g.upper.val % 2 = leading) : Fin (brickworkPairs rows leading) :=
  ⟨(g.upper.val - leading) / 2, by
    have hU := g.upper.isLt
    have hl : leading ≤ 1 := by omega
    unfold brickworkPairs
    omega⟩

theorem activePair_upper {rows : ℕ} (g : BrickworkPairGate rows) (leading : ℕ)
    (hLeading : g.upper.val % 2 = leading) :
    g.upper.val = leading + 2 * (activePair g leading hLeading).val := by
  change g.upper.val = leading + 2 * ((g.upper.val - leading) / 2)
  omega

/-- Place an active tile in the corresponding public strip of a pair. -/
def emitBrickworkTile {rows : ℕ} (g : BrickworkPairGate rows)
    (t : BrickworkTileInstruction) : BrickworkStripPair rows :=
  if he : g.upper.val % 2 = 0 then
    ⟨brickworkPlacedInstruction (activePair g 0 he) t, fun _ => .identity⟩
  else
    ⟨fun _ => .identity, brickworkPlacedInstruction (activePair g 1 (by omega)) t⟩

private theorem cvqcPrivate16_emitBrickworkTile_even {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (t : BrickworkTileInstruction) (he : g.upper.val % 2 = 0) :
    (emitBrickworkTile g t).operator hr = brickworkStripOn (Nat.zero_le rows)
      (brickworkPlacedInstruction (activePair g 0 he) t) := by
  simp [emitBrickworkTile, he, BrickworkStripPair.operator, cvqcPrivate16_stripOn_idle]

private theorem cvqcPrivate16_emitBrickworkTile_odd {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (t : BrickworkTileInstruction) (ho : g.upper.val % 2 = 1) :
    (emitBrickworkTile g t).operator hr = brickworkStripOn (by omega : 1 ≤ rows)
      (brickworkPlacedInstruction (activePair g 1 ho) t) := by
  have he : g.upper.val % 2 ≠ 0 := by omega
  simp [emitBrickworkTile, he, BrickworkStripPair.operator, cvqcPrivate16_stripOn_idle]

noncomputable def brickworkStripPairProduct {rows : ℕ} (hr : 2 ≤ rows)
    (ss : List (BrickworkStripPair rows)) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  (ss.reverse.map (BrickworkStripPair.operator hr)).prod

private theorem cvqcPrivate16_stripPairProduct_append {rows : ℕ} (hr : 2 ≤ rows)
    (xs ys : List (BrickworkStripPair rows)) :
    brickworkStripPairProduct hr (xs ++ ys) =
      brickworkStripPairProduct hr ys * brickworkStripPairProduct hr xs := by
  simp [brickworkStripPairProduct, List.reverse_append, List.prod_append]

private theorem cvqcPrivate16_transferPlacedWord {leading pairs trailing rows : ℕ}
    (h : leading + (pairs * 2 + trailing) = rows) (j : Fin pairs) (g : Instr 2) (ψ : QState rows) :
    let a := ((brickworkNativeTileWord g).map BrickworkTileInstruction.phase).prod
    let e := (brickworkPairEmbedding leading pairs trailing j).trans (finCongr h).toEmbedding
    ‖a‖ = 1 ∧ (brickworkReindexStrip h (brickworkPlacedStripWord leading pairs trailing j
      (brickworkNativeTileWord g))).mulVec ψ = a • (Steane.embedInstr e g).apply ψ := by
  subst rows
  have hId (A : Matrix (Qubits (leading + (pairs * 2 + trailing))) _ ℂ) :
      brickworkReindexStrip rfl A = A := by
    ext x y
    rfl
  dsimp only
  rw [hId]
  simpa using brickworkPlacedStripWord_apply leading pairs trailing j g ψ

private theorem cvqcPrivate16_transferEmbedding {rows leading : ℕ} (hLead : leading ≤ rows)
    (g : BrickworkPairGate rows) (hParity : g.upper.val % 2 = leading) :
    (brickworkPairEmbedding leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
      (activePair g leading hParity)).trans
      (finCongr (brickworkRowLayout_width rows leading hLead)).toEmbedding =
      consecutiveBrickworkWires g.upper := by
  ext i
  change (brickworkPairEmbedding leading _ _ (activePair g leading hParity) i).val = g.upper.val + i.val
  rw [brickworkPairEmbedding_val, activePair_upper g leading hParity]

private theorem cvqcPrivate16_stripPairsOfGate_matrix {rows leading : ℕ} (hr : 2 ≤ rows) (hLead : leading ≤ rows)
    (g : BrickworkPairGate rows) (hParity : g.upper.val % 2 = leading)
    (he : ∀ t, (emitBrickworkTile g t).operator hr = brickworkStripOn hLead
      (brickworkPlacedInstruction (activePair g leading hParity) t))
    (ts : List BrickworkTileInstruction) :
    brickworkStripPairProduct hr (ts.map (emitBrickworkTile g)) =
      brickworkReindexStrip (brickworkRowLayout_width rows leading hLead)
        (brickworkPlacedStripWord leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
          (activePair g leading hParity) ts) := by
  induction ts with
  | nil => exact (cvqcPrivate16_reindexStrip_one _).symm
  | cons t ts ih =>
    rw [show t :: ts = [t] ++ ts from rfl, List.map_append, cvqcPrivate16_stripPairProduct_append, ih]
    have hWord : brickworkPlacedStripWord leading (brickworkPairs rows leading)
        (brickworkTrailing rows leading) (activePair g leading hParity) ([t] ++ ts) =
      brickworkPlacedStripWord leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
        (activePair g leading hParity) ts *
        orderedBrickworkStrip leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
          (brickworkPlacedInstruction (activePair g leading hParity) t) := by
      simp [brickworkPlacedStripWord, List.prod_append]
    rw [hWord, cvqcPrivate16_reindexStrip_mul]
    simp only [brickworkStripPairProduct, List.map_singleton, List.reverse_singleton, List.prod_singleton, he]
    rfl

/-- Each native gate has the same action as the alternating public strips
apart from a unit global phase. -/
theorem brickworkEmitGate_apply {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (ψ : QState rows) :
    let a := ((brickworkNativeTileWord g.instr).map BrickworkTileInstruction.phase).prod
    ‖a‖ = 1 ∧ (brickworkStripPairProduct hr ((brickworkNativeTileWord g.instr).map
      (emitBrickworkTile g))).mulVec ψ = a • g.native.apply ψ := by
  have bridge (leading : ℕ) (hLead : leading ≤ rows) (hParity : g.upper.val % 2 = leading)
      (he : ∀ t, (emitBrickworkTile g t).operator hr = brickworkStripOn hLead
        (brickworkPlacedInstruction (activePair g leading hParity) t)) :
      let a := ((brickworkNativeTileWord g.instr).map BrickworkTileInstruction.phase).prod
      ‖a‖ = 1 ∧ (brickworkStripPairProduct hr ((brickworkNativeTileWord g.instr).map
        (emitBrickworkTile g))).mulVec ψ = a • g.native.apply ψ := by
    rw [cvqcPrivate16_stripPairsOfGate_matrix hr hLead g hParity he]
    have h := cvqcPrivate16_transferPlacedWord (brickworkRowLayout_width rows leading hLead)
      (activePair g leading hParity) g.instr ψ
    rw [cvqcPrivate16_transferEmbedding hLead g hParity] at h
    exact h
  by_cases h : g.upper.val % 2 = 0
  · exact bridge 0 (Nat.zero_le rows) h fun t => cvqcPrivate16_emitBrickworkTile_even hr g t h
  · have h' : g.upper.val % 2 = 1 := by omega
    exact bridge 1 (by omega) h' fun t => cvqcPrivate16_emitBrickworkTile_odd hr g t h'

/-- Emit the public brickwork schedule for a native circuit, in pairs of strips.
Each native gate changes only the angles at one adjacent pair per strip. -/
def brickworkCompiledStrips {n : ℕ} (c : Layered n) : List (BrickworkStripPair (n + 2)) :=
  (brickworkRoutedProgram c).flatMap fun g => (brickworkNativeTileWord g.instr).map (emitBrickworkTile g)

theorem brickworkCompiledStrips_length {n : ℕ} (c : Layered n) :
    (brickworkCompiledStrips c).length ≤ 6 * ((12 * (n + 2) + 1) * numInstr c) := by
  have h (gs : List (BrickworkPairGate (n + 2))) :
      (gs.flatMap fun g => (brickworkNativeTileWord g.instr).map (emitBrickworkTile g)).length ≤
        6 * gs.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.mul_succ]
      have ht := brickworkNativeTileWord_length_le g.instr
      omega
  exact (h _).trans (Nat.mul_le_mul_left 6 (brickworkRoutedProgram_length c))

private theorem cvqcPrivate16_brickworkCompileGates_apply {rows : ℕ} (hr : 2 ≤ rows) (gs : List (BrickworkPairGate rows))
    (ψ : QState rows) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      (brickworkStripPairProduct hr (gs.flatMap fun g =>
        (brickworkNativeTileWord g.instr).map (emitBrickworkTile g))).mulVec ψ =
          a • runLayer (gs.map BrickworkPairGate.native) ψ := by
  induction gs generalizing ψ with
  | nil => exact ⟨1, norm_one, by simp [brickworkStripPairProduct, runLayer]⟩
  | cons g gs ih =>
    obtain ⟨b, hb, hEq⟩ := ih (g.native.apply ψ)
    let a := ((brickworkNativeTileWord g.instr).map BrickworkTileInstruction.phase).prod
    have h := brickworkEmitGate_apply hr g ψ
    refine ⟨a * b, by rw [norm_mul, h.1, hb, one_mul], ?_⟩
    simp only [List.flatMap_cons, cvqcPrivate16_stripPairProduct_append, ← Matrix.mulVec_mulVec, h.2,
      Matrix.mulVec_smul, hEq, smul_smul, List.map_cons]
    rfl

/-- The entire alternating brickwork program implements the original circuit
on its initial rows. The two spare rows are spectators of the resulting map. -/
theorem brickworkCompiledStrips_apply {n : ℕ} (c : Layered n) (ψ : QState (n + 2)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (brickworkStripPairProduct (by omega : 2 ≤ n + 2)
      (brickworkCompiledStrips c)).mulVec ψ = a • runLayered (brickworkPaddedCircuit c) ψ := by
  obtain ⟨a, ha, hEq⟩ := cvqcPrivate16_brickworkCompileGates_apply (by omega : 2 ≤ n + 2) (brickworkRoutedProgram c) ψ
  refine ⟨a, ha, ?_⟩
  rw [brickworkRoutedProgram_native, ← runLayered_eq_runLayer_flatten,
    brickworkNearestCircuit_run] at hEq
  exact hEq

def BrickworkStripPair.idle (rows : ℕ) : BrickworkStripPair rows :=
  ⟨fun _ => .identity, fun _ => .identity⟩

theorem BrickworkStripPair.idle_operator {rows : ℕ} (hr : 2 ≤ rows) :
    (BrickworkStripPair.idle rows).operator hr = 1 := by
  simp [BrickworkStripPair.idle, BrickworkStripPair.operator, cvqcPrivate16_stripOn_idle]

/-- Pad the public geometry to the desired number of pairs of strips, once the
size bound guarantees space for the program. -/
def brickworkFixedStrips {n : ℕ} (c : Layered n) (slots : ℕ) : List (BrickworkStripPair (n + 2)) :=
  let ss := brickworkCompiledStrips c
  ss ++ List.replicate (slots - ss.length) (BrickworkStripPair.idle (n + 2))

theorem brickworkFixedStrips_length {n : ℕ} (c : Layered n) (slots : ℕ)
    (h : (brickworkCompiledStrips c).length ≤ slots) :
    (brickworkFixedStrips c slots).length = slots := by
  simp only [brickworkFixedStrips, List.length_append, List.length_replicate]
  omega

theorem brickworkFixedStrips_apply {n : ℕ} (c : Layered n) (slots : ℕ) (ψ : QState (n + 2)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (brickworkStripPairProduct (by omega : 2 ≤ n + 2)
      (brickworkFixedStrips c slots)).mulVec ψ = a • runLayered (brickworkPaddedCircuit c) ψ := by
  have hi (m : ℕ) : brickworkStripPairProduct (by omega : 2 ≤ n + 2)
      (List.replicate m (BrickworkStripPair.idle (n + 2))) = 1 := by
    simp [brickworkStripPairProduct, BrickworkStripPair.idle_operator]
  rw [brickworkFixedStrips, cvqcPrivate16_stripPairProduct_append, hi, Matrix.one_mul]
  exact brickworkCompiledStrips_apply c ψ

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCopyBrickworkRun


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- The two kinds of public action that take place during a brickwork sweep. -/
inductive RealCopyBrickworkAction (rows : ℕ) where
  | horizontal (angle : Fin rows → ZMod 8)
  | vertical (shifted : Bool)

/-- A physical horizontal step includes the raw encrypted report. A vertical
step applies the public matching and has no report. -/
inductive RealCopyBrickworkStep (rows : ℕ) where
  | horizontal (angle : Fin rows → ZMod 8) (record : RealCopyColumnRecord rows)
  | vertical (shifted : Bool)

namespace RealCopyBrickworkStep

def action {rows : ℕ} : RealCopyBrickworkStep rows → RealCopyBrickworkAction rows
  | .horizontal angle _ => .horizontal angle
  | .vertical shifted => .vertical shifted

def numMeasuredColumns {rows : ℕ} : RealCopyBrickworkStep rows → ℕ
  | .horizontal .. => 1
  | .vertical _ => 0

end RealCopyBrickworkStep

private def cvqcPrivate17_onRows {w rows : ℕ} (h : w = rows) : Qubits rows ≃ Qubits w :=
  Equiv.arrowCongr (finCongr h.symm) (Equiv.refl Bool)

noncomputable def realCopyVerticalOn {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) :
    Matrix (Qubits rows) (Qubits rows) ℂ :=
  let leading := shifted.toNat
  let width := brickworkRowLayout_width rows leading (by cases shifted <;> simp [leading] <;> omega)
  let e := cvqcPrivate17_onRows width
  (realCopyVerticalMatching leading (brickworkPairs rows leading) (brickworkTrailing rows leading)).submatrix e e

private def cvqcPrivate17_transferVerticalKey {leading pairs trailing rows : ℕ}
    (h : leading + (pairs * 2 + trailing) = rows) (key : Fin rows → RealCopyWireKey) :
    Fin rows → RealCopyWireKey := fun i =>
  realCopyVerticalMatchingKey leading pairs trailing (key ∘ Fin.cast h) (Fin.cast h.symm i)

def realCopyVerticalOnKey {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (key : Fin rows → RealCopyWireKey) :
    Fin rows → RealCopyWireKey :=
  let leading := shifted.toNat
  let width := brickworkRowLayout_width rows leading (by cases shifted <;> simp [leading] <;> omega)
  cvqcPrivate17_transferVerticalKey width key

/-- The shifted matching changes only paired keys, using their original
ordered row addresses before the arithmetic width is transported. -/
theorem realCopyVerticalOnKey_apply {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (key : Fin rows → RealCopyWireKey) (r : Fin rows) :
    let leading := shifted.toNat
    let width := brickworkRowLayout_width rows leading (by cases shifted <;> simp [leading] <;> omega)
    let a := brickworkRowAddresses leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
    realCopyVerticalOnKey hr shifted key r =
      match a.symm (Fin.cast width.symm r) with
      | .inl (i,b) =>
        let left := key (Fin.cast width (a (.inl (i,false))))
        let right := key (Fin.cast width (a (.inl (i,true))))
        let k := updateCZ left.1 left.2 right.1 right.2
        if b then (k.2.2.1,k.2.2.2) else (k.1,k.2.1)
      | .inr _ => key r := by
  simp only [realCopyVerticalOnKey, cvqcPrivate17_transferVerticalKey, realCopyVerticalMatchingKey, Function.comp_apply]
  split
  · rename_i j side he
    rw [he]
    rfl
  · rename_i p he
    rw [he]
    simp

private theorem cvqcPrivate17_transferVertical_transport {leading pairs trailing rows : ℕ}
    (h : leading + (pairs * 2 + trailing) = rows) (key : Fin rows → RealCopyWireKey) :
    let e := cvqcPrivate17_onRows h
    let V := (realCopyVerticalMatching leading pairs trailing).submatrix e e
    ∃ c : ℂ, ‖c‖ = 1 ∧ V * realCopyRowPad key =
      c • (realCopyRowPad (cvqcPrivate17_transferVerticalKey h key) * V) := by
  subst rows
  let w := leading + (pairs * 2 + trailing)
  have hId (A : Matrix (Qubits w) (Qubits w) ℂ) :
      A.submatrix (cvqcPrivate17_onRows (rfl : w = w)) (cvqcPrivate17_onRows (rfl : w = w)) = A := by
    ext x y
    rfl
  have hKey : cvqcPrivate17_transferVerticalKey rfl key = realCopyVerticalMatchingKey leading pairs trailing key := by
    funext i
    rfl
  dsimp only
  rw [hId, hKey]
  exact realCopyVerticalMatching_transport leading pairs trailing key

/-- Every literal step uses its incoming physical pad and produces the stated
outgoing pad. The only reduction in squared norm is for a specified raw report. -/
def RealCopyBrickworkStep.stepKey {rows : ℕ} (hr : 2 ≤ rows) (s : RealCopyBrickworkStep rows)
    (key : Fin rows → RealCopyWireKey) : Fin rows → RealCopyWireKey :=
  match s with
  | .horizontal _ record => record.outgoingKey key
  | .vertical shifted => realCopyVerticalOnKey hr shifted key

noncomputable def RealCopyBrickworkStep.physical {rows : ℕ} (hr : 2 ≤ rows) (s : RealCopyBrickworkStep rows)
    (key : Fin rows → RealCopyWireKey) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  match s with
  | .horizontal angle record => realCopyColumnCiphertext (record.site angle key)
  | .vertical shifted => realCopyVerticalOn hr shifted

noncomputable def RealCopyBrickworkAction.logical {rows : ℕ} (hr : 2 ≤ rows) :
    RealCopyBrickworkAction rows → Matrix (Qubits rows) (Qubits rows) ℂ
  | .horizontal angle => realCopyLogicalHorizontal angle
  | .vertical shifted => realCopyVerticalOn hr shifted

theorem RealCopyBrickworkStep.transport {rows : ℕ} (hr : 2 ≤ rows) (s : RealCopyBrickworkStep rows)
    (key : Fin rows → RealCopyWireKey) :
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ s.numMeasuredColumns ∧
      s.physical hr key * realCopyRowPad key =
        c • (realCopyRowPad (s.stepKey hr key) * s.action.logical hr) := by
  cases s with
  | horizontal angle record =>
    simpa only [physical, stepKey, action, RealCopyBrickworkAction.logical, numMeasuredColumns, pow_one] using
      realCopyBrickworkHorizontal_transport record angle key
  | vertical shifted =>
    obtain ⟨c, hc, he⟩ := cvqcPrivate17_transferVertical_transport
      (brickworkRowLayout_width rows shifted.toNat (by cases shifted <;> simp <;> omega)) key
    exact ⟨c, by simp [hc, numMeasuredColumns], he⟩

/-- A fixed raw branch. Future physical instructions use the retained key
computed from the complete prefix of reports. -/
noncomputable def runRealCopyBrickwork {rows : ℕ} (hr : 2 ≤ rows)
    (key : Fin rows → RealCopyWireKey) :
    List (RealCopyBrickworkStep rows) → (Fin rows → RealCopyWireKey) × Matrix (Qubits rows) (Qubits rows) ℂ
  | [] => (key, 1)
  | s :: ss =>
    let tail := runRealCopyBrickwork hr (s.stepKey hr key) ss
    (tail.1, tail.2 * s.physical hr key)

noncomputable def realCopyBrickworkLogicalProduct {rows : ℕ} (hr : 2 ≤ rows)
    (ss : List (RealCopyBrickworkAction rows)) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  (ss.reverse.map (RealCopyBrickworkAction.logical hr)).prod

/-- The raw branch transport for an entire scheduled brickwork program. This
includes the factor for every raw measurement and the exact final retained key. -/
theorem runRealCopyBrickwork_transport {rows : ℕ} (hr : 2 ≤ rows)
    (key : Fin rows → RealCopyWireKey) (ss : List (RealCopyBrickworkStep rows)) :
    let result := runRealCopyBrickwork hr key ss
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ (ss.map RealCopyBrickworkStep.numMeasuredColumns).sum ∧
      result.2 * realCopyRowPad key =
        c • (realCopyRowPad result.1 *
          realCopyBrickworkLogicalProduct hr (ss.map RealCopyBrickworkStep.action)) := by
  induction ss generalizing key with
  | nil => exact ⟨1, by simp, by simp [runRealCopyBrickwork, realCopyBrickworkLogicalProduct]⟩
  | cons s ss ih =>
    obtain ⟨b, hb, hB⟩ := ih (s.stepKey hr key)
    obtain ⟨a, ha, hA⟩ := s.transport hr key
    refine ⟨a * b, ?_, ?_⟩
    · rw [norm_mul, mul_pow, ha, hb, ← pow_add]
      rfl
    · simp only [runRealCopyBrickwork, realCopyBrickworkLogicalProduct, List.map_cons, List.reverse_cons,
        List.map_append, List.map_nil, List.prod_append, List.prod_singleton]
      rw [Matrix.mul_assoc, hA, Matrix.mul_smul, ← Matrix.mul_assoc, hB, Matrix.smul_mul,
        smul_smul, Matrix.mul_assoc]
      rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCopyBrickworkSchedule


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Public row addresses select the two angles of each programmed tile.
Unpaired endpoints always propagate with zero measurement angles. -/
def orderedBrickworkAngles (leading pairs trailing : ℕ) (g : Fin pairs → BrickworkTileInstruction)
    (column : Fin 4) (row : Fin (leading + (pairs * 2 + trailing))) : ZMod 8 :=
  match (brickworkRowAddresses leading pairs trailing).symm row with
  | .inl (j, side) => if side then (g j).angles.2 column else (g j).angles.1 column
  | .inr _ => 0

private theorem cvqcPrivate18_orderedBrickworkHorizontal_eq (leading pairs trailing : ℕ)
    (g : Fin pairs → BrickworkTileInstruction) (column : Fin 4) :
    let e := brickworkRowGrouping leading pairs trailing
    realCopyLogicalHorizontal (orderedBrickworkAngles leading pairs trailing g column) =
      (brickworkStripHorizontal (Unpaired := Fin leading ⊕ Fin trailing) g column).submatrix e e := by
  rw [realCopyLogicalHorizontal, brickworkRowGrouping_rowTensor]
  simp [orderedBrickworkAngles, brickworkStripHorizontal, brickworkStep]

private theorem cvqcPrivate18_orderedBrickworkStrip_sweep (leading pairs trailing : ℕ)
    (g : Fin pairs → BrickworkTileInstruction) :
    let J j := realCopyLogicalHorizontal (orderedBrickworkAngles leading pairs trailing g j)
    let V := realCopyVerticalMatching leading pairs trailing
    orderedBrickworkStrip leading pairs trailing g = V * (J 3 * J 2) * V * (J 1 * J 0) := by
  simp only [orderedBrickworkStrip, cvqcPrivate18_orderedBrickworkHorizontal_eq, realCopyVerticalMatching,
    Matrix.submatrix_mul_equiv, brickworkStrip]
  rfl

private theorem cvqcPrivate18_reindexHorizontal {w rows : ℕ} (h : w = rows) (a : Fin w → ZMod 8) :
    realCopyLogicalHorizontal (a ∘ Fin.cast h.symm) =
      brickworkReindexStrip h (realCopyLogicalHorizontal a) := by
  subst rows
  ext x y
  rfl

private theorem cvqcPrivate18_leading_le_rows {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) : shifted.toNat ≤ rows := by
  cases shifted <;> simp <;> omega

/-- The public strip executes four horizontal teleportation columns. Its
vertical CZ matching is used after the second and fourth columns. -/
def realCopyStripActions {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (g : Fin (brickworkPairs rows shifted.toNat) → BrickworkTileInstruction) :
    List (RealCopyBrickworkAction rows) :=
  let leading := shifted.toNat
  let width := brickworkRowLayout_width rows leading (cvqcPrivate18_leading_le_rows hr shifted)
  let H j := RealCopyBrickworkAction.horizontal fun row =>
    orderedBrickworkAngles leading (brickworkPairs rows leading) (brickworkTrailing rows leading) g j
      (Fin.cast width.symm row)
  let V := RealCopyBrickworkAction.vertical shifted
  [H 0, H 1, V, H 2, H 3, V]

set_option maxHeartbeats 1000000 in
theorem realCopyStripActions_logical {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (g : Fin (brickworkPairs rows shifted.toNat) → BrickworkTileInstruction) :
    realCopyBrickworkLogicalProduct hr (realCopyStripActions hr shifted g) =
      brickworkStripOn (cvqcPrivate18_leading_le_rows hr shifted) g := by
  let leading := shifted.toNat
  let width := brickworkRowLayout_width rows leading (cvqcPrivate18_leading_le_rows hr shifted)
  have hV : realCopyVerticalOn hr shifted = brickworkReindexStrip width
      (realCopyVerticalMatching leading (brickworkPairs rows leading) (brickworkTrailing rows leading)) := rfl
  have hH (k : Fin 4) :
      realCopyLogicalHorizontal (fun row => orderedBrickworkAngles leading (brickworkPairs rows leading)
        (brickworkTrailing rows leading) g k (Fin.cast width.symm row)) =
        brickworkReindexStrip width
          (realCopyLogicalHorizontal (orderedBrickworkAngles leading (brickworkPairs rows leading)
            (brickworkTrailing rows leading) g k)) :=
    cvqcPrivate18_reindexHorizontal (rows := rows) width
      (orderedBrickworkAngles leading (brickworkPairs rows leading) (brickworkTrailing rows leading) g k)
  simp only [realCopyBrickworkLogicalProduct, realCopyStripActions, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Matrix.mul_one, RealCopyBrickworkAction.logical]
  rw [hV, hH, hH, hH, hH]
  simp only [brickworkStripOn, cvqcPrivate18_orderedBrickworkStrip_sweep, brickworkReindexStrip,
    Matrix.submatrix_mul_equiv, Matrix.mul_assoc]
  rfl

private theorem cvqcPrivate18_realCopyLogicalProduct_append {rows : ℕ} (hr : 2 ≤ rows)
    (xs ys : List (RealCopyBrickworkAction rows)) :
    realCopyBrickworkLogicalProduct hr (xs ++ ys) =
      realCopyBrickworkLogicalProduct hr ys * realCopyBrickworkLogicalProduct hr xs := by
  simp [realCopyBrickworkLogicalProduct, List.reverse_append, List.prod_append]

/-- Decode each pair of compiled strips into the actual horizontal and vertical
actions on their public columns. The even strip always precedes the odd one. -/
def realCopyBrickworkActions {rows : ℕ} (hr : 2 ≤ rows) (ss : List (BrickworkStripPair rows)) :
    List (RealCopyBrickworkAction rows) :=
  ss.flatMap fun s => realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd

theorem realCopyBrickworkActions_logical {rows : ℕ} (hr : 2 ≤ rows) (ss : List (BrickworkStripPair rows)) :
    realCopyBrickworkLogicalProduct hr (realCopyBrickworkActions hr ss) =
      brickworkStripPairProduct hr ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change realCopyBrickworkLogicalProduct hr ((realCopyStripActions hr false s.even ++
      realCopyStripActions hr true s.odd) ++ realCopyBrickworkActions hr ss) = _
    rw [cvqcPrivate18_realCopyLogicalProduct_append, cvqcPrivate18_realCopyLogicalProduct_append, ih,
      realCopyStripActions_logical, realCopyStripActions_logical]
    simp [brickworkStripPairProduct, BrickworkStripPair.operator]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCopyCompiledRun


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def RealCopyBrickworkAction.numMeasuredColumns {rows : ℕ} : RealCopyBrickworkAction rows → ℕ
  | .horizontal _ => 1
  | .vertical _ => 0

/-- Give each horizontal column the next actual raw record from the interaction.
Vertical steps consume no records and keep the same public chronology. -/
def realCopyAttachRecords {rows : ℕ} (record : ℕ → RealCopyColumnRecord rows) :
    ℕ → List (RealCopyBrickworkAction rows) → List (RealCopyBrickworkStep rows)
  | _, [] => []
  | j, .horizontal angle :: ss => .horizontal angle (record j) :: realCopyAttachRecords record (j + 1) ss
  | j, .vertical shifted :: ss => .vertical shifted :: realCopyAttachRecords record j ss

theorem realCopyAttachRecords_action {rows : ℕ} (record : ℕ → RealCopyColumnRecord rows)
    (j : ℕ) (ss : List (RealCopyBrickworkAction rows)) :
    (realCopyAttachRecords record j ss).map RealCopyBrickworkStep.action = ss := by
  induction ss generalizing j with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [realCopyAttachRecords, RealCopyBrickworkStep.action, ih]

theorem realCopyAttachRecords_columns {rows : ℕ} (record : ℕ → RealCopyColumnRecord rows)
    (j : ℕ) (ss : List (RealCopyBrickworkAction rows)) :
    (realCopyAttachRecords record j ss).map RealCopyBrickworkStep.numMeasuredColumns =
      ss.map RealCopyBrickworkAction.numMeasuredColumns := by
  induction ss generalizing j with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp [realCopyAttachRecords, RealCopyBrickworkStep.numMeasuredColumns,
      RealCopyBrickworkAction.numMeasuredColumns, ih]

theorem realCopyBrickworkActions_columns {rows : ℕ} (hr : 2 ≤ rows) (ss : List (BrickworkStripPair rows)) :
    ((realCopyBrickworkActions hr ss).map RealCopyBrickworkAction.numMeasuredColumns).sum = 8 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change (((realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd) ++
      realCopyBrickworkActions hr ss).map RealCopyBrickworkAction.numMeasuredColumns).sum = _
    rw [List.map_append, List.sum_append, ih]
    change 8 + 8 * ss.length = 8 * (ss.length + 1)
    omega

/-- Run the fixed public brickwork program for a native circuit, with all
arbitrary raw records and the exact incoming and outgoing row pads. -/
noncomputable def runRealCopyCompiled {n : ℕ} (c : Layered n) (slots : ℕ)
    (key : Fin (n + 2) → RealCopyWireKey) (record : ℕ → RealCopyColumnRecord (n + 2)) :
    (Fin (n + 2) → RealCopyWireKey) × Matrix (Qubits (n + 2)) (Qubits (n + 2)) ℂ :=
  runRealCopyBrickwork (by omega) key
    (realCopyAttachRecords record 0 (realCopyBrickworkActions (by omega) (brickworkFixedStrips c slots)))

/-- Each complete raw transcript of the physical real copy performs the original
native circuit on the input, including arbitrary spectator entanglement.
The retained row pad is explicit and the squared branch coefficient is fixed
by the public dimensions. -/
theorem runRealCopyCompiled_apply {n : ℕ} (c : Layered n) (slots : ℕ)
    (hSlots : (brickworkCompiledStrips c).length ≤ slots)
    (key : Fin (n + 2) → RealCopyWireKey) (record : ℕ → RealCopyColumnRecord (n + 2))
    (ψ : QState (n + 2)) :
    let result := runRealCopyCompiled c slots key record
    ∃ a : ℂ, ‖a‖ ^ 2 = ((2 : ℝ) ^ (n + 2))⁻¹ ^ (8 * slots) ∧
      result.2.mulVec ((realCopyRowPad key).mulVec ψ) =
        a • (realCopyRowPad result.1).mulVec (runLayered (brickworkPaddedCircuit c) ψ) := by
  let ss := brickworkFixedStrips c slots
  let hr : 2 ≤ n + 2 := by omega
  obtain ⟨a, ha, hA⟩ := runRealCopyBrickwork_transport hr key
    (realCopyAttachRecords record 0 (realCopyBrickworkActions hr ss))
  obtain ⟨b, hb, hB⟩ := brickworkFixedStrips_apply c slots ψ
  rw [realCopyAttachRecords_columns, realCopyBrickworkActions_columns,
    brickworkFixedStrips_length c slots hSlots] at ha
  rw [realCopyAttachRecords_action, realCopyBrickworkActions_logical] at hA
  refine ⟨a * b, by simp [norm_mul, hb, ha], ?_⟩
  rw [Matrix.mulVec_mulVec, runRealCopyCompiled, hA, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_smul, smul_smul]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationAdaptiveTwirl


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev cvqcPrivate20_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate20_Masks (m : ℕ) := cvqcPrivate20_Word m × cvqcPrivate20_Word m
private abbrev cvqcPrivate20_Density (A : Type*) := Matrix A A ℂ

private noncomputable def cvqcPrivate20_conjugateMap {A B : Type*} [Fintype A] (M : Matrix B A ℂ) :
    cvqcPrivate20_Density A →ₗ[ℂ] cvqcPrivate20_Density B where
  toFun τ := M * τ * Mᴴ
  map_add' τ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c τ := by simp [Matrix.mul_smul, Matrix.smul_mul]

private def cvqcPrivate20_selectReport {R A : Type*} (r : R) : cvqcPrivate20_Density (R × A) →ₗ[ℂ] cvqcPrivate20_Density A where
  toFun τ := τ.submatrix (fun a => (r, a)) (fun a => (r, a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- One fresh-pad round, with the prover's original output report selected only after
the complete round map acts. The accepted decoded outcomes can depend on that report. -/
noncomputable def acceptingPhysicalRound {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (cvqcPrivate20_Word m × A) C ℂ)
    (M : Matrix (cvqcPrivate20_Word m × (R × B)) (cvqcPrivate20_Word m × A) ℂ)
    (accepted : R → Finset (cvqcPrivate20_Word m)) (r : R) : cvqcPrivate20_Density C →ₗ[ℂ] cvqcPrivate20_Density B :=
  (cvqcPrivate20_selectReport r).comp ((Fintype.card (cvqcPrivate20_Masks m) : ℂ)⁻¹ •
    ∑ p : cvqcPrivate20_Masks m, ∑ y ∈ accepted r, cvqcPrivate20_conjugateMap (retainedPaddedBranch M y p * pre))

/-- The actual accepted round with its original fixed pad. -/
noncomputable def acceptingPhysicalRoundAt {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (cvqcPrivate20_Word m × A) C ℂ)
    (M : Matrix (cvqcPrivate20_Word m × (R × B)) (cvqcPrivate20_Word m × A) ℂ)
    (accepted : R → Finset (cvqcPrivate20_Word m)) (r : R) (p : cvqcPrivate20_Masks m) : cvqcPrivate20_Density C →ₗ[ℂ] cvqcPrivate20_Density B :=
  (cvqcPrivate20_selectReport r).comp (∑ y ∈ accepted r, cvqcPrivate20_conjugateMap (retainedPaddedBranch M y p * pre))

theorem acceptingPhysicalRound_average {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (cvqcPrivate20_Word m × A) C ℂ)
    (M : Matrix (cvqcPrivate20_Word m × (R × B)) (cvqcPrivate20_Word m × A) ℂ)
    (accepted : R → Finset (cvqcPrivate20_Word m)) (r : R) :
    acceptingPhysicalRound pre M accepted r =
      (Fintype.card (cvqcPrivate20_Masks m) : ℂ)⁻¹ • ∑ p, acceptingPhysicalRoundAt pre M accepted r p := by
  apply LinearMap.ext
  intro τ
  simp only [acceptingPhysicalRound, acceptingPhysicalRoundAt, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]

/-- The same accepted round, expanded in its fixed measured-copy Pauli labels. -/
noncomputable def acceptingTwirlRound {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (cvqcPrivate20_Word m × A) C ℂ)
    (M : Matrix (cvqcPrivate20_Word m × (R × B)) (cvqcPrivate20_Word m × A) ℂ)
    (accepted : R → Finset (cvqcPrivate20_Word m)) (r : R) : cvqcPrivate20_Density C →ₗ[ℂ] cvqcPrivate20_Density B :=
  (cvqcPrivate20_selectReport r).comp
    (∑ q : cvqcPrivate20_Masks m, ∑ y ∈ accepted r,
      cvqcPrivate20_conjugateMap (retainedDecodedPauliBranch (measuredPauliCoeff M) y q * pre))

/-- The single-round partial twirl commutes with selecting the actual retained report.
This is a matrix equality on arbitrary incoming states, including spectators. -/
theorem acceptingPhysicalRound_eq_twirl {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (cvqcPrivate20_Word m × A) C ℂ)
    (M : Matrix (cvqcPrivate20_Word m × (R × B)) (cvqcPrivate20_Word m × A) ℂ)
    (accepted : R → Finset (cvqcPrivate20_Word m)) (r : R) :
    acceptingPhysicalRound pre M accepted r = acceptingTwirlRound pre M accepted r := by
  apply LinearMap.ext
  intro τ
  simp only [acceptingPhysicalRound, acceptingTwirlRound, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, cvqcPrivate20_conjugateMap, LinearMap.coe_mk, AddHom.coe_mk]
  apply congrArg (cvqcPrivate20_selectReport r)
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using retainedReport_postselected_twirl M (pre * τ * preᴴ) (accepted r)

/-- A finite protocol with a fresh consumed-pad register at every round. Later
operations may depend arbitrarily on the retained classical reports. The terminal
matrix can retain the complete report history in the output space. -/
inductive AdaptiveTwirlPlan (m : ℕ) (A R B : Type*) : ℕ → Type _
  | done (output : Matrix B A ℂ) : AdaptiveTwirlPlan m A R B 0
  | round {h : ℕ}
      (pre : Matrix (cvqcPrivate20_Word m × A) A ℂ)
      (attack : Matrix (cvqcPrivate20_Word m × (R × A)) (cvqcPrivate20_Word m × A) ℂ)
      (accepts : R → Finset (cvqcPrivate20_Word m))
      (next : R → AdaptiveTwirlPlan m A R B h) : AdaptiveTwirlPlan m A R B (h + 1)

/-- Run the actual adaptive protocol with its fresh physical pad averaged in each round. -/
noncomputable def AdaptiveTwirlPlan.physical {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] :
    {h : ℕ} → AdaptiveTwirlPlan m A R B h → cvqcPrivate20_Density A →ₗ[ℂ] cvqcPrivate20_Density B
  | _, .done out => cvqcPrivate20_conjugateMap out
  | _, .round pre attack accepts next =>
    ∑ r, (next r).physical.comp (acceptingPhysicalRound pre attack accepts r)

/-- Expand the adaptive protocol into fixed measured-Pauli histories. All continuations
still act on the original retained reports and never receive the Pauli labels. -/
noncomputable def AdaptiveTwirlPlan.twirled {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] :
    {h : ℕ} → AdaptiveTwirlPlan m A R B h → cvqcPrivate20_Density A →ₗ[ℂ] cvqcPrivate20_Density B
  | _, .done out => cvqcPrivate20_conjugateMap out
  | _, .round pre attack accepts next =>
    ∑ r, (next r).twirled.comp (acceptingTwirlRound pre attack accepts r)

/-- The adaptive, report-retaining channel equals its expansion into the twirled
Pauli histories, with no product assumption on the prover's operation or memory. -/
theorem AdaptiveTwirlPlan.physical_eq_twirled {A R B : Type*} [Fintype A] [Fintype R] {h m : ℕ}
    (P : AdaptiveTwirlPlan m A R B h) : P.physical = P.twirled := by
  induction P with
  | done _ => rfl
  | round pre attack accepts next ih =>
    simp only [AdaptiveTwirlPlan.physical, AdaptiveTwirlPlan.twirled, ih, acceptingPhysicalRound_eq_twirl]

/-- One step of the expanded history sum, including every retained report and its
decoded and Pauli refinements. -/
theorem AdaptiveTwirlPlan.twirled_round_apply {A R B : Type*} [Fintype A] [Fintype R] {h m : ℕ}
    (pre : Matrix (cvqcPrivate20_Word m × A) A ℂ)
    (attack : Matrix (cvqcPrivate20_Word m × (R × A)) (cvqcPrivate20_Word m × A) ℂ)
    (accepts : R → Finset (cvqcPrivate20_Word m)) (next : R → AdaptiveTwirlPlan m A R B h) (τ : cvqcPrivate20_Density A) :
    (AdaptiveTwirlPlan.round pre attack accepts next).twirled τ =
      ∑ r, ∑ q : cvqcPrivate20_Masks m, ∑ y ∈ accepts r,
        (next r).twirled (cvqcPrivate20_selectReport r
          (let K := retainedDecodedPauliBranch (measuredPauliCoeff attack) y q * pre
           K * τ * Kᴴ)) := by
  simp only [AdaptiveTwirlPlan.twirled, LinearMap.sum_apply, LinearMap.comp_apply,
    acceptingTwirlRound, cvqcPrivate20_conjugateMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]

/-- The unaveraged adaptive run with the original consumed pad assigned at each
public round. The assignment is reused across all retained-report continuations. -/
noncomputable def AdaptiveTwirlPlan.physicalAt {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] :
    {h : ℕ} → AdaptiveTwirlPlan m A R B h → (Fin h → cvqcPrivate20_Masks m) → cvqcPrivate20_Density A →ₗ[ℂ] cvqcPrivate20_Density B
  | _, .done out, _ => cvqcPrivate20_conjugateMap out
  | _, .round pre attack accepts next, keys => ∑ r,
    ((next r).physicalAt (Fin.tail keys)).comp (acceptingPhysicalRoundAt pre attack accepts r (keys 0))

private def cvqcPrivate20_splitPadSequence (m h : ℕ) : (Fin (h + 1) → cvqcPrivate20_Masks m) ≃ cvqcPrivate20_Masks m × (Fin h → cvqcPrivate20_Masks m) where
  toFun p := (p 0, Fin.tail p)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext j
      rfl

private theorem cvqcPrivate20_map_average_comp {P Q A B : Type*} [Fintype P] [Fintype Q]
    (δ ε : ℂ) (L : Q → cvqcPrivate20_Density A →ₗ[ℂ] cvqcPrivate20_Density B) (C : P → cvqcPrivate20_Density A →ₗ[ℂ] cvqcPrivate20_Density A) :
    (ε * δ) • (∑ p, ∑ q, (L q).comp (C p)) =
      (ε • ∑ q, L q).comp (δ • ∑ p, C p) := by
  apply LinearMap.ext
  intro τ
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, map_smul,
    ← Finset.smul_sum, smul_smul]
  rw [show (∑ p : P, ∑ q : Q, L q (C p τ)) = ∑ q : Q, ∑ p : P, L q (C p τ) from Finset.sum_comm]
  rw [mul_comm ε δ]

/-- A single average over the original prescribed consumed-pad sequence gives
exactly the staged adaptive channel. This holds with the report memory intact. -/
theorem AdaptiveTwirlPlan.physicalAt_average {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] {h : ℕ}
    (P : AdaptiveTwirlPlan m A R B h) :
    ((Fintype.card (cvqcPrivate20_Masks m) : ℂ) ^ h)⁻¹ • (∑ keys : Fin h → cvqcPrivate20_Masks m, P.physicalAt keys) = P.physical := by
  induction P with
  | done out =>
    simp [AdaptiveTwirlPlan.physicalAt, AdaptiveTwirlPlan.physical]
  | @round h pre attack accepts next ih =>
    let d : ℂ := Fintype.card (cvqcPrivate20_Masks m)
    let L (r : R) := fun p => (next r).physicalAt p
    let C (r : R) := fun p => acceptingPhysicalRoundAt pre attack accepts r p
    change (d ^ (h + 1))⁻¹ • (∑ keys : Fin (h + 1) → cvqcPrivate20_Masks m,
      ∑ r, (L r (Fin.tail keys)).comp (C r (keys 0))) =
      ∑ r, (next r).physical.comp (acceptingPhysicalRound pre attack accepts r)
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    let e := cvqcPrivate20_splitPadSequence m h
    change (d ^ (h + 1))⁻¹ • (∑ keys : Fin (h + 1) → cvqcPrivate20_Masks m,
      (L r (e keys).2).comp (C r (e keys).1)) = _
    rw [Equiv.sum_comp e (fun p => (L r p.2).comp (C r p.1)), Fintype.sum_prod_type]
    rw [pow_succ', mul_inv_rev, cvqcPrivate20_map_average_comp]
    change ((d ^ h)⁻¹ • ∑ q, (next r).physicalAt q).comp
      (d⁻¹ • ∑ p, acceptingPhysicalRoundAt pre attack accepts r p) = _
    rw [ih r, ← acceptingPhysicalRound_average]

/-- Exact twirl of the simultaneous uniform average over the original full
consumed-pad sequence for an adaptive attack. -/
theorem AdaptiveTwirlPlan.explicit_average_eq_twirled {m : ℕ} {A R B : Type*}
    [Fintype A] [Fintype R] {h : ℕ} (P : AdaptiveTwirlPlan m A R B h) :
    ((Fintype.card (cvqcPrivate20_Masks m) : ℂ) ^ h)⁻¹ • (∑ keys : Fin h → cvqcPrivate20_Masks m, P.physicalAt keys) = P.twirled :=
  P.physicalAt_average.trans P.physical_eq_twirled

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCopyCompiledReadout


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- At the final computational measurement, the retained X exponents are the
only keys needed to decode the raw row bits. -/
def realCopyDecodeOutput {rows : ℕ} (key : Fin rows → RealCopyWireKey) (raw : Qubits rows) :
    Qubits rows := fun i => xor (raw i) (decide ((key i).1 = 1))

private noncomputable def cvqcPrivate21_wireOutputPhase (k : RealCopyWireKey) (b : Bool) : ℂ :=
  if b then eighthRoot ^ k.2.val else 1

private theorem cvqcPrivate21_wireOutputPhase_norm (k : RealCopyWireKey) (b : Bool) : ‖cvqcPrivate21_wireOutputPhase k b‖ = 1 := by
  cases b <;> simp [cvqcPrivate21_wireOutputPhase, eighthRoot_norm]

private theorem cvqcPrivate21_wirePad_entry (k : RealCopyWireKey) (a b : Bool) :
    realCopyWirePad k a b =
      if b = xor a (decide (k.1 = 1)) then cvqcPrivate21_wireOutputPhase k b else 0 := by
  obtain ⟨x, t⟩ := k
  have hx : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with rfl | rfl <;> cases a <;> cases b <;>
    simp [realCopyWirePad, padXT, pauliX, gateT, eighthRoot, cvqcPrivate21_wireOutputPhase,
      Matrix.diagonal_pow, Matrix.mul_apply, ZMod.val_one]

private theorem cvqcPrivate21_rowPad_entry {rows : ℕ} (key : Fin rows → RealCopyWireKey) (raw clear : Qubits rows) :
    realCopyRowPad key raw clear =
      if clear = realCopyDecodeOutput key raw then ∏ i, cvqcPrivate21_wireOutputPhase (key i) (clear i) else 0 := by
  classical
  unfold realCopyRowPad rowTensor
  rw [Matrix.of_apply]
  split
  · rename_i he
    simp only [cvqcPrivate21_wirePad_entry, he, realCopyDecodeOutput, if_true]
  · rename_i he
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (cvqcPrivate21_wirePad_entry _ _ _).trans (if_neg hi)

/-- The phase components of the retained X/T pad leave the decoded
computational basis law unchanged. -/
theorem realCopyRowPad_readout {rows : ℕ} (key : Fin rows → RealCopyWireKey)
    (φ : QState rows) (raw : Qubits rows) :
    ‖(realCopyRowPad key).mulVec φ raw‖ ^ 2 = ‖φ (realCopyDecodeOutput key raw)‖ ^ 2 := by
  classical
  let z := realCopyDecodeOutput key raw
  have hNorm : ‖∏ i, cvqcPrivate21_wireOutputPhase (key i) (z i)‖ = 1 := by
    simp only [Complex.norm_prod, cvqcPrivate21_wireOutputPhase_norm, Finset.prod_const_one]
  have h : (realCopyRowPad key).mulVec φ raw =
      (∏ i, cvqcPrivate21_wireOutputPhase (key i) (z i)) * φ z := by
    simp only [Matrix.mulVec, dotProduct, cvqcPrivate21_rowPad_entry, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, z]
  rw [h, norm_mul, hNorm, one_mul]

/-- Each specified raw branch of the complete real copy has exactly the same
decoded output law as the original circuit, multiplied by its fixed branch
probability. This equality also holds for unnormalized initial amplitudes. -/
theorem runRealCopyCompiled_readout {n : ℕ} (c : Layered n) (slots : ℕ)
    (hSlots : (brickworkCompiledStrips c).length ≤ slots)
    (key : Fin (n + 2) → RealCopyWireKey) (record : ℕ → RealCopyColumnRecord (n + 2))
    (ψ : QState (n + 2)) (raw : Qubits (n + 2)) :
    let r := runRealCopyCompiled c slots key record
    ‖r.2.mulVec ((realCopyRowPad key).mulVec ψ) raw‖ ^ 2 =
      ((2 : ℝ) ^ (n + 2))⁻¹ ^ (8 * slots) *
        ‖runLayered (brickworkPaddedCircuit c) ψ (realCopyDecodeOutput r.1 raw)‖ ^ 2 := by
  obtain ⟨a, ha, h⟩ := runRealCopyCompiled_apply c slots hSlots key record ψ
  dsimp only at h ⊢
  rw [h, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ha, realCopyRowPad_readout]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationOuterSchedule


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker MatrixOrder ComplexOrder

private abbrev cvqcPrivate22_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate22_Key (m : ℕ) := cvqcPrivate22_Word m × cvqcPrivate22_Word m

theorem liveReference_pos {L S : Type*} [Fintype L] [Finite S] [DecidableEq L]
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) : (liveReference L Ω).PosSemidef := by
  let d : ℝ := (Fintype.card L : ℝ)⁻¹
  have hd : (d : ℂ) = (Fintype.card L : ℂ)⁻¹ := by simp [d]
  have hScale : d • (1 : Matrix L L ℂ) = (Fintype.card L : ℂ)⁻¹ • (1 : Matrix L L ℂ) := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, hd, smul_eq_mul]
  rw [liveReference, ← hScale]
  exact (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ d)).kronecker hΩ

theorem corrected_reference_mass {L S B : Type*}
    [Fintype L] [Fintype S] [Fintype B] [DecidableEq L] [DecidableEq S]
    (Ω : Matrix S S ℂ) (K : Matrix B (L × S) ℂ) (Q : Matrix L L ℂ) (hQ : Q * Qᴴ = 1) :
    refMass (liveReference L Ω) (K * (Q ⊗ₖ (1 : Matrix S S ℂ))) =
      refMass (liveReference L Ω) K := by
  let U := Q ⊗ₖ (1 : Matrix S S ℂ)
  change refMass (liveReference L Ω) (K * U) = _
  have h := liveReference_unitary Q hQ Ω
  unfold refMass
  rw [Matrix.conjTranspose_mul]
  have he : K * U * liveReference L Ω * (Uᴴ * Kᴴ) =
      K * (U * liveReference L Ω * Uᴴ) * Kᴴ := by simp only [Matrix.mul_assoc]
  rw [he, show U * liveReference L Ω * Uᴴ = liveReference L Ω from h]

/-- One live-wire round consumes its prescribed block and preserves the joint
reference budget, also after absorbing any report-dependent unitary byproduct. -/
theorem corrected_live_reference_step {m : ℕ} {L₀ L S R : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [Fintype R]
    [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (split : L₀ ≃ cvqcPrivate22_Word m × L)
    (U : Matrix L₀ L₀ ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (G : Matrix (L₀ × S) (L₀ × S) ℂ)
    (M : Matrix (cvqcPrivate22_Word m × (R × (L × S))) (cvqcPrivate22_Word m × (L × S)) ℂ) (hM : IsKrausContraction M)
    (correction : cvqcPrivate22_Key m → R → Matrix L L ℂ)
    (hCorrection : ∀ q r, correction q r * (correction q r)ᴴ = 1) :
    let W := liveTransport (S := S) split U
    let newOp := fun q r => retainedPauliResidual (M * (W * G * Wᴴ)) q r *
      (correction q r ⊗ₖ (1 : Matrix S S ℂ))
    (∑ q : cvqcPrivate22_Key m, ∑ r : R, refMass (liveReference L Ω) (newOp q r)) ≤ refMass (liveReference L₀ Ω) G := by
  dsimp only
  simp only [corrected_reference_mass Ω _ _ (hCorrection _ _)]
  exact outerResidual_joint_reference_transport _ (liveTransport_isometry split U hU) G M hM
    (liveReference L Ω) (liveReference_pos Ω hΩ) (liveReference L₀ Ω)
    (liveTransport_reference split U hU' Ω)

private def cvqcPrivate22_splitHistory {J : Type*} (h : ℕ) : ((Fin h → J) × J) ≃ (Fin (h + 1) → J) where
  toFun q := Fin.snoc q.1 q.2
  invFun q := (Fin.init q, q (Fin.last h))
  left_inv q := Prod.ext (Fin.init_snoc (α := fun _ => J) q.2 q.1)
    (Fin.snoc_last (α := fun _ => J) q.2 q.1)
  right_inv := Fin.snoc_init_self

/-- The paper's joint outer budget along an entire live-wire schedule. Each actual
history step transports the incoming residual, applies a complete contractive map,
twirls its consumed block, keeps its raw report, and absorbs a unitary correction. -/
theorem corrected_live_schedule_budget {m rounds : ℕ} {S R : Type*} [Fintype S] [Fintype R] [DecidableEq S]
    (L : ℕ → Type*) [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)]
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (split : ∀ k, k < rounds → L k ≃ cvqcPrivate22_Word m × L (k + 1))
    (U : ∀ k, Matrix (L k) (L k) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (hU' : ∀ k, U k * (U k)ᴴ = 1)
    (G : ∀ k, (Fin k → cvqcPrivate22_Key m × R) → Matrix (L k × S) (L k × S) ℂ)
    (M : ∀ k, (Fin k → cvqcPrivate22_Key m × R) →
      Matrix (cvqcPrivate22_Word m × (R × (L (k + 1) × S))) (cvqcPrivate22_Word m × (L (k + 1) × S)) ℂ)
    (hM : ∀ k p, IsKrausContraction (M k p))
    (correction : ∀ k, (Fin k → cvqcPrivate22_Key m × R) → cvqcPrivate22_Key m → R → Matrix (L (k + 1)) (L (k + 1)) ℂ)
    (hCorrection : ∀ k p q r, correction k p q r * (correction k p q r)ᴴ = 1)
    (hReplay : ∀ k (hk : k < rounds) (p : Fin k → cvqcPrivate22_Key m × R) q r,
      let W := liveTransport (S := S) (split k hk) (U k)
      G (k + 1) (Fin.snoc p (q, r)) =
        retainedPauliResidual (M k p * (W * G k p * Wᴴ)) q r *
          (correction k p q r ⊗ₖ (1 : Matrix S S ℂ))) :
    (∑ p : Fin rounds → cvqcPrivate22_Key m × R, refMass (liveReference (L rounds) Ω) (G rounds p)) ≤
      refMass (liveReference (L 0) Ω) (G 0 Fin.elim0) := by
  let w := fun k p => refMass (liveReference (L k) Ω) (G k p)
  have hStep (k : ℕ) (hk : k < rounds) (p : Fin k → cvqcPrivate22_Key m × R) :
      (∑ t : cvqcPrivate22_Key m × R, w (k + 1) (Fin.snoc p t)) ≤ w k p := by
    rw [Fintype.sum_prod_type]
    simp only [w, hReplay k hk p]
    exact corrected_live_reference_step Ω hΩ (split k hk) (U k) (hU k) (hU' k) (G k p)
      (M k p) (hM k p) (correction k p) (hCorrection k p)
  have hAll (k : ℕ) (hk : k ≤ rounds) : (∑ p : Fin k → cvqcPrivate22_Key m × R, w k p) ≤ w 0 Fin.elim0 := by
    induction k with
    | zero =>
      simp only [Fintype.sum_unique]
      rw [Subsingleton.elim (default : Fin 0 → cvqcPrivate22_Key m × R) Fin.elim0]
    | succ k ih =>
      rw [← Equiv.sum_comp (cvqcPrivate22_splitHistory k) (w (k + 1)), Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun p _ => hStep k hk p).trans (ih (Nat.le_of_succ_le hk))
  exact hAll rounds (Nat.le_refl rounds)

end QSampVerif.Distillation

end


