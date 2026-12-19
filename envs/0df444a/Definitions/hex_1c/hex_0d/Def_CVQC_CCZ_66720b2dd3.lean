-- Prove2me | Definitions.hex_1c.hex_0d.Def_CVQC_CCZ_66720b2dd3
-- name    : CVQC_CCZ_66720b2dd3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:05:06.959486+00:00
-- url     : https://prove2.me/theorems/1c0de483-fade-5e4e-8a90-b04d5ebf594b
-- title:
--   CCZ One Bad Conditional Budget
-- statement:
--   - **CCZ One Bad Conditional Budget.** For each ciphertext history the hidden plaintext branch is an accepted instrument. Combining them maintains a joint bound when the ciphertext residual sees only the outer history.
--   - **CCZ One Bad Decoder Physical Bell.** The reconstructed physical masks on the actual eleven measured data-control packets, after the literal 177 decoder CNOTs.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadConditionalBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadConditionalBudget.lean), [Lem_QSampVerif_CCZOneBadDecoderPhysicalBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadDecoderPhysicalBell.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadConditionalBudget.lean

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

import Definitions.hex_77.hex_10.Def_CVQC_CCZ_b3ea4eeb8b
import Definitions.hex_ed.hex_71.Def_CVQC_CCZ_0818e3f048


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZOneBadConditionalBudget


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ PauliBinary
open scoped Matrix Classical MatrixOrder ComplexOrder Kronecker

private abbrev cvqcPrivate1_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- For each ciphertext history the hidden plaintext branch is an
accepted instrument. Combining them maintains a joint bound when the
ciphertext residual sees only the outer history. -/
theorem nativeUseConditionalJoint_budget {O A D S T : Type*} [Fintype O] [Fintype A] [DecidableEq A]
    [Fintype D] [Fintype S] [DecidableEq S] [Fintype T]
    {J : O → Type*} [∀ o, Fintype (J o)] (K : ∀ o, J o → Matrix D A ℂ)
    (C : O → Matrix T S ℂ) (hK : ∀ o, (∑ j, (K o j)ᴴ * K o j) ≤ 1)
    (hC : (∑ o, (C o)ᴴ * C o) ≤ 1) :
    (∑ p : Sigma J, ((K p.1 p.2)ᴴ * K p.1 p.2) ⊗ₖ ((C p.1)ᴴ * C p.1)) ≤ 1 := by
  rw [Fintype.sum_sigma]
  let E (o : O) := (C o)ᴴ * C o
  let P (o : O) := ∑ j, (K o j)ᴴ * K o j
  have hReduce (o : O) :
      (∑ j, ((K o j)ᴴ * K o j) ⊗ₖ E o) = P o ⊗ₖ E o := by
    ext ⟨a,s⟩ ⟨d,t⟩
    simp only [P,Matrix.kronecker_apply,Matrix.sum_apply,Finset.sum_mul]
  have hL (o : O) : P o ⊗ₖ E o ≤ (1 : Matrix A A ℂ) ⊗ₖ E o := by
    apply Matrix.le_iff.mpr
    have hp := (Matrix.le_iff.mp (hK o)).kronecker (Matrix.posSemidef_conjTranspose_mul_self (C o))
    convert hp using 1
    ext ⟨a,s⟩ ⟨d,t⟩
    simp only [Matrix.sub_apply,Matrix.kronecker_apply,sub_mul,E,P]
  change (∑ o, ∑ j, ((K o j)ᴴ * K o j) ⊗ₖ E o) ≤ 1
  simp only [hReduce]
  refine (Finset.sum_le_sum (fun o _ => hL o)).trans ?_
  have hRight : (∑ o, (1 : Matrix A A ℂ) ⊗ₖ E o) = (1 : Matrix A A ℂ) ⊗ₖ (∑ o, E o) := by
    ext ⟨a,s⟩ ⟨d,t⟩
    simp only [Matrix.kronecker_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [hRight,← Matrix.one_kronecker_one]
  apply Matrix.le_iff.mpr
  have hp := (Matrix.PosSemidef.one : (1 : Matrix A A ℂ).PosSemidef).kronecker (Matrix.le_iff.mp hC)
  convert hp using 1
  ext ⟨a,s⟩ ⟨d,t⟩
  simp only [Matrix.sub_apply,Matrix.kronecker_apply,mul_sub,E]

/-- The actual local flagged-invocation instrument may vary with the
physical shift table and permutation. For each outer history its inner
sum still admits the same exact decoder reference budget. -/
theorem nativeUseBadWorkingKraus_decoder_reference {O S B : Type*} [Fintype O]
    [Fintype S] [DecidableEq S] [Fintype B]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (bad : Fin 14)
    (magic : O → CoordinateTriple v → ℂ) (mask : O → ∀ k, cvqcPrivate1_W v k)
    (hMagic : ∀ o, nativePlainMass (magic o) ≤ 1)
    (C : O → Matrix B (BinaryWord (DecoderPositions (Positions v)) × S) ℂ)
    (hC : (∑ o, (C o)ᴴ * C o) ≤ 1)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (s : ℝ) (hs : 0 ≤ s) :
    let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
    ∀ mods : (O × J) → SyndromeRegisters (Pad (Positions v)),
    let K (o : O) (p : J) := nativeUseBadWorkingKraus v split tr π (magic o) (mask o) p.1 p.2.1 p.2.2
    let ρ := (s : ℂ) • ((1 : Matrix (BinaryWord (DecoderPositions (Positions v)))
      (BinaryWord (DecoderPositions (Positions v))) ℂ) ⊗ₖ Ω)
    (∑ p : O × J, ‖oneBadCoefficient v bad (K p.1 p.2) (unpermuteSyndromeFlips π (mods p))‖^2 *
      refMass ρ (C p.1 * (decoderTerminalPauli bad (mods p) ⊗ₖ (1 : Matrix S S ℂ)))) ≤ ρ.trace.re := by
  dsimp only
  intro mods
  let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
  let K (o : O) (p : J) := nativeUseBadWorkingKraus v split tr π (magic o) (mask o) p.1 p.2.1 p.2.2
  let D (p : O × J) := C p.1
  have hJoint := nativeUseConditionalJoint_budget K C
    (fun o => nativeUseBadWorkingKraus_budget v split tr π (magic o) (mask o) (hMagic o)) hC
  have h' : (∑ p : O × J, ((K p.1 p.2)ᴴ * K p.1 p.2) ⊗ₖ ((D p)ᴴ * D p)) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_sigma] at hJoint
    exact hJoint
  exact oneBadDecoder_joint_referenceBudget v bad π mods (fun p : O × J => K p.1 p.2) D Ω hΩ s hs h'

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZOneBadDecoderPhysicalBell


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary Distillation CCZInjection
open scoped Matrix Classical

private abbrev cvqcPrivate2_Tape (v : ℕ) :=
  ∀ k : Fin (14*10), (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- The reconstructed physical masks on the actual eleven measured
data-control packets, after the literal 177 decoder CNOTs. -/
def decoderMeasuredControlPads {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (j : Fin 11) : Pad (Positions v) :=
  let w := decoderHadamardWire j
  decoderPhysicalPadTable (decoderReconstructedPadTable i q) (transversalAddress w.2 w.1)

theorem decoderMeasuredControlPads_formula {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) :
    decoderMeasuredControlPads i q = decoderBellDataFault (reconstructedDecoderInput i q) :=
  funext (decoderPhysicalPadTable_reconstructed_at i q)

/-- Exact raw decoder Bell row with the already reconstructed physical
Paulis on its original data inputs and independent physical Pauli faults
at the actual measurements. The only additional factor is a unit phase. -/
theorem reconstructedDecoderBell_eq_effective {Ref : Type*} (v : ℕ) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (x : Ref) :
    let d := decoderMeasuredControlPads i syn
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2
    readAttackedBellPairBank v 11 (fun j => (decoder j).1) (fun j => (decoder j).2)
      (bellPairBankDataFault v 11 d (encodeBellPairs v 11 π p r ψ)) raw x =
      (∏ j, sign ((decoder j).1.z ⬝ᵥ (d j).x + (decoder j).2.z ⬝ᵥ (d j).x)) *
        attackedBellPairs v 11 π p r e f ψ raw x := by
  dsimp only
  rw [readAttackedBellPairBank_dataFault,readAttackedBellPairBank_encoded]
  rw [show (fun i' : Fin 11 => ⟨(decoder i').1.x + (decoderMeasuredControlPads i syn i').x,
      (decoder i').1.z + (decoderMeasuredControlPads i syn i').z⟩) =
      (fun j => (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1) from by
    rw [decoderMeasuredControlPads_formula]
    rfl]
  rw [show (fun i' : Fin 11 => ⟨(decoder i').2.x + (decoderMeasuredControlPads i syn i').x,(decoder i').2.z⟩) =
      (fun j => (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2) from by
    rw [decoderMeasuredControlPads_formula]
    funext j
    simp only [decoderEffectiveFaults,addPhysicalPads,add_zero]]

/-- The actual decoder Bell row with its incoming reconstructed physical
Pauli vanishes upon a checked-trap hit at one of the 22 relevant
locations. The original physical pad keys and raw report are fixed. -/
theorem reconstructedDecoderBell_checkedTrap_zero {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (useTape : cvqcPrivate2_Tape v) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel) (j : Fin 11 × Fin 2)
    (hAccept : decodeBellPairs v 11 π p r raw = some b)
    (hTrap : ¬ (oneBadReadSupport v split i useTape syn decoder (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := i) (.inr j)).unchecked) :
    readAttackedBellPairBank v 11 (fun l => (decoder l).1) (fun l => (decoder l).2)
      (bellPairBankDataFault v 11 (decoderMeasuredControlPads i syn) (encodeBellPairs v 11 π p r ψ)) raw = 0 := by
  funext x
  have h := oneBadDecoder_accepted_trap_zero v split i π useTape syn decoder p r ψ raw b j hAccept hTrap
  rw [reconstructedDecoderBell_eq_effective]
  rw [show attackedBellPairs v 11 π p r
    (fun j => (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1)
    (fun j => (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2) ψ raw = 0 from h]
  simp

end QSampVerif.TriorthogonalCCZ

end


