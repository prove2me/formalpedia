-- Prove2me | Definitions.hex_77.hex_10.Def_CVQC_CCZ_b3ea4eeb8b
-- name    : CVQC_CCZ_b3ea4eeb8b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:02:19.333133+00:00
-- url     : https://prove2.me/theorems/771089aa-011c-5301-9897-58be2d587669
-- title:
--   CCZ One Bad Working Kraus
-- statement:
--   - **CCZ One Bad Working Kraus.** The initial three magic and three data addresses, in their actual order in the physical invocation.
--   - **Triorthogonal Decoder Packet Pauli.** The propagated physical Pauli of the literal 177 decoder CNOTs, using the original packet addresses at both ends.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadWorkingKraus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadWorkingKraus.lean), [Lem_QSampVerif_TriorthogonalDecoderPacketPauli](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalDecoderPacketPauli.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadWorkingKraus.lean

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

import Definitions.hex_57.hex_b7.Def_CVQC_CCZ_38d88635b8
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec
import Definitions.hex_5d.hex_07.Def_CVQC_CCZ_753bf59572
import Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZOneBadWorkingKraus


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1200000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev cvqcPrivate1_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The initial three magic and three data addresses, in their actual
order in the physical invocation. -/
def nativeUseBadInputSplit (v : ℕ) : RegisterBasis v 6 ≃ CoordinateTriple v × CoordinateTriple v :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Equiv.refl (Report v))).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) (Report v))

private def cvqcPrivate1_inputEquiv (v : ℕ) : NativeUseBareTime v 0 Unit ≃ CoordinateTriple v × CoordinateTriple v where
  toFun x := nativeUseBadInputSplit v x.1
  invFun x := ((nativeUseBadInputSplit v).symm x,Fin.elim0,())
  left_inv x := by
    rcases x with ⟨a,r,⟨⟩⟩
    apply Prod.ext ((nativeUseBadInputSplit v).symm_apply_apply a)
    exact Prod.ext (funext fun j => j.elim0) rfl
  right_inv := (nativeUseBadInputSplit v).apply_symm_apply

private def cvqcPrivate1_outputEquiv (v : ℕ) : NativeUseBareTime v (physicalReadPathEnd 0 10) Unit ≃
    RegisterBasis v 6 × CoordinateTriple v where
  toFun x := (x.2.1,x.1)
  invFun x := (x.2,x.1,())
  left_inv x := by rcases x with ⟨a,r,⟨⟩⟩; rfl
  right_inv _ := rfl

/-- Tensor an arbitrary physical magic ket in front of the three
working data packets. The magic can vary with the trap permutation. -/
noncomputable def nativeUseBadMagicSupply (v : ℕ) (magic : CoordinateTriple v → ℂ) :
    Matrix (NativeUseBareTime v 0 Unit) (CoordinateTriple v) ℂ :=
  fun x d => magic (cvqcPrivate1_inputEquiv v x).1 * if (cvqcPrivate1_inputEquiv v x).2 = d then 1 else 0

theorem nativeUseBadMagicSupply_apply (v : ℕ) (magic ψ : CoordinateTriple v → ℂ)
    (x : NativeUseBareTime v 0 Unit) :
    (nativeUseBadMagicSupply v magic *ᵥ ψ) x =
      magic (nativeUseBadInputSplit v x.1).1 * ψ (nativeUseBadInputSplit v x.1).2 := by
  unfold nativeUseBadMagicSupply Matrix.mulVec dotProduct
  simp only [mul_assoc,ite_mul,one_mul,zero_mul,← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  exact congrArg _ (if_pos (Finset.mem_univ _))

theorem nativeUseBadMagicSupply_mass (v : ℕ) (magic ψ : CoordinateTriple v → ℂ) :
    nativePlainMass (nativeUseBadMagicSupply v magic *ᵥ ψ) = nativePlainMass magic * nativePlainMass ψ := by
  unfold nativePlainMass
  rw [← Equiv.sum_comp (cvqcPrivate1_inputEquiv v).symm]
  simp only [nativeUseBadMagicSupply_apply]
  change (∑ z : CoordinateTriple v × CoordinateTriple v,
    ‖magic (cvqcPrivate1_inputEquiv v ((cvqcPrivate1_inputEquiv v).symm z)).1 * ψ (cvqcPrivate1_inputEquiv v ((cvqcPrivate1_inputEquiv v).symm z)).2‖^2) = _
  simp only [Equiv.apply_symm_apply,norm_mul,mul_pow,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]

/-- The Kraus operator supported on the flagged data triple, with the
six retired packets retained as exact private outcome coordinates. -/
noncomputable def nativeUseBadWorkingKraus (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (magic : CoordinateTriple v → ℂ) (mask : ∀ k, cvqcPrivate1_W v k)
    (b : UseDecodedRecord) (y : NativeUseBareBranchWords v π b 0 10) (retired : RegisterBasis v 6) :
    Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ :=
  (nativeUseBareBranchMatrix (Ref := Unit) v split tr π b mask 0 10 (by decide) y *
    nativeUseBadMagicSupply v magic).submatrix (fun d => (cvqcPrivate1_outputEquiv v).symm (retired,d)) id

theorem nativeUseBadWorkingKraus_apply (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (magic : CoordinateTriple v → ℂ) (mask : ∀ k, cvqcPrivate1_W v k)
    (b : UseDecodedRecord) (y : NativeUseBareBranchWords v π b 0 10) (retired : RegisterBasis v 6)
    (ψ : CoordinateTriple v → ℂ) (d : CoordinateTriple v) :
    (nativeUseBadWorkingKraus v split tr π magic mask b y retired *ᵥ ψ) d =
      (nativeUseBareBranchMatrix v split tr π b mask 0 10 (by decide) y *ᵥ
        (nativeUseBadMagicSupply v magic *ᵥ ψ)) (d,retired,()) := by
  rw [Matrix.mulVec_mulVec]
  rfl

/-- Summing strict accepted refinements, private words and retired
coordinates gives a genuine subnormalized instrument on the flagged
physical data triple whenever the incoming flagged magic has mass ≤ 1. -/
theorem nativeUseBadWorkingKraus_budget (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (magic : CoordinateTriple v → ℂ) (mask : ∀ k, cvqcPrivate1_W v k)
    (hMagic : nativePlainMass magic ≤ 1) :
    let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
    let K (j : J) := nativeUseBadWorkingKraus v split tr π magic mask j.1 j.2.1 j.2.2
    (∑ j : J, (K j)ᴴ * K j) ≤ 1 := by
  dsimp only
  apply finiteKraus_le_of_mass
  intro ψ
  rw [Fintype.sum_sigma]
  have hTerm (b : UseDecodedRecord) (y : NativeUseBareBranchWords v π b 0 10) :
      (∑ r : RegisterBasis v 6, nativePlainMass (nativeUseBadWorkingKraus v split tr π magic mask b y r *ᵥ ψ)) =
        nativePlainMass (nativeUseBareBranchMatrix v split tr π b mask 0 10 (by decide) y *ᵥ
          (nativeUseBadMagicSupply v magic *ᵥ ψ)) := by
    unfold nativePlainMass
    simp only [nativeUseBadWorkingKraus_apply]
    rw [← Equiv.sum_comp (cvqcPrivate1_outputEquiv v).symm,Fintype.sum_prod_type]
    rfl
  have hSum : (∑ b : UseDecodedRecord,
      ∑ p : NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6,
        nativePlainMass (nativeUseBadWorkingKraus v split tr π magic mask b p.1 p.2 *ᵥ ψ)) =
      ∑ b : UseDecodedRecord, ∑ y : NativeUseBareBranchWords v π b 0 10,
        nativePlainMass (nativeUseBareBranchMatrix v split tr π b mask 0 10 (by decide) y *ᵥ
          (nativeUseBadMagicSupply v magic *ᵥ ψ)) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun y _ => hTerm b y)
  rw [hSum]
  have hMass : nativePlainMass (nativeUseBadMagicSupply v magic *ᵥ ψ) ≤ nativePlainMass ψ := by
    rw [nativeUseBadMagicSupply_mass]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hMagic
  exact (nativeUseBareBranchMatrix_total_mass_le v split tr π mask
    (nativeUseBadMagicSupply v magic *ᵥ ψ)).trans hMass

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalDecoderPacketPauli


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1350000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix Classical

private abbrev cvqcPrivate2_Pack (v : ℕ) := Fin 3 → Packets (Positions v)
private abbrev cvqcPrivate2_Keys (v : ℕ) := Fin 3 → Fin 14 → Pad (Positions v)

private def cvqcPrivate2_pull {v : ℕ} (a : cvqcPrivate2_Pack v) : cvqcPrivate2_Pack v :=
  fun r j u => (packetColumn (a r) u ᵥ* encoderMatrix) j

private def cvqcPrivate2_shifted {v : ℕ} (k : cvqcPrivate2_Keys v) (a : cvqcPrivate2_Pack v) : cvqcPrivate2_Pack v := fun r j => a r j + (k r j).x

private noncomputable def cvqcPrivate2_phase {v : ℕ} (k : cvqcPrivate2_Keys v) (a : cvqcPrivate2_Pack v) : ℂ :=
  ∏ r : Fin 3, ∏ j : Fin 14, sign ((k r j).z ⬝ᵥ (a r j + (k r j).x))

private def cvqcPrivate2_flattenKeys {v : ℕ} (k : cvqcPrivate2_Keys v) : RegisterKeys v 42 :=
  fun j => let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j; k a.1 a.2

private def cvqcPrivate2_unflattenKeys {v : ℕ} (k : RegisterKeys v 42) : cvqcPrivate2_Keys v := fun r j => k (transversalAddress j r)

private theorem cvqcPrivate2_flattenKeys_unflatten {v : ℕ} (k : RegisterKeys v 42) : cvqcPrivate2_flattenKeys (cvqcPrivate2_unflattenKeys k) = k := by
  funext j
  obtain ⟨⟨r,l⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective j
  simp [cvqcPrivate2_flattenKeys,cvqcPrivate2_unflattenKeys,transversalAddress]

private theorem cvqcPrivate2_pad_groups_apply {Ref : Type*} {v : ℕ} (k : cvqcPrivate2_Keys v) (f : RegisterBasis v 42 → Ref → ℂ)
    (a : cvqcPrivate2_Pack v) (r : Ref) :
    applyRegisterPads (Equiv.refl _) (cvqcPrivate2_flattenKeys k) f ((decoderPacketChart v).symm a) r =
      cvqcPrivate2_phase k a * f ((decoderPacketChart v).symm (cvqcPrivate2_shifted k a)) r := by
  let E := decoderPacketChart v
  let A := E.symm a
  have ha (r : Fin 3) (j : Fin 14) : A (transversalAddress j r) = a r j :=
    (decoderPacketChart_apply v A r j).symm.trans (congrFun (congrFun (E.apply_symm_apply a) r) j)
  have hk (r : Fin 3) (j : Fin 14) : cvqcPrivate2_flattenKeys k (transversalAddress j r) = k r j := by
    simp [cvqcPrivate2_flattenKeys,transversalAddress]
  rw [registerPads_explicit]
  let P (j : Fin 42) := sign ((cvqcPrivate2_flattenKeys k j).z ⬝ᵥ (A j + (cvqcPrivate2_flattenKeys k j).x))
  let y (j : Fin 42) := rawZIndex (Equiv.refl _) (cvqcPrivate2_flattenKeys k j) (A j)
  change (∏ j, P j) * f y r = _
  have hP : (∏ j, P j) = cvqcPrivate2_phase k a := by
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42) P,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro r _
    apply Finset.prod_congr rfl
    intro j _
    change P (transversalAddress j r) = _
    unfold P
    rw [ha,hk]
  have hY : E y = cvqcPrivate2_shifted k a := by
    funext r j
    rw [decoderPacketChart_apply]
    unfold y cvqcPrivate2_shifted
    rw [hk,ha]
    rfl
  have hh : y = E.symm (cvqcPrivate2_shifted k a) := (E.symm_apply_apply y).symm.trans (congrArg E.symm hY)
  rw [hP,hh]

private theorem cvqcPrivate2_phase_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ j ∈ s, f j) = ∏ j ∈ s, sign (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert a s hs ih => rw [Finset.sum_insert hs,Finset.prod_insert hs,sign_add,ih]

private theorem cvqcPrivate2_phase_column {v : ℕ} (k : cvqcPrivate2_Keys v) (a : cvqcPrivate2_Pack v) : cvqcPrivate2_phase k a =
    ∏ r : Fin 3, sign (∑ u : Positions v, packetColumn (fun j => (k r j).z) u ⬝ᵥ
      (packetColumn (a r) u + packetColumn (fun j => (k r j).x) u)) := by
  unfold cvqcPrivate2_phase
  apply Finset.prod_congr rfl
  intro r _
  rw [← cvqcPrivate2_phase_sum]
  apply congrArg sign
  simp only [dotProduct,packetColumn,Pi.add_apply]
  exact Finset.sum_comm

private theorem cvqcPrivate2_pull_shift_phase {v : ℕ} (k : cvqcPrivate2_Keys v) (a : cvqcPrivate2_Pack v) :
    let p r := decodePacketPads (k r)
    cvqcPrivate2_pull (cvqcPrivate2_shifted p a) = cvqcPrivate2_shifted k (cvqcPrivate2_pull a) ∧ cvqcPrivate2_phase k (cvqcPrivate2_pull a) = cvqcPrivate2_phase p a := by
  dsimp only
  let p r := decodePacketPads (k r)
  let X (r : Fin 3) (u : Positions v) := packetColumn (fun j => (k r j).x) u
  let Z (r : Fin 3) (u : Positions v) := packetColumn (fun j => (k r j).z) u
  let Y (r : Fin 3) (u : Positions v) := packetColumn (a r) u
  have x (r : Fin 3) (u : Positions v) :
      (Y r u + X r u ᵥ* decoderMatrix) ᵥ* encoderMatrix = Y r u ᵥ* encoderMatrix + X r u := by
    rw [Matrix.add_vecMul,Matrix.vecMul_vecMul,decoder_mul_encoder,Matrix.vecMul_one]
  constructor
  · funext r j u
    exact congrFun (x r u) j
  · rw [cvqcPrivate2_phase_column,cvqcPrivate2_phase_column]
    apply Finset.prod_congr rfl
    intro r _
    apply congrArg sign
    apply Finset.sum_congr rfl
    intro u _
    change Z r u ⬝ᵥ (Y r u ᵥ* encoderMatrix + X r u) =
      (encoderMatrix *ᵥ Z r u) ⬝ᵥ (Y r u + X r u ᵥ* decoderMatrix)
    rw [← x r u,dotProduct_comm (Z r u),← Matrix.dotProduct_mulVec,dotProduct_comm]

/-- The propagated physical Pauli of the literal 177 decoder CNOTs,
using the original packet addresses at both ends. -/
def decoderPhysicalPadTable {v : ℕ} (k : RegisterKeys v 42) : RegisterKeys v 42 :=
  cvqcPrivate2_flattenKeys (fun r => decodePacketPads (cvqcPrivate2_unflattenKeys k r))

/-- Exact physical decoder CNOT covariance on arbitrary joint
ciphertext amplitudes, without any codespace assumption. -/
theorem runThreeBlockCnot_decoder_physicalPauli {Ref : Type*} {v : ℕ}
    (k : RegisterKeys v 42) (f : RegisterBasis v 42 → Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (applyRegisterPads (Equiv.refl _) k f) =
      applyRegisterPads (Equiv.refl _) (decoderPhysicalPadTable k) (runThreeBlockCnot outerDecoderGates f) := by
  funext a r
  let E := decoderPacketChart v
  let N := cvqcPrivate2_unflattenKeys k
  let P r := decodePacketPads (N r)
  obtain ⟨b,rfl⟩ := E.symm.surjective a
  have hC (D : RegisterBasis v 42 → Ref → ℂ) (a : cvqcPrivate2_Pack v) :
      runThreeBlockCnot outerDecoderGates D (E.symm a) r = D (E.symm (cvqcPrivate2_pull a)) r := by
    rw [runThreeBlockCnot_decoder_pullback]
    rw [show decoderPacketChart v (E.symm a) = a from E.apply_symm_apply a]
    rfl
  change runThreeBlockCnot outerDecoderGates (applyRegisterPads (Equiv.refl _) k f) (E.symm b) r =
    applyRegisterPads (Equiv.refl _) (cvqcPrivate2_flattenKeys P) (runThreeBlockCnot outerDecoderGates f) (E.symm b) r
  rw [hC,← cvqcPrivate2_flattenKeys_unflatten k,cvqcPrivate2_pad_groups_apply,cvqcPrivate2_pad_groups_apply,hC]
  obtain ⟨hWord,hPhase⟩ := cvqcPrivate2_pull_shift_phase N b
  rw [hWord,hPhase]

/-- The physical decoder's entire propagated pad table agrees with
the blockwise propagation of the reconstructed fault. -/
theorem decoderPhysicalPadTable_reconstructed_all {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (r : Fin 3) (j : Fin 14) :
    decoderPhysicalPadTable (decoderReconstructedPadTable i q) (transversalAddress j r) =
      decodePacketPads (reconstructedDecoderInput i q r) j := by
  unfold decoderPhysicalPadTable cvqcPrivate2_flattenKeys cvqcPrivate2_unflattenKeys decoderReconstructedPadTable transversalAddress
  simp only [Equiv.symm_apply_apply]

/-- The propagated data-control masks in the actual eleven decoder
Hadamard Bell gadgets agree with the effective-history formula. -/
theorem decoderPhysicalPadTable_reconstructed_at {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (j : Fin 11) :
    let w := decoderHadamardWire j
    decoderPhysicalPadTable (decoderReconstructedPadTable i q) (transversalAddress w.2 w.1) =
      decoderBellDataFault (reconstructedDecoderInput i q) j :=
  decoderPhysicalPadTable_reconstructed_all i q (decoderHadamardWire j).1 (decoderHadamardWire j).2

end QSampVerif.TriorthogonalCCZ

end


