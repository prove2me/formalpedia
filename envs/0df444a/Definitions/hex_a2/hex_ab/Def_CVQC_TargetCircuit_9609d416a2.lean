-- Prove2me | Definitions.hex_a2.hex_ab.Def_CVQC_TargetCircuit_9609d416a2
-- name    : CVQC_TargetCircuit_9609d416a2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:25:11.842826+00:00
-- url     : https://prove2.me/theorems/a2abaf01-8229-5136-b41d-0d6ecef88f8d
-- title:
--   Target Chronological Matrices
-- statement:
--   - **Target Chronological Matrices.** The native loaded matrix at each certified original target step. The physical side uses the original selected wire order.
--   - **Target Clear Fresh.** The private member order simply renames the existing auxiliary coordinates of one target CCZ.
--   - **Target Chronological Hadamard Rows.** A moved read matrix exposes the same clear row in the corresponding physical word coordinate and the next carried chart.
--   - **Target Chronological Pads.** Read the actual member selected by the strict control bit and the original private order at every CCZ gate.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetChronologicalMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalMatrices.lean), [Lem_QSampVerif_ProtocolTargetClearFresh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearFresh.lean), [Lem_QSampVerif_ProtocolTargetChronologicalHadamardRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalHadamardRows.lean), [Lem_QSampVerif_ProtocolTargetChronologicalPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalPads.lean), [Lem_QSampVerif_ProtocolTargetClearFreshComponents](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearFreshComponents.lean), [Lem_QSampVerif_ProtocolTargetClearGateState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearGateState.lean), [Lem_QSampVerif_ProtocolTargetChronologicalCCZBoundary](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalCCZBoundary.lean), [Lem_QSampVerif_ProtocolTargetChronologicalCCZRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalCCZRows.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalMatrices.lean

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

import Definitions.hex_6f.hex_00.Def_CVQC_TargetCircuit_b3813130cf
import Definitions.hex_a4.hex_28.Def_CVQC_TargetCircuit_84803dd432
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_d5.hex_e6.Def_CVQC_TargetCircuit_d7fde49581
import Definitions.hex_29.hex_be.Def_CVQC_CCZ_327d912a8b
import Definitions.hex_b5.hex_48.Def_CVQC_TargetCircuit_cd17c11093
import Definitions.hex_3c.hex_c5.Def_CVQC_TargetCircuit_c63114bac8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalMatrices


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate1_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate1_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate1_TerminalStart (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate1_Last lam C)
private abbrev cvqcPrivate1_HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

theorem targetChronologicalHadamardSucc {lam : ℕ} {C : TargetCircuit}
    (i : Fin (cvqcPrivate1_Last lam C)) (r : Fin (cvqcPrivate1_Width lam C)) (h : (compiledTargetWord lam C)[i] = .h r) :
    targetReadGateStart lam C (i.val+1) = targetReadGateStart lam C i.val+1 := by
  have he := targetReadGateStart_succ lam C i
  rw [h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at he
  exact he

noncomputable def targetWindowMatrixMove {a b : ℕ} {I J I' J' : Type}
    (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (M : Matrix (NativeMeasuredWord b × J) I ℂ) : Matrix (NativeMeasuredWord a × J') I' ℂ :=
  M.submatrix ((Equiv.cast (congrArg NativeMeasuredWord width)).prodCongr result) source

noncomputable def targetChronologicalTerminalEquiv {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    (s : ℕ) →
    targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate1_TerminalStart lam C+s) ≃
      TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C hOut R) (cvqcPrivate1_TerminalStart lam C+s)
  | 0 => (Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (cvqcPrivate1_Last lam C) le_rfl)).trans
    (targetTerminalGateBasis v lam C hOut R)
  | s+1 => Equiv.cast (targetChronologicalBasis_terminal R hOut split tracks (s+1) (Nat.succ_pos _))

/-- The native loaded matrix at each certified original target step.
The physical side uses the original selected wire order. The clear
side uses the strict decoder's frame and the original trap permutation. -/
noncomputable def TargetChronologicalRead.prepare {v lam : ℕ} {C : TargetCircuit} {k : ℕ}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (select : Fin (cvqcPrivate1_Last lam C) → Fin 3 → Bool)
    (r : TargetChronologicalRead lam C k) (clear : Option (Equiv.Perm (Positions v) × TargetPadRefinement lam C)) :
    Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × targetChronologicalBasis v lam C R hOut split tracks (k+1))
      (targetChronologicalBasis v lam C R hOut split tracks k) ℂ := by
  cases r with
  | hadamard i wire hGate =>
    let e₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    have hEnd : targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+1) =
        TargetGateBoundaryBasis v lam C R (i.val+1) := by
      rw [← targetChronologicalHadamardSucc i wire hGate]
      exact targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt
    let e₁ := Equiv.cast hEnd
    have hWidth : targetReadPadWidth v lam C (targetReadGateStart lam C i.val) = 1*(3*7^v+3*7^v) := by
      rw [targetReadPadWidth,targetReadRound_hadamard lam C i wire hGate,targetRoundPadWidth]
    let Ref := TargetGateOutside v lam C R i
    let H := loadedHadamardPreparation v (cvqcPrivate1_Width lam C) wire Ref
    let M : Matrix (cvqcPrivate1_HWord v × (RegisterBasis v (cvqcPrivate1_Width lam C) × Ref)) (LoadedHadamardBasis v (cvqcPrivate1_Width lam C) Ref) ℂ :=
      match clear with
      | none => preparePhysicalBellRead v 1 (Equiv.refl _) H
      | some (π,b) =>
        let frame := Function.update (fun _ : Fin (cvqcPrivate1_Width lam C) => (false,false)) wire (b.hadamard i)
        let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ)
        ((1 : Matrix (cvqcPrivate1_HWord v) (cvqcPrivate1_HWord v) ℂ) ⊗ₖ Fᴴ) * preparePhysicalBellRead v 1 π H
    exact targetWindowMatrixMove hWidth (e₀.trans (targetGateHadamardInput R i wire hGate))
      (e₁.trans (targetGateHadamardOutput R i wire hGate).symm) M
  | ccz i a b c s hGate =>
    let operand := targetCCZOperandEmbedding lam C i ![a,b,c] hGate
    let Ref := TargetCCZGateOutside v lam C R i operand
    letI : Fintype Ref := targetCCZGateOutsideFintype v R i operand
    let C₀ := Equiv.cast (targetChronologicalBasis_ccz (v := v) R hOut split tracks i a b c hGate s.val s.isLt.le)
    have hNext : targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+s.val+1) =
        TargetCCZGateWindowBasis v R i operand split tracks (s.val+1) := by
      rw [Nat.add_assoc]
      exact targetChronologicalBasis_ccz R hOut split tracks i a b c hGate (s.val+1) s.isLt
    let C₁ := Equiv.cast hNext
    let chart := targetCCZGateWindowEquiv (v := v) R i a b c hGate operand split tracks (select i)
    have hWidth : targetReadPadWidth v lam C (targetReadGateStart lam C i.val+s.val) = nativeUseLayerGroupWidth v s := by
      rw [targetReadPadWidth,targetReadRound_ccz lam C i a b c s hGate,targetRoundPadWidth]
      rfl
    let M := match clear with
      | none => targetCCZPauliPrepareAt (R := Ref) v split tracks s
      | some (π,b) => targetCCZPauliClearAt (R := Ref) v split tracks π (b.ccz i) s
    exact targetWindowMatrixMove hWidth (C₀.trans (chart s.val)) (C₁.trans (chart (s.val+1))) M
  | terminal j =>
    let Ref := TargetTerminalGateReference v lam C hOut R
    let E := targetChronologicalTerminalEquiv (v := v) (lam := lam) R hOut split tracks
    let π := (clear.map Prod.fst).getD (Equiv.refl _)
    let M := targetTerminalDeleteMatrixAt v lam C Ref π (cvqcPrivate1_TerminalStart lam C+j.val)
    have hNext : cvqcPrivate1_TerminalStart lam C+(j.val+1) = cvqcPrivate1_TerminalStart lam C+j.val+1 := (Nat.add_assoc ..).symm
    let endEq := Equiv.cast (congrArg (targetChronologicalBasis v lam C R hOut split tracks) hNext.symm)
    let endDelete := Equiv.cast (congrArg (TargetTerminalDeleteBasis v lam C Ref) hNext)
    exact targetWindowMatrixMove rfl (E j.val) ((endEq.trans (E (j.val+1))).trans endDelete) M

/-- A single preparation schedule on the absolute clock of the
original target verifier, before and after the original pad transport. -/
noncomputable def targetChronologicalPrepare {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (select : Fin (cvqcPrivate1_Last lam C) → Fin 3 → Bool) (clear : Option (Equiv.Perm (Positions v) × TargetPadRefinement lam C))
    (k : ℕ) :
    Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × targetChronologicalBasis v lam C R hOut split tracks (k+1))
      (targetChronologicalBasis v lam C R hOut split tracks k) ℂ :=
  if hk : k < (targetReadRounds lam C).length then
    (targetChronologicalReadAt hk).prepare R hOut split tracks select clear
  else 0

theorem targetChronologicalPrepare_on {v lam : ℕ} {C : TargetCircuit} {k : ℕ} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (select : Fin (cvqcPrivate1_Last lam C) → Fin 3 → Bool) (clear : Option (Equiv.Perm (Positions v) × TargetPadRefinement lam C))
    (r : TargetChronologicalRead lam C k) :
    targetChronologicalPrepare R hOut split tracks select clear k = r.prepare R hOut split tracks select clear := by
  have hk : k < (targetReadRounds lam C).length :=
    List.getElem?_eq_some_iff.mp r.getElem |>.choose
  rw [targetChronologicalPrepare,dif_pos hk,Subsingleton.elim (targetChronologicalReadAt hk) r]

private theorem cvqcPrivate1_targetWindowMatrixMove_isometry {a b : ℕ} {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (M : Matrix (NativeMeasuredWord b × J) I ℂ) (h : Mᴴ * M = 1) :
    (targetWindowMatrixMove width source result M)ᴴ * targetWindowMatrixMove width source result M = 1 := by
  cases width
  exact nativePacketPreparation_reindex_isometry source result M h

theorem targetChronologicalPrepare_isometry {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (select : Fin (cvqcPrivate1_Last lam C) → Fin 3 → Bool) (k : ℕ) (hk : k < (targetReadRounds lam C).length) :
    let W := targetChronologicalPrepare (v := v) R hOut split tracks select none k
    Wᴴ * W = 1 := by
  intro W
  let r := targetChronologicalReadAt hk
  dsimp only [W]
  rw [targetChronologicalPrepare_on R hOut split tracks select none r]
  clear_value r
  cases r with
  | hadamard i wire hGate =>
    rw [TargetChronologicalRead.prepare]
    apply cvqcPrivate1_targetWindowMatrixMove_isometry
    let Ref := TargetGateOutside v lam C R i
    let prepared := loadedHadamardPreparation v (cvqcPrivate1_Width lam C) wire Ref
    have hLoad := loadedHadamardPreparation_unitary (Ref := Ref) v (cvqcPrivate1_Width lam C) wire
    have hRead := (preparePhysicalBellRead_unitary v 1 (Equiv.refl _) prepared (by
      constructor
      · ext a c
        have h := congrArg (fun D => D a c) hLoad.1
        by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
      · ext a c
        have h := congrArg (fun D => D a c) hLoad.2
        by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h)).1
    ext a c
    have h := congrArg (fun M => M a c) hRead
    by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
  | ccz i a b c s hGate =>
    rw [TargetChronologicalRead.prepare]
    apply cvqcPrivate1_targetWindowMatrixMove_isometry
    exact targetCCZPauliPrepareAt_unitary v split tracks s s.isLt
  | terminal j =>
    rw [TargetChronologicalRead.prepare]
    apply cvqcPrivate1_targetWindowMatrixMove_isometry
    have hj : cvqcPrivate1_TerminalStart lam C+j.val < cvqcPrivate1_TerminalStart lam C+C.outW.length := by
      rw [← targetTerminalWires_length lam C]
      exact Nat.add_lt_add_left j.isLt _
    let Ref := TargetTerminalGateReference v lam C hOut R
    have hRead := targetTerminalDeleteMatrixAt_isometry v lam C Ref (Equiv.refl _)
      (cvqcPrivate1_TerminalStart lam C+j.val) (Nat.le_add_right _ _) hj
    ext a c
    have h := congrArg (fun M => M a c) hRead
    by_cases e : a = c <;> simpa only [Option.map_none,Option.getD_none,Matrix.one_apply,e,if_true,if_false] using h

/-- A scheduled width alignment changes the word coordinate and both
register charts of a pad-transport identity together. -/
theorem targetWindowMatrixMove_transport {a b : ℕ} {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (W U : Matrix (NativeMeasuredWord b × J) I ℂ) (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (p : NativeMeasuredWord b × NativeMeasuredWord b) (phase : ZMod 2)
    (h : W * P = PauliBinary.sign phase • ((wordPadMatrix p ⊗ₖ Q) * U)) :
    targetWindowMatrixMove width source result W * P.submatrix source source =
      PauliBinary.sign phase •
        ((wordPadMatrix ((Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) width.symm)) p) ⊗ₖ
          Q.submatrix result result) * targetWindowMatrixMove width source result U) := by
  cases width
  exact nativePacketPadTransport_reindex source result W U P Q p phase h

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearFresh


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private theorem cvqcPrivate2_targetMember_involution (b o : Bool) : xor (xor b o) o = b := by
  cases b <;> cases o <;> rfl

/-- The private member order simply renames the existing auxiliary
coordinates of one target CCZ. -/
def targetCCZFreshAuxRoleEquiv (order : Fin 3 → Bool) : UseBankAux ≃ TargetCCZAuxPacket where
  toFun := targetCCZFreshAuxRole order
  invFun
    | .hadamard g r => .inl (g,r)
    | .gadget g ((b,t),r) => .inr (.inl (g,((xor b (order g),t),r)))
    | .lower g r => .inr (.inr (g,r))
  left_inv p := by
    rcases p with ⟨g,r⟩ | (⟨g,⟨⟨b,t⟩,r⟩⟩ | ⟨g,r⟩)
    · rfl
    · exact congrArg (fun c => (.inr (.inl (g,((c,t),r))) : UseBankAux)) (cvqcPrivate2_targetMember_involution b (order g))
    · rfl
  right_inv p := by
    cases p with
    | hadamard g r => rfl
    | gadget g p =>
      obtain ⟨⟨b,t⟩,r⟩ := p
      exact congrArg (fun c => TargetCCZAuxPacket.gadget g ((c,t),r)) (cvqcPrivate2_targetMember_involution b (order g))
    | lower g r => rfl

/-- The clear column of an original complete fresh auxiliary bank.
It retains both decorated members of each pair on their physical
packet addresses. -/
noncomputable def targetClearCCZAux {v : ℕ} (order : Fin 3 → Bool)
    (x : TargetCCZAuxPacket → Report v) : ℂ :=
  targetCCZPreparedAuxColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)
    (Sum.elim (fun _ => 0) (x ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm)

theorem targetClearCCZAux_mass (v : ℕ) (order : Fin 3 → Bool) :
    nativePlainMass (targetClearCCZAux (v := v) order) = 1 := by
  let : DecidableEq ((Fin 3 × GadgetEndpoint 2) ⊕ (Fin 3 × Fin 2)) := instDecidableEqSum
  let E := Equiv.arrowCongr (targetCCZFreshAuxRoleEquiv order).symm (Equiv.refl (Report v))
  let f (a : UseBankAux → Report v) :=
    ‖targetCCZPreparedAuxColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)
      (Sum.elim (fun _ => 0) a ∘ useBankPacketIndex.symm)‖^2
  change (∑ x : TargetCCZAuxPacket → Report v, f (E x)) = 1
  exact (E.sum_comp f).trans (targetCCZPreparedAux_weight (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) (fun _ => 0))

/-- The clean original six working input packets consist of the
verified magic triple and the data selected from the current live
register. The fresh resource factor also includes every auxiliary. -/
noncomputable def targetClearCCZFresh {v : ℕ} (order : Fin 3 → Bool)
    (x : TargetCCZGateFreshBasis v) : ℂ :=
  authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) x.1 * targetClearCCZAux order x.2

theorem targetClearCCZFresh_mass (v : ℕ) (order : Fin 3 → Bool) :
    nativePlainMass (targetClearCCZFresh (v := v) order) = 1 := by
  unfold nativePlainMass
  rw [Fintype.sum_prod_type]
  simp only [targetClearCCZFresh,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [authenticatedMagicColumn_weight,one_mul]
  exact targetClearCCZAux_mass v order

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalHadamardRows


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate3_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate3_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate3_HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- A moved read matrix exposes the same clear row in the corresponding
physical word coordinate and the next carried chart. -/
theorem targetWindowMatrixMove_row {a b : ℕ} {I J I' J' : Type}
    [Fintype I] [Fintype I'] (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (M : Matrix (NativeMeasuredWord b × J) I ℂ) (w : NativeMeasuredWord b) (ψ : I' → ℂ) :
    (fun j => (targetWindowMatrixMove width source result M *ᵥ ψ)
        (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,j)) =
      fun j => (M *ᵥ (ψ ∘ source.symm)) (w,result j) := by
  cases width
  unfold targetWindowMatrixMove
  rw [Matrix.submatrix_mulVec_equiv]
  rfl

/-- The clear row at the literal chronological Hadamard is exactly the
strict decoded native Bell row, with the unopened future and the
previously retired packet factors still in the reference. -/
theorem targetChronologicalHadamard_clearRow {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (choice : Fin (cvqcPrivate3_Last lam C) → Fin 3 → Bool)
    (i : Fin (cvqcPrivate3_Last lam C)) (wire : Fin (cvqcPrivate3_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ψ : Qubits (cvqcPrivate3_Width lam C) → TargetGateOutside v lam C R i → ℂ) (w : cvqcPrivate3_HWord v) :
    let k := targetReadGateStart lam C i.val
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let e₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let e₁ : B (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) := Equiv.cast (by
      change targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+1) = _
      rw [← targetChronologicalHadamardSucc i wire hGate]
      exact targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt)
    let input := e₀.trans (targetGateHadamardInput R i wire hGate)
    let result := e₁.trans (targetGateHadamardOutput R i wire hGate).symm
    let width : 1*(3*7^v+3*7^v) = targetReadPadWidth v lam C k :=
      congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm
    let zero : Pad (Positions v) := ⟨0,0⟩
    let localIn (s : LoadedHadamardBasis v (cvqcPrivate3_Width lam C) (TargetGateOutside v lam C R i)) :=
      encodeRegister v (cvqcPrivate3_Width lam C) (Equiv.refl _) (fun _ => zero) ψ s.2.1 s.2.2 *
        encryptedHadamardResource v (Equiv.refl _) zero zero s.1.1 s.1.2
    let U := targetChronologicalPrepare R hOut split tracks choice (some (π,b)) k
    (fun z => (U *ᵥ (localIn ∘ input)) (Equiv.cast (congrArg NativeMeasuredWord width) w,z)) =
      (fun z => targetHadamardDecodedPlainInput v (cvqcPrivate3_Width lam C) π wire (b.hadamard i) ψ (w,result z)) := by
  intro k B e₀ e₁ input result width zero localIn U
  let r := TargetChronologicalRead.hadamard i wire hGate
  rw [show U = r.prepare R hOut split tracks choice (some (π,b)) from
    targetChronologicalPrepare_on R hOut split tracks choice (some (π,b)) r]
  let Ref := TargetGateOutside v lam C R i
  let H := loadedHadamardPreparation v (cvqcPrivate3_Width lam C) wire Ref
  let frame := Function.update (fun _ : Fin (cvqcPrivate3_Width lam C) => (false,false)) wire (b.hadamard i)
  let F := packetBankPadMatrix (Equiv.refl (Positions v))
    (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ)
  let M := ((1 : Matrix (cvqcPrivate3_HWord v) (cvqcPrivate3_HWord v) ℂ) ⊗ₖ Fᴴ) * preparePhysicalBellRead v 1 π H
  change (fun z => (targetWindowMatrixMove width.symm input result M *ᵥ (localIn ∘ input))
      (Equiv.cast (congrArg NativeMeasuredWord width) w,z)) = _
  rw [targetWindowMatrixMove_row]
  have hInput : (localIn ∘ input) ∘ input.symm = localIn := by
    funext x
    change localIn (input (input.symm x)) = localIn x
    rw [input.apply_symm_apply]
  rw [hInput]
  funext z
  unfold targetHadamardDecodedPlainInput targetHadamardPauliPlainInput
  rw [Matrix.mulVec_mulVec]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalPads


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate4_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate4_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate4_TerminalStart (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate4_Last lam C)

/-- Read the actual member selected by the strict control bit and the
original private order at every CCZ gate. -/
def targetRefinedCCZMember {lam : ℕ} {C : TargetCircuit} (b : TargetPadRefinement lam C)
    (i : Fin (cvqcPrivate4_Last lam C)) : Fin 3 → Bool :=
  orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)

noncomputable def targetCCZChronologicalPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {b : TargetPadRefinement lam C} (hOut : C.outW.Nodup) (T : Matrix R R ℂ)
    (i : Fin (cvqcPrivate4_Last lam C)) (a d e : Fin (cvqcPrivate4_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e)
    (state : TargetGatePadState π split tracks b i) (j : ℕ) (hj : j ≤ 10) :
    Matrix (targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+j))
      (targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+j)) ℂ :=
  let op := ![a,d,e]
  let operand := targetCCZOperandEmbedding lam C i op h
  let selected := targetRefinedCCZMember b i
  let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
    (targetCompiledGatePadCut_ccz π split tracks b i op h)) (state.openFuture i).1
  let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ state.live) fresh
  let p := targetCCZOriginalUsePads tracks selected key
  let rest := targetGateFuturePad π split tracks b (i.val+1) _ (state.openFuture i).2 ⊗ₖ
    targetGatePastPad π T i state.past
  let inactive := (packetBankPadMatrix π (fun r : Fin 3 × GadgetMemberEndpoint 2 =>
      key (.inr (.gadget r.1 ((!(selected r.1),r.2.1),r.2.2))))).submatrix
    (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
  let outside := packetBankPadMatrix π (fun r : OutsideSelection operand => padComponents _ (state.live r.val))
  let chart := (Equiv.cast (targetChronologicalBasis_ccz (v := v) R hOut split tracks i a d e h j hj)).trans
    (targetCCZGateWindowEquiv (v := v) R i a d e h operand split tracks selected j)
  (targetCCZPauliPadAt split tracks π (b.ccz i) p (inactive ⊗ₖ (outside ⊗ₖ rest)) j).submatrix chart chart

noncomputable def targetTerminalChronologicalEquivAt {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j : ℕ) (hj : cvqcPrivate4_TerminalStart lam C ≤ j) :
    targetChronologicalBasis v lam C R hOut split tracks j ≃
      TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C hOut R) j :=
  let e := Nat.add_sub_of_le hj
  (Equiv.cast (congrArg (targetChronologicalBasis v lam C R hOut split tracks) e.symm)).trans
    ((targetChronologicalTerminalEquiv (v := v) (lam := lam) R hOut split tracks (j-cvqcPrivate4_TerminalStart lam C)).trans
      (Equiv.cast (congrArg (TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C hOut R)) e)))

/-- The surviving physical pad on the chronological terminal chart
keeps each work key and every previously retired key. -/
noncomputable def targetTerminalChronologicalPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {b : TargetPadRefinement lam C} (hOut : C.outW.Nodup) (T : Matrix R R ℂ)
    (state : TargetGatePadState π split tracks b (cvqcPrivate4_Last lam C)) (j : ℕ) (hj : cvqcPrivate4_TerminalStart lam C ≤ j) :
    Matrix (targetChronologicalBasis v lam C R hOut split tracks j)
      (targetChronologicalBasis v lam C R hOut split tracks j) ℂ :=
  let keys := padComponents (Positions v) ∘ state.live
  let outside := packetBankPadMatrix π (targetTerminalWorkKeys lam C hOut keys) ⊗ₖ
    targetGatePastPad π T (cvqcPrivate4_Last lam C) state.past
  let chart := targetTerminalChronologicalEquivAt R hOut split tracks j hj
  (targetTerminalDeletePad (lam := lam) π (keys ∘ targetOutputSelection lam C hOut) outside j).submatrix chart chart

private def cvqcPrivate4_targetGateBoundaryClock (lam : ℕ) (C : TargetCircuit) (k : ℕ) : Prop :=
  ∃ i, i ≤ cvqcPrivate4_Last lam C ∧ targetReadGateStart lam C i = k

private theorem cvqcPrivate4_targetGateBoundaryClock_cczInterior {lam : ℕ} {C : TargetCircuit}
    (i : Fin (cvqcPrivate4_Last lam C)) (a d e : Fin (cvqcPrivate4_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e)
    (j : ℕ) (h₀ : 0 < j) (h₁ : j < 10) :
    ¬cvqcPrivate4_targetGateBoundaryClock lam C (targetReadGateStart lam C i.val+j) := by
  rintro ⟨r,hr,hAt⟩
  have hNext := targetReadGateStart_succ lam C i
  rw [h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hNext
  rcases le_or_gt r i.val with hBefore | hAfter
  · have hb := targetReadGateStart_mono lam C hBefore
    omega
  · have hb : targetReadGateStart lam C (i.val+1) ≤ targetReadGateStart lam C r :=
      targetReadGateStart_mono lam C (Nat.succ_le_of_lt hAfter)
    omega

private noncomputable def TargetChronologicalRead.cvqcPrivate4_originalInternalPad {v lam : ℕ} {C : TargetCircuit}
    {R : Type} {k : ℕ} (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (r : TargetChronologicalRead lam C k) :
    Matrix (targetChronologicalBasis v lam C R hOut split tracks k)
      (targetChronologicalBasis v lam C R hOut split tracks k) ℂ := by
  cases r with
  | hadamard _ _ _ => exact 0
  | ccz i a d e s hGate =>
    exact targetCCZChronologicalPad hOut T i a d e hGate
      (targetGatePadStateAt π split tracks b p i i.isLt.le) s.val s.isLt.le
  | terminal _ => exact 0

/-- The actual original pad on each carried chronological register.
The tape is consumed by the original compiled pad cut at each
whole-gate boundary and by the native pad identities internally. -/
noncomputable def targetChronologicalPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (k : ℕ) :
    Matrix (targetChronologicalBasis v lam C R hOut split tracks k)
      (targetChronologicalBasis v lam C R hOut split tracks k) ℂ := by
  classical
  by_cases hk : cvqcPrivate4_targetGateBoundaryClock lam C k
  · let i := hk.choose
    have hi := hk.choose_spec.1
    have hClock := hk.choose_spec.2
    let e := (Equiv.cast (congrArg (targetChronologicalBasis v lam C R hOut split tracks) hClock.symm)).trans
      (Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i hi))
    exact ((targetGatePadStateAt π split tracks b p i hi).matrix T).submatrix e e
  by_cases hj : cvqcPrivate4_TerminalStart lam C ≤ k
  · exact targetTerminalChronologicalPad hOut T (targetGatePadStateAt π split tracks b p (cvqcPrivate4_Last lam C) le_rfl) k hj
  by_cases hActual : k < (targetReadRounds lam C).length
  · exact (targetChronologicalReadAt hActual).cvqcPrivate4_originalInternalPad hOut π split tracks b T p
  · exact 0

theorem targetChronologicalPad_gate {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (i : ℕ) (hi : i ≤ cvqcPrivate4_Last lam C) :
    let e := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i hi)
    targetChronologicalPad hOut π split tracks b T p (targetReadGateStart lam C i) =
      ((targetGatePadStateAt π split tracks b p i hi).matrix T).submatrix e e := by
  intro e
  have hk : cvqcPrivate4_targetGateBoundaryClock lam C (targetReadGateStart lam C i) := ⟨i,hi,rfl⟩
  rw [targetChronologicalPad,dif_pos hk]
  have hIndex : hk.choose = i :=
    targetReadGateStart_injOn hk.choose_spec.1 hi hk.choose_spec.2
  let f (j : ℕ) (hj : j ≤ cvqcPrivate4_Last lam C) (hClock : targetReadGateStart lam C j = targetReadGateStart lam C i) :=
    let e' := (Equiv.cast (congrArg (targetChronologicalBasis v lam C R hOut split tracks) hClock.symm)).trans
      (Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks j hj))
    ((targetGatePadStateAt π split tracks b p j hj).matrix T).submatrix e' e'
  change f hk.choose hk.choose_spec.1 hk.choose_spec.2 = _
  have hh (j : ℕ) (hj : j ≤ cvqcPrivate4_Last lam C) (hClock : targetReadGateStart lam C j = targetReadGateStart lam C i)
      (he : j = i) : f j hj hClock = ((targetGatePadStateAt π split tracks b p i hi).matrix T).submatrix e e := by
    subst j
    rfl
  exact hh hk.choose hk.choose_spec.1 hk.choose_spec.2 hIndex

theorem targetChronologicalPad_gateAt {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (i : ℕ) (hi : i ≤ cvqcPrivate4_Last lam C)
    (k : ℕ) (hc : targetReadGateStart lam C i = k) :
    let e : targetChronologicalBasis v lam C R hOut split tracks k ≃ TargetGateBoundaryBasis v lam C R i :=
      Equiv.cast (by rw [← hc,targetChronologicalBasis_boundary v lam C R hOut split tracks i hi])
    targetChronologicalPad hOut π split tracks b T p k =
      ((targetGatePadStateAt π split tracks b p i hi).matrix T).submatrix e e := by
  cases hc
  exact targetChronologicalPad_gate hOut π split tracks b T p i hi

theorem targetChronologicalPad_cczInterior {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b)
    (i : Fin (cvqcPrivate4_Last lam C)) (a d e : Fin (cvqcPrivate4_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e)
    (s : Fin 10) (hs : 0 < s.val) :
    targetChronologicalPad hOut π split tracks b T p (targetReadGateStart lam C i.val+s.val) =
      targetCCZChronologicalPad hOut T i a d e h (targetGatePadStateAt π split tracks b p i i.isLt.le) s.val s.isLt.le := by
  let k := targetReadGateStart lam C i.val+s.val
  have hBefore : k < cvqcPrivate4_TerminalStart lam C := by
    have hNext := targetReadGateStart_succ lam C i
    rw [h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hNext
    have hMono : targetReadGateStart lam C (i.val+1) ≤ cvqcPrivate4_TerminalStart lam C :=
      targetReadGateStart_mono lam C i.isLt
    have hLocal := s.isLt
    dsimp only [k]
    omega
  let r := TargetChronologicalRead.ccz i a d e s h
  have hActual : k < (targetReadRounds lam C).length := (List.getElem?_eq_some_iff.mp r.getElem).choose
  rw [targetChronologicalPad,dif_neg (cvqcPrivate4_targetGateBoundaryClock_cczInterior i a d e h s.val hs s.isLt),
    dif_neg (Nat.not_le_of_gt hBefore),dif_pos hActual,Subsingleton.elim (targetChronologicalReadAt hActual) r]
  rfl

theorem targetChronologicalPad_terminal {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (j : ℕ) (hj : cvqcPrivate4_TerminalStart lam C < j) :
    targetChronologicalPad hOut π split tracks b T p j =
      targetTerminalChronologicalPad hOut T (targetGatePadStateAt π split tracks b p (cvqcPrivate4_Last lam C) le_rfl) j hj.le := by
  have hNo : ¬cvqcPrivate4_targetGateBoundaryClock lam C j := by
    rintro ⟨i,hi,rfl⟩
    exact (Nat.not_lt_of_ge (targetReadGateStart_mono lam C hi)) hj
  rw [targetChronologicalPad,dif_neg hNo,dif_pos hj.le]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearFreshComponents


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TargetClearResourceComponents

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose PauliBinary
open scoped Classical

private abbrev cvqcPrivate5_Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tracks 0 10

theorem targetClearResourceTail_product (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (a : cvqcPrivate5_Tail v split tracks) :
    let byGate := targetCCZLoadedAuxByGate v split tracks a
    nativeUseClearResourceTail v split tracks b 0 10 a =
      (∏ g : Fin 4, nativeUseClearResource v split tracks b (.hadamard g) (byGate.1 g)) *
      ∏ g : Fin 3, nativeUseClearResource v split tracks b (.controlled g) (byGate.2 g) := by
  intro byGate
  obtain ⟨h₀,u₀,h₁,c₀,h₂,u₁,c₁,u₂,c₂,h₃,u₃⟩ := a
  cases u₀; cases u₁; cases u₂; cases u₃
  rw [Fin.prod_univ_four,Fin.prod_univ_three]
  have hH₀ : byGate.1 0 = h₀ := rfl
  have hH₁ : byGate.1 1 = h₁ := rfl
  have hH₂ : byGate.1 2 = h₂ := rfl
  have hH₃ : byGate.1 3 = h₃ := rfl
  have hC₀ : byGate.2 0 = c₀ := rfl
  have hC₁ : byGate.2 1 = c₁ := rfl
  have hC₂ : byGate.2 2 = c₂ := rfl
  rw [hH₀,hH₁,hH₂,hH₃,hC₀,hC₁,hC₂]
  simp only [nativeUseClearResourceTail]
  change nativeUseClearResource v split tracks b (.hadamard 0) h₀ * (1 *
    (nativeUseClearResource v split tracks b (.hadamard 1) h₁ *
    (nativeUseClearResource v split tracks b (.controlled 0) c₀ *
    (nativeUseClearResource v split tracks b (.hadamard 2) h₂ * (1 *
    (nativeUseClearResource v split tracks b (.controlled 1) c₁ * (1 *
    (nativeUseClearResource v split tracks b (.controlled 2) c₂ *
    (nativeUseClearResource v split tracks b (.hadamard 3) h₃ * 1))))))))) =
    (nativeUseClearResource v split tracks b (.hadamard 0) h₀ *
      nativeUseClearResource v split tracks b (.hadamard 1) h₁ *
      nativeUseClearResource v split tracks b (.hadamard 2) h₂ *
      nativeUseClearResource v split tracks b (.hadamard 3) h₃) *
      (nativeUseClearResource v split tracks b (.controlled 0) c₀ *
        nativeUseClearResource v split tracks b (.controlled 1) c₁ *
        nativeUseClearResource v split tracks b (.controlled 2) c₂)
  simp only [one_mul,mul_one]
  ac_rfl

theorem targetClearControlledResource_product (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (g : Fin 3)
    (a : (NativeUseGroup.controlled g).resources v split tracks) :
    let word := controlledResourceReindex split tracks a.1 a.2
    nativeUseClearResource v split tracks b (.controlled g) a =
      indexedCipherColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)
        (decoratedRoutedMember (useDecodedBit b.2.2 g) 0 1) (word ∘ Sum.inl) *
      ∏ s : Fin 2, cipherBasis v (Equiv.refl _) ⟨0,0⟩ false (word (.inr s)) := by
  intro word
  let π := Equiv.refl (Positions v)
  let zero : Pad (Positions v) := ⟨0,0⟩
  let c := useDecodedBit b.2.2 g
  change controlledResourceCipher split tracks π (fun _ => zero) (fun _ => zero) (fun _ => zero) c a.1 a.2 = _
  rw [controlledResourceCipher_selected_member]
  have hKey : controlledResourceReindex split tracks (packetData (fun _ => zero) (fun _ => zero) ∘ Subtype.val)
      (fun _ => zero) = fun _ => zero := by
    funext i
    unfold controlledResourceReindex
    rw [Function.comp_apply]
    rcases (controlledResourceEndpointEquiv split tracks).symm i with r | r
    · simp [packetData]
    · rfl
  rw [hKey,← indexedCipherColumn_decoratedRoutedMember c (0 : Fin 2) 1 (by decide)]
  congr 1
  have hz (x : Qubits 2) : (bitsEquiv 2).symm x = 0 ↔ x = fun _ => false := by
    constructor
    · intro h
      exact (bitsEquiv 2).symm.injective (h.trans rfl)
    · rintro rfl
      rfl
  unfold indexedCipherColumn cnotLowerTrack
  simp only [hz,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem selectTwoMemberProduct {A : Type*} (f : Bool → A → ℂ) (c : Bool) (yes no : A) (s : ℂ) :
    (∏ b : Bool, f b (if b = c then yes else no)) * s = (f c yes * s) * f (!c) no := by
  rw [Fintype.prod_bool]
  cases c <;> simp only [reduceCtorEq,if_true,if_false,Bool.not_false,Bool.not_true] <;> ac_rfl

theorem nativeLoadedAux_hadamard (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (x : cvqcPrivate5_Tail v split tracks × (Fin 3 → GadgetMemberEndpoint 2 → Report v))
    (bank : TargetCCZAuxPacket → Report v) :
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen order
    let E := targetCCZLoadedAuxEquiv v split tracks selected
    let active := targetCCZLoadedAuxByGate v split tracks x.1
    let A := Sum.elim (fun _ : Fin 6 => (0 : Report v)) (bank ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm
    let _ctrl (g : Fin 3) := controlledResourceReindex split tracks (active.2 g).1 (active.2 g).2
    E.symm x = bank →
    (∀ (g : Fin 4) (r : Fin 2), A (useBankPacketIndex (.inr (.inl (g,r)))) = ![(active.1 g).1,(active.1 g).2] r) := by
  intro chosen selected E active A ctrl hBank g r
  simp only [A,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,targetCCZFreshAuxRole]
  have h := targetCCZLoadedAuxEquiv_symm_hadamard v split tracks selected x g r
  change E.symm x (.hadamard g r) = ![(active.1 g).1,(active.1 g).2] r at h
  rwa [hBank] at h

theorem nativeLoadedAux_member (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (x : cvqcPrivate5_Tail v split tracks × (Fin 3 → GadgetMemberEndpoint 2 → Report v))
    (bank : TargetCCZAuxPacket → Report v) :
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen order
    let E := targetCCZLoadedAuxEquiv v split tracks selected
    let active := targetCCZLoadedAuxByGate v split tracks x.1
    let A := Sum.elim (fun _ : Fin 6 => (0 : Report v)) (bank ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm
    let ctrl (g : Fin 3) := controlledResourceReindex split tracks (active.2 g).1 (active.2 g).2
    E.symm x = bank →
    (∀ (g : Fin 3) (c : Bool), A ∘ useBankPacketIndex ∘ targetUseMemberPacket g c =
      if c = chosen g then ctrl g ∘ Sum.inl else x.2 g) := by
  intro chosen selected E active A ctrl hBank g c
  funext r
  simp only [A,Function.comp_apply,Equiv.symm_apply_apply,targetUseMemberPacket,Sum.elim_inr,targetCCZFreshAuxRole]
  have h := targetCCZLoadedAuxEquiv_symm_gadget v split tracks selected x g (xor c (order g)) r
  change E.symm x (.gadget g ((xor c (order g),r.1),r.2)) =
    if xor c (order g) = selected g then ctrl g (.inl r) else x.2 g r at h
  rw [hBank] at h
  rw [h]
  by_cases h : c = chosen g
  · simp only [h,selected,orderedNativeUseMembers,if_true]
    rfl
  · have h' : xor c (order g) ≠ selected g := by
      intro he
      apply h
      have hTwice (u o : Bool) : xor (xor u o) o = u := by cases u <;> cases o <;> rfl
      have he' := congrArg (fun u => xor u (order g)) he
      change xor (xor c (order g)) (order g) = xor (xor (chosen g) (order g)) (order g) at he'
      rwa [hTwice,hTwice] at he'
    simp only [if_neg h',if_neg h]

theorem nativeLoadedAux_lower (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (x : cvqcPrivate5_Tail v split tracks × (Fin 3 → GadgetMemberEndpoint 2 → Report v))
    (bank : TargetCCZAuxPacket → Report v) :
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen order
    let E := targetCCZLoadedAuxEquiv v split tracks selected
    let active := targetCCZLoadedAuxByGate v split tracks x.1
    let A := Sum.elim (fun _ : Fin 6 => (0 : Report v)) (bank ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm
    let ctrl (g : Fin 3) := controlledResourceReindex split tracks (active.2 g).1 (active.2 g).2
    E.symm x = bank →
    (∀ (g : Fin 3) (r : Fin 2), A (useBankPacketIndex (targetUseLowerPacket g r)) = ctrl g (.inr r)) := by
  intro chosen selected E active A ctrl hBank g r
  simp only [A,Function.comp_apply,Equiv.symm_apply_apply,targetUseLowerPacket,Sum.elim_inr,targetCCZFreshAuxRole]
  have h := targetCCZLoadedAuxEquiv_symm_lower v split tracks selected x g r
  change E.symm x (.lower g r) = ctrl g (.inr r) at h
  rwa [hBank] at h

theorem targetClearCCZAux_compactProduct (v : ℕ) (order : Fin 3 → Bool)
    (bank : TargetCCZAuxPacket → Report v) (h : Fin 4 → BellRecord v)
    (m : Fin 3 → Bool → GadgetMemberEndpoint 2 → Report v) (z : Fin 3 → Fin 2 → Report v)
    (hH : ∀ (g : Fin 4) (r : Fin 2), bank (.hadamard g r) = ![(h g).1,(h g).2] r)
    (hM : ∀ (g : Fin 3) (c : Bool) (x : GadgetMemberEndpoint 2),
      bank (.gadget g ((xor c (order g),x.1),x.2)) = m g c x)
    (hZ : ∀ (g : Fin 3) (s : Fin 2), bank (.lower g s) = z g s) :
    let π := Equiv.refl (Positions v)
    let p : Pad (Positions v) := ⟨0,0⟩
    targetClearCCZAux order bank =
      (∏ g : Fin 4, encryptedHadamardResource v π p p (h g).1 (h g).2) *
        ∏ g : Fin 3, (∏ c : Bool, indexedCipherColumn π (fun _ => p) (decoratedRoutedMember c 0 1) (m g c)) *
          ∏ s : Fin 2, cipherBasis v π p false (z g s) := by
  intro π p
  unfold targetClearCCZAux targetCCZPreparedAuxColumn
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,targetCCZFreshAuxRole,targetUseLowerPacket]
  have hWord (g : Fin 3) (c : Bool) :
      (Sum.elim (fun _ => 0) (bank ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm) ∘
        useBankPacketIndex ∘ targetUseMemberPacket g c = m g c := by
    funext x
    simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,targetUseMemberPacket,targetCCZFreshAuxRole,hM]
  simp only [hH,hWord,hZ,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

theorem targetLoadedAux_mulProducts (a p q : ℂ) (f g h : Fin 3 → ℂ)
    (hp : p = a * ∏ j, g j) (hq : q = ∏ j, h j) (hf : ∀ j, f j = g j * h j) :
    a * (∏ j, f j) = p * q := by
  rw [hp,hq,Finset.prod_congr rfl (fun j _ => hf j),Finset.prod_mul_distrib,mul_assoc]

end QSampVerif.TargetClearResourceComponents

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearGateState


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation
open scoped Classical Matrix

private abbrev cvqcPrivate6_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate6_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The full freshly opened clear packet column is determined by the
actual compiled gate and its original member order. -/
noncomputable def targetClearGateFreshAt (v : ℕ) {n : ℕ} (order : Fin 3 → Bool) :
    (g : Option (RealInstr n)) → targetGateFreshBasisAt v g → ℂ
  | some (.h _), x => encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2
  | some (.ccz _ _ _), x => targetClearCCZFresh order x
  | none, _ => 1

noncomputable def targetClearGateFresh (v lam : ℕ) (C : TargetCircuit) (orders : ℕ → Fin 3 → Bool) (i : ℕ) :
    targetGateFreshBasis v lam C i → ℂ :=
  targetClearGateFreshAt v (orders i) (compiledTargetWord lam C)[i]?

private theorem cvqcPrivate6_targetClearGateFreshAt_cast {v n : ℕ} (order : Fin 3 → Bool) {g g' : Option (RealInstr n)}
    (h : g = g') (x : targetGateFreshBasisAt v g) :
    targetClearGateFreshAt v order g x =
      targetClearGateFreshAt v order g' (cast (congrArg (targetGateFreshBasisAt v) h) x) := by
  cases h
  rfl

theorem targetClearGateFresh_hadamard {v lam : ℕ} {C : TargetCircuit} (orders : ℕ → Fin 3 → Bool)
    (i : Fin (cvqcPrivate6_Last lam C)) (wire : Fin (cvqcPrivate6_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (x : targetGateFreshBasis v lam C i) :
    let p := cast (targetGateFresh_hadamard v i wire hGate) x
    targetClearGateFresh v lam C orders i x =
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ p.1 p.2 := by
  have hAt : (compiledTargetWord lam C)[i.val]? = some (.h wire) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some hGate)
  exact cvqcPrivate6_targetClearGateFreshAt_cast (orders i) hAt x

theorem targetClearGateFresh_ccz {v lam : ℕ} {C : TargetCircuit} (orders : ℕ → Fin 3 → Bool)
    (i : Fin (cvqcPrivate6_Last lam C)) (a d e : Fin (cvqcPrivate6_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (x : targetGateFreshBasis v lam C i) :
    targetClearGateFresh v lam C orders i x =
      targetClearCCZFresh (orders i) (cast (targetGateFresh_ccz v i a d e hGate) x) := by
  have hAt : (compiledTargetWord lam C)[i.val]? = some (.ccz a d e) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some hGate)
  exact cvqcPrivate6_targetClearGateFreshAt_cast (orders i) hAt x

/-- All unopened clear preparations, in the order of the original
compiled schedule. Each gate consumes precisely one head factor. -/
noncomputable def targetClearGateFuture (v lam : ℕ) (C : TargetCircuit) (orders : ℕ → Fin 3 → Bool) :
    (i h : ℕ) → targetGateFutureBasis v lam C i h → ℂ
  | _,0,_ => 1
  | i,h+1,x => targetClearGateFresh v lam C orders i x.1 * targetClearGateFuture v lam C orders (i+1) h x.2

private theorem cvqcPrivate6_targetClearGateFuture_cast {v lam : ℕ} {C : TargetCircuit} (orders : ℕ → Fin 3 → Bool)
    (i : ℕ) {h h' : ℕ} (e : h = h') (x : targetGateFutureBasis v lam C i h) :
    targetClearGateFuture v lam C orders i h x = targetClearGateFuture v lam C orders i h'
      (cast (congrArg (targetGateFutureBasis v lam C i) e) x) := by
  cases e
  rfl

/-- The carried clear boundary holds the compiled live column, all
remaining fresh resources, and the same previously retired amplitude. -/
noncomputable def targetClearGateState (v lam : ℕ) (C : TargetCircuit) {R : Type}
    (orders : ℕ → Fin 3 → Bool) (i : ℕ) (ξ : targetGatePastBasis v lam C R i → ℂ)
    (x : TargetGateBoundaryBasis v lam C R i) : ℂ :=
  encodeRegister v (cvqcPrivate6_Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun c (_ : Unit) => targetLogicalStateAt lam C i c) x.1 () *
    (targetClearGateFuture v lam C orders i (cvqcPrivate6_Last lam C-i) x.2.1 * ξ x.2.2)

/-- The original gate-input chart opens its own fresh column and keeps
all subsequent original columns and retired registers in the reference. -/
theorem targetClearGateState_open {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (orders : ℕ → Fin 3 → Bool) (i : Fin (cvqcPrivate6_Last lam C)) (ξ : targetGatePastBasis v lam C R i → ℂ)
    (x : TargetGateBoundaryBasis v lam C R i) :
    let z := targetGateBoundaryOpen R i x
    targetClearGateState v lam C orders i ξ x =
      encodeRegister v (cvqcPrivate6_Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
        (fun c r => targetLogicalStateAt lam C i c *
          (targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate6_Last lam C-(i.val+1)) r.1 * ξ r.2)) z.1 z.2.2 *
      targetClearGateFresh v lam C orders i z.2.1 := by
  intro z
  let changeLen := targetGateRemaining_succ i
  have hFuture := cvqcPrivate6_targetClearGateFuture_cast orders i changeLen x.2.1
  change targetClearGateFuture v lam C orders i (cvqcPrivate6_Last lam C-i.val) x.2.1 =
    targetClearGateFresh v lam C orders i z.2.1 *
      targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate6_Last lam C-(i.val+1)) z.2.2.1 at hFuture
  let f (r : TargetGateOutside v lam C R i) :=
    targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate6_Last lam C-(i.val+1)) r.1 * ξ r.2
  have hEnc := encodeRegister_mulRef v (cvqcPrivate6_Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun c (_ : Unit) => targetLogicalStateAt lam C i c) (fun _ : TargetGateOutside v lam C R i => ()) f z.1 z.2.2
  have hMove : (fun c r => targetLogicalStateAt lam C i c * f r) =
      fun c r => f r * targetLogicalStateAt lam C i c := by funext c r; exact mul_comm _ _
  unfold targetClearGateState
  rw [hFuture]
  change _ = encodeRegister v (cvqcPrivate6_Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun c r => targetLogicalStateAt lam C i c * f r) z.1 z.2.2 * targetClearGateFresh v lam C orders i z.2.1
  rw [hMove,hEnc]
  change _ = (f z.2.2 * encodeRegister v (cvqcPrivate6_Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun c (_ : Unit) => targetLogicalStateAt lam C i c) x.1 ()) * targetClearGateFresh v lam C orders i z.2.1
  change _ = (targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate6_Last lam C-(i.val+1)) z.2.2.1 * ξ x.2.2) * _ * _
  ac_rfl

private theorem cvqcPrivate6_nativePlainMass_product {A B : Type*} [Fintype A] [Fintype B] (u : A → ℂ) (w : B → ℂ) :
    nativePlainMass (fun s : A × B => u s.1 * w s.2) = nativePlainMass u * nativePlainMass w := by
  unfold nativePlainMass
  rw [Fintype.sum_prod_type]
  simp only [norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]

private theorem cvqcPrivate6_targetClearHadamard_mass (v : ℕ) :
    nativePlainMass (fun r : BellRecord v => encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ r.1 r.2) = 1 := by
  have hRead (a : Report v) : rawZIndex (Equiv.refl (Positions v)) ⟨0,0⟩ a = a := by
    funext j
    simp [rawZIndex]
  have hZero (r : BellRecord v) : encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ r.1 r.2 =
      hadamardOutputResource v (Equiv.refl _) ⟨0,0⟩ r.1 r.2 := by
    rw [encryptedHadamardResource_outputOnly,hRead]
    simp only [zero_dotProduct,PauliBinary.sign_zero,one_mul]
  unfold nativePlainMass
  simp only [hZero,hadamardOutputResource_weight]

theorem targetClearGateFresh_mass (v lam : ℕ) (C : TargetCircuit) (orders : ℕ → Fin 3 → Bool) (i : ℕ) :
    nativePlainMass (targetClearGateFresh v lam C orders i) = 1 := by
  cases hAt : (compiledTargetWord lam C)[i]? with
  | none =>
    let hEq : targetGateFreshBasis v lam C i = Unit := by rw [targetGateFreshBasis,hAt]; rfl
    let E := Equiv.cast hEq
    have h : targetClearGateFresh v lam C orders i = (fun _ : Unit => (1 : ℂ)) ∘ E :=
      funext fun x => cvqcPrivate6_targetClearGateFreshAt_cast (orders i) hAt x
    rw [h]
    exact (E.sum_comp (fun _ => ‖(1 : ℂ)‖^2)).trans (by simp)
  | some gate =>
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hAt
    let j : Fin (cvqcPrivate6_Last lam C) := ⟨i,hi⟩
    cases gate with
    | h wire =>
      let E := Equiv.cast (targetGateFresh_hadamard v j wire he)
      let u (r : BellRecord v) := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ r.1 r.2
      have h : targetClearGateFresh v lam C orders i = u ∘ E :=
        funext (targetClearGateFresh_hadamard orders j wire he)
      rw [h]
      exact (E.sum_comp (fun r => ‖u r‖^2)).trans (cvqcPrivate6_targetClearHadamard_mass v)
    | ccz a d e =>
      let E := Equiv.cast (targetGateFresh_ccz v j a d e he)
      let u := targetClearCCZFresh (v := v) (orders i)
      have h : targetClearGateFresh v lam C orders i = u ∘ E :=
        funext (targetClearGateFresh_ccz orders j a d e he)
      rw [h]
      exact (E.sum_comp (fun r => ‖u r‖^2)).trans (targetClearCCZFresh_mass v (orders i))

theorem targetClearGateFuture_mass (v lam : ℕ) (C : TargetCircuit) (orders : ℕ → Fin 3 → Bool) (i h : ℕ) :
    nativePlainMass (targetClearGateFuture v lam C orders i h) = 1 := by
  induction h generalizing i with
  | zero =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | succ h ih =>
    change nativePlainMass (fun x : targetGateFreshBasis v lam C i × targetGateFutureBasis v lam C (i+1) h =>
      targetClearGateFresh v lam C orders i x.1 * targetClearGateFuture v lam C orders (i+1) h x.2) = 1
    rw [cvqcPrivate6_nativePlainMass_product,targetClearGateFresh_mass,ih,one_mul]

/-- Loading the original unopened normalized resources and compiled
register preserves the incoming retained clear mass. -/
theorem targetClearGateState_mass {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (orders : ℕ → Fin 3 → Bool) (i : ℕ) (ξ : targetGatePastBasis v lam C R i → ℂ) :
    nativePlainMass (targetClearGateState v lam C orders i ξ) = nativePlainMass ξ := by
  let ψ (c : Qubits (cvqcPrivate6_Width lam C)) (_ : Unit) := targetLogicalStateAt lam C i c
  let enc (s : RegisterBasis v (cvqcPrivate6_Width lam C)) := encodeRegister v (cvqcPrivate6_Width lam C) (Equiv.refl _)
    (fun _ => ⟨0,0⟩) ψ s ()
  have hEnc : nativePlainMass enc = 1 :=
    (encodeRegister_total_weight v (cvqcPrivate6_Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ ()).trans
      (targetLogicalStateAt_weight lam C i)
  let future := targetClearGateFuture v lam C orders i (cvqcPrivate6_Last lam C-i)
  let history (x : targetGateFutureBasis v lam C i (cvqcPrivate6_Last lam C-i) × targetGatePastBasis v lam C R i) :=
    future x.1 * ξ x.2
  change nativePlainMass (fun t : RegisterBasis v (cvqcPrivate6_Width lam C) × _ => enc t.1 * history t.2) = _
  have hHistory : nativePlainMass history = nativePlainMass future * nativePlainMass ξ := cvqcPrivate6_nativePlainMass_product future ξ
  rw [cvqcPrivate6_nativePlainMass_product,hHistory,hEnc,show nativePlainMass future = 1 from targetClearGateFuture_mass v lam C orders i _,one_mul,one_mul]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalCCZBoundary


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate7_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate7_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

theorem targetChronologicalCCZSucc {lam : ℕ} {C : TargetCircuit} (i : Fin (cvqcPrivate7_Last lam C))
    (a d e : Fin (cvqcPrivate7_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e) :
    targetReadGateStart lam C (i.val+1) = targetReadGateStart lam C i.val+10 := by
  have he := targetReadGateStart_succ lam C i
  rwa [h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at he

theorem targetCCZChronologicalPad_zero {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b)
    (i : Fin (cvqcPrivate7_Last lam C)) (a d e : Fin (cvqcPrivate7_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e) :
    let state := targetGatePadStateAt π split tracks b p i i.isLt.le
    targetCCZChronologicalPad hOut T i a d e h state 0 (by decide) =
      targetChronologicalPad hOut π split tracks b T p (targetReadGateStart lam C i.val) := by
  intro state
  let op := ![a,d,e]
  let operand := targetCCZOperandEmbedding lam C i op h
  let selected := targetRefinedCCZMember b i
  let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
    (targetCompiledGatePadCut_ccz π split tracks b i op h)) (state.openFuture i).1
  let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ state.live) fresh
  let aux := targetCCZOriginalUsePads tracks selected key
  let ref := targetGateFuturePad π split tracks b (i.val+1) _ (state.openFuture i).2 ⊗ₖ
    targetGatePastPad π T i state.past
  let inactive := (packetBankPadMatrix π (fun r : Fin 3 × GadgetMemberEndpoint 2 =>
      key (.inr (.gadget r.1 ((!(selected r.1),r.2.1),r.2.2))))).submatrix
    (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
  let outside := packetBankPadMatrix π (fun r : OutsideSelection operand => padComponents _ (state.live r.val))
  let E := targetGateCCZInput (v := v) R i a d e h operand split tracks selected
  let localPad := nativeUseBoundaryPadMatrix v split tracks π aux (b.ccz i) 0 (inactive ⊗ₖ (outside ⊗ₖ ref))
  have hPad : (state.matrix T).submatrix E.symm E.symm = localPad :=
    targetGateCCZInput_pad π split tracks b i op h T state.live state.future state.past
  let chart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
  rw [targetChronologicalPad_gate hOut π split tracks b T p i i.isLt.le]
  change localPad.submatrix (chart.trans E) (chart.trans E) = (state.matrix T).submatrix chart chart
  rw [← hPad]
  ext x y
  change state.matrix T (E.symm (E (chart x))) (E.symm (E (chart y))) = state.matrix T (chart x) (chart y)
  rw [E.symm_apply_apply,E.symm_apply_apply]

theorem targetCCZChronologicalPad_ten {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b)
    (i : Fin (cvqcPrivate7_Last lam C)) (a d e : Fin (cvqcPrivate7_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e) :
    let state := targetGatePadStateAt π split tracks b p i i.isLt.le
    targetCCZChronologicalPad hOut T i a d e h state 10 le_rfl =
      targetChronologicalPad hOut π split tracks b T p (targetReadGateStart lam C i.val+10) := by
  intro state
  let st := state.advance i
  let op := ![a,d,e]
  let operand := targetCCZOperandEmbedding lam C i op h
  let selected := targetRefinedCCZMember b i
  let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
    (targetCompiledGatePadCut_ccz π split tracks b i op h)) (state.openFuture i).1
  let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ state.live) fresh
  let aux := targetCCZOriginalUsePads tracks selected key
  let ref := targetGateFuturePad π split tracks b (i.val+1) _ (state.openFuture i).2 ⊗ₖ
    targetGatePastPad π T i state.past
  let inactiveKeys (r : Fin 3 × GadgetMemberEndpoint 2) := key (.inr (.gadget r.1 ((!(selected r.1),r.2.1),r.2.2)))
  let inactive := (packetBankPadMatrix π inactiveKeys).submatrix (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
  let outsideKeys := fun r : OutsideSelection operand => padComponents _ (state.live r.val)
  let outside := packetBankPadMatrix π outsideKeys
  let Ref := inactive ⊗ₖ (outside ⊗ₖ ref)
  let localTape := targetCCZLocalPadTableEquiv split tracks π (b.ccz i) aux
  let localPad := nativeUseBoundaryPadMatrix v split tracks π aux (b.ccz i) 10 Ref
  let hRetired : targetReadRetiredPads v lam C i =
      (UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v) := by
    have hTag : (compiledTargetWord lam C)[i.val]? = some (.ccz a d e) :=
      (List.getElem?_eq_getElem i.isLt).trans (congrArg some h)
    rw [targetReadRetiredPads,hTag]
  let retired := cast hRetired st.past.1
  let next := (targetCCZCompletePadCut operand split tracks π (b.order i) (b.ccz i)).reindex (state.live,fresh)
  let cutEq := targetCompiledGatePadCut_ccz π split tracks b i op h
  have hCut : ((state.cut i).1,cast (congrArg TargetGatePadCut.Spent cutEq) (state.cut i).2) = next :=
    targetGatePadCut_reindex_cast cutEq state.live (state.openFuture i).1
  have hTape := targetCCZSelectedGateKeys_cut operand split tracks π (b.order i) (b.ccz i) state.live fresh
  have hLive : st.live = (padComponents _).symm ∘
      (selectedRegister operand (Pad (Positions v))).symm (padComponents _ ∘ localTape.1,outsideKeys) :=
    (Prod.mk.inj hCut).1.trans hTape.1
  have hRet : retired = (localTape.2.2,next.2.2) := by
    unfold retired
    have hRet := targetCompiledGateSpentReadEquiv_ccz_retired π split tracks b i a d e h (state.cut i).2 hRetired
    dsimp only at hRet
    rw [(Prod.mk.inj hCut).2] at hRet
    change cast hRetired st.past.1 = (next.2.1.2,next.2.2) at hRet
    have hSpent : next.2.1 = localTape.2 := hTape.2.1
    rw [hRet,hSpent]
  have hInactive : (fun r : Fin 3 × GadgetMemberEndpoint 2 => padComponents _ (retired.2 r.1 r.2)) = inactiveKeys := by
    funext r
    rw [hRet]
    have hn : next.2.2 = fun g (u : GadgetMemberEndpoint 2) => fresh.2 (.gadget g ((!(selected g),u.1),u.2)) :=
      hTape.2.2
    rw [hn]
    rfl
  let E := targetGateCCZOutput (v := v) R i a d e h operand split tracks
  have hPad : (st.matrix T).submatrix E E = localPad := by
    have he := targetGateCCZOutput_pad π split tracks b i a d e h operand T localTape.1 outsideKeys
      st.future st.past.1 state.past
    change (targetGateBoundaryPad π split tracks b (i.val+1) T
      ((padComponents _).symm ∘ (selectedRegister operand (Pad (Positions v))).symm
        (padComponents _ ∘ localTape.1,outsideKeys)) st.future (st.past.1,state.past)).submatrix E E =
      targetCCZLocalFinalPad split tracks π localTape.1 retired.1
        (((packetBankPadMatrix π (fun r : Fin 3 × GadgetMemberEndpoint 2 => padComponents _ (retired.2 r.1 r.2))).submatrix
          (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm) ⊗ₖ (outside ⊗ₖ ref)) at he
    rw [← hLive,hInactive] at he
    have hLower : retired.1 = localTape.2.2 := congrArg Prod.fst hRet
    rw [hLower] at he
    exact he.trans (targetCCZLocalOriginalPad_final split tracks π (b.ccz i) aux Ref).symm
  let k := targetReadGateStart lam C i.val+10
  let hClock : targetReadGateStart lam C (i.val+1) = k := targetChronologicalCCZSucc i a d e h
  let chart : targetChronologicalBasis v lam C R hOut split tracks k ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
    Equiv.cast (by rw [← hClock,targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt])
  rw [targetChronologicalPad_gateAt hOut π split tracks b T p (i.val+1) i.isLt k hClock]
  change localPad.submatrix (chart.trans E.symm) (chart.trans E.symm) = (st.matrix T).submatrix chart chart
  rw [← hPad]
  ext x y
  change st.matrix T (E (E.symm (chart x))) (E (E.symm (chart y))) = st.matrix T (chart x) (chart y)
  rw [E.apply_symm_apply,E.apply_symm_apply]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalCCZRows


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate8_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate8_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate8_LocalWord (v : ℕ) (s : Fin 10) := NativeMeasuredWord ((nativeUseLayerGroup s).width v)

section

variable {v lam : ℕ} {C : TargetCircuit} (R : Type) (hOut : C.outW.Nodup)
  (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
  (selected : Fin (cvqcPrivate8_Last lam C) → Fin 3 → Bool) (i : Fin (cvqcPrivate8_Last lam C)) (a d e : Fin (cvqcPrivate8_Width lam C))
  (h : (compiledTargetWord lam C)[i] = .ccz a d e)

private abbrev cvqcPrivate8_Operand : Fin 3 ↪ Fin (cvqcPrivate8_Width lam C) := targetCCZOperandEmbedding lam C i ![a,d,e] h
private abbrev cvqcPrivate8_Ref := TargetCCZGateOutside v lam C R i (cvqcPrivate8_Operand i a d e h)
private abbrev cvqcPrivate8_B := targetChronologicalBasis v lam C R hOut split tracks
private abbrev cvqcPrivate8_Clock (s : ℕ) := targetReadGateStart lam C i.val+s

/-- Use the exact selected CCZ register at any finite cut of its
original ten-read chronological window. -/
noncomputable def targetCCZChronologicalClearBasis (s : Fin 11) :
    cvqcPrivate8_B (v := v) (lam := lam) R hOut split tracks (cvqcPrivate8_Clock i s.val) ≃ NativeUseRegister v split tracks s (cvqcPrivate8_Ref (v := v) R i a d e h) :=
  (Equiv.cast (targetChronologicalBasis_ccz (v := v) R hOut split tracks i a d e h s.val
      (Nat.le_of_lt_succ s.isLt))).trans
    ((targetCCZGateWindowEquiv (v := v) R i a d e h (cvqcPrivate8_Operand i a d e h) split tracks (selected i) s.val).trans
      (targetCCZPauliFiniteBasis v split tracks (cvqcPrivate8_Ref (v := v) R i a d e h) s))

include a d e h in
private theorem cvqcPrivate8_targetCCZChronologicalWidth (s : Fin 10) :
    targetReadPadWidth v lam C (cvqcPrivate8_Clock i s.val) = (nativeUseLayerGroup s).width v :=
  congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e s h)

variable [Fintype R]

/-- The physical column of each chronological clear read agrees with
the corresponding native CCZ preparation, including its exact decoded
frame and retained lower and unopened packet coordinates. -/
theorem targetChronologicalCCZ_clearRow (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (s : Fin 10) (w : cvqcPrivate8_LocalWord v s)
    (ψ : NativeUseRegister v split tracks s.castSucc (cvqcPrivate8_Ref (v := v) R i a d e h) → ℂ) :
    let V := cvqcPrivate8_Ref (v := v) R i a d e h
    letI : Fintype V := targetCCZGateOutsideFintype v R i (cvqcPrivate8_Operand i a d e h)
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e h
    let U := targetChronologicalPrepare (v := v) R hOut split tracks selected (some (π,b))
    let width := cvqcPrivate8_targetCCZChronologicalWidth (v := v) i a d e h s
    (fun z : cvqcPrivate8_B (v := v) (lam := lam) R hOut split tracks (cvqcPrivate8_Clock i s.succ.val) =>
      (U (cvqcPrivate8_Clock i s.val) *ᵥ (ψ ∘ E s.castSucc)) (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,z)) =
      (fun z => (nativeUsePlacedDecodedPrepare (Ref := V) v split tracks π s (b.ccz i) *ᵥ ψ) (w,E s.succ z)) := by
  intro V E U width
  let : Fintype V := targetCCZGateOutsideFintype v R i (cvqcPrivate8_Operand i a d e h)
  let r := TargetChronologicalRead.ccz i a d e s h
  rw [show U (cvqcPrivate8_Clock i s.val) = r.prepare R hOut split tracks selected (some (π,b)) from
    targetChronologicalPrepare_on R hOut split tracks selected (some (π,b)) r]
  let W := nativeUsePlacedDecodedPrepare (Ref := V) v split tracks π s (b.ccz i)
  have hChart : r.prepare R hOut split tracks selected (some (π,b)) =
      targetWindowMatrixMove width (E s.castSucc) (E s.succ) W := by
    simp only [r,TargetChronologicalRead.prepare]
    unfold targetCCZPauliClearAt
    rw [dif_pos s.isLt]
    rfl
  rw [hChart,targetWindowMatrixMove_row]
  have hi : (ψ ∘ E s.castSucc) ∘ (E s.castSucc).symm = ψ := by
    funext z
    exact congrArg ψ ((E s.castSucc).apply_symm_apply z)
  funext z
  exact congrArg (fun f => (W *ᵥ f) (w,E s.succ z)) hi

/-- The clear row trajectory on the absolute native schedule of a
single original CCZ gate. Both original word labels are retained. -/
noncomputable def targetChronologicalCCZClearTrajectory (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (q : ∀ s : Fin 10, cvqcPrivate8_LocalWord v s × cvqcPrivate8_LocalWord v s) (y : ∀ s : Fin 10, cvqcPrivate8_LocalWord v s)
    (ψ : cvqcPrivate8_B (v := v) (lam := lam) R hOut split tracks (cvqcPrivate8_Clock i 0) → ℂ) :
    (s : Fin 11) → cvqcPrivate8_B (v := v) (lam := lam) R hOut split tracks (cvqcPrivate8_Clock i s.val) → ℂ :=
  let U := targetChronologicalPrepare (v := v) R hOut split tracks selected (some (π,b))
  Fin.induction (motive := fun s => cvqcPrivate8_B (v := v) (lam := lam) R hOut split tracks (cvqcPrivate8_Clock i s.val) → ℂ) ψ (fun s u z =>
    let width := cvqcPrivate8_targetCCZChronologicalWidth (v := v) i a d e h s
    (U (cvqcPrivate8_Clock i s.val) *ᵥ u)
      (Equiv.cast (congrArg NativeMeasuredWord width.symm) (y s+(q s).1),z))

/-- The literal whole CCZ clear trajectory is the checked native
ten-read trajectory on the same original absolute clock. -/
theorem targetChronologicalCCZClearTrajectory_eq (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (q : ∀ s : Fin 10, cvqcPrivate8_LocalWord v s × cvqcPrivate8_LocalWord v s) (y : ∀ s : Fin 10, cvqcPrivate8_LocalWord v s)
    (ψ : Qubits 6 → cvqcPrivate8_Ref (v := v) R i a d e h → ℂ) (s : Fin 11) :
    let V := cvqcPrivate8_Ref (v := v) R i a d e h
    letI : Fintype V := targetCCZGateOutsideFintype v R i (cvqcPrivate8_Operand i a d e h)
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e h
    targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e h π b q y
      (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) s =
      targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y s ∘ E s := by
  intro V E
  let : Fintype V := targetCCZGateOutsideFintype v R i (cvqcPrivate8_Operand i a d e h)
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    unfold targetChronologicalCCZClearTrajectory targetCCZPauliPlainTrajectory
    rw [Fin.induction_succ,Fin.induction_succ]
    change (fun z => (targetChronologicalPrepare (v := v) R hOut split tracks selected (some (π,b)) (cvqcPrivate8_Clock i s.val) *ᵥ
        targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e h π b q y
          (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) s.castSucc)
        (Equiv.cast (congrArg NativeMeasuredWord (cvqcPrivate8_targetCCZChronologicalWidth (v := v) i a d e h s).symm) (y s+(q s).1),z)) = _
    rw [ih]
    let localState := targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y s.castSucc
    have hRow := targetChronologicalCCZ_clearRow R hOut split tracks selected i a d e h π b s (y s+(q s).1) localState
    refine hRow.trans ?_
    funext z
    change (nativeUsePlacedDecodedPrepare v split tracks π s (b.ccz i) *ᵥ localState) (y s+(q s).1,E s.succ z) =
      (@measuredWordSlice _ (NativeUseRegister v split tracks s.succ V) instDecidableEqProd (y s+(q s).1) *ᵥ
        (nativeUsePlacedDecodedPrepare v split tracks π s (b.ccz i) *ᵥ localState)) (E s.succ z)
    exact (@nativeMeasuredWordSlice_mulVec _ (NativeUseRegister v split tracks s.succ V)
      _ instDecidableEqProd _ _ _).symm

/-- A trap hit on the first high-weight read of the original CCZ gate
annihilates its compatible clear vector on the full carried register. -/
theorem targetChronologicalCCZClearTrajectory_firstTrapZero (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (q : ∀ s : Fin 10, cvqcPrivate8_LocalWord v s × cvqcPrivate8_LocalWord v s) (y : ∀ s : Fin 10, cvqcPrivate8_LocalWord v s)
    (ψ : Qubits 6 → cvqcPrivate8_Ref (v := v) R i a d e h → ℂ)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π (b.ccz i) (nativeUseLayerGroup s))
    (j : Fin 10) (hLow : ∀ s : Fin 10, s < j → nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s))
    (hTrap : ¬nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup j) (q j)) (t : Fin 11) (ht : j.val < t.val) :
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e h
    targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e h π b q y
      (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) t = 0 := by
  intro E
  let V := cvqcPrivate8_Ref (v := v) R i a d e h
  let : Fintype V := targetCCZGateOutsideFintype v R i (cvqcPrivate8_Operand i a d e h)
  have hEq := targetChronologicalCCZClearTrajectory_eq R hOut split tracks selected i a d e h π b q y ψ t
  change _ = (targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y t) ∘ E t at hEq
  exact hEq.trans (congrArg (fun φ => φ ∘ E t)
    (targetCCZPauliPlainTrajectory_firstTrapZero v split tracks π (b.ccz i) ψ q y hY j hLow hTrap t ht))

/-- For compatible low-weight original replies the clear CCZ vector
rejoins the complete compiled live register. Its scalar and retired
lower bank are retained, including an arbitrary coherent reference. -/
theorem targetChronologicalCCZClearTrajectory_compiled (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (aux : UseAuxiliaryPads (Pad (Positions v)))
    (q : ∀ s : Fin 10, cvqcPrivate8_LocalWord v s × cvqcPrivate8_LocalWord v s) (y : ∀ s : Fin 10, cvqcPrivate8_LocalWord v s)
    (φ : Qubits (cvqcPrivate8_Width lam C) →
      ((Fin 3 → GadgetMemberEndpoint 2 → Report v) × TargetGateOutside v lam C R i) → ℂ)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π (b.ccz i) (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) :
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e h
    let op := cvqcPrivate8_Operand i a d e h
    let focus := focusSelectedRegister op (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) φ
    let ψ (x : Qubits 6) (z : cvqcPrivate8_Ref (v := v) R i a d e h) :=
      (magicState (x 0,x 1,x 2) : ℂ) * focus ![x 3,x 4,x 5] (z.2.1,(z.1,z.2.2))
    ∀ x : cvqcPrivate8_B (v := v) (lam := lam) R hOut split tracks (cvqcPrivate8_Clock i 10),
      let native := E 10 x
      let retired := native.2.2.1
      let spectator := native.2.2.2
      let live := (selectedRegister op (Report v)).symm (native.1,spectator.2.1)
      targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e h π b q y
        (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) 10 x =
      (targetCCZPauliTrajectoryCoeff v split tracks π (b.ccz i) q y 10 * (branchScale : ℂ)) *
        (nativeUseClearLower v tracks 3 retired * encodeRegister v (cvqcPrivate8_Width lam C) (Equiv.refl _)
          (fun _ => ⟨0,0⟩) (logicalInstruction (.ccz a d e) φ) live (spectator.1,spectator.2.2)) := by
  intro E op focus ψ x native retired spectator live
  let V := cvqcPrivate8_Ref (v := v) R i a d e h
  let : Fintype V := targetCCZGateOutsideFintype v R i (cvqcPrivate8_Operand i a d e h)
  have hEq := targetChronologicalCCZClearTrajectory_eq R hOut split tracks selected i a d e h π b q y ψ 10
  have hMove := congrFun hEq x
  change _ = targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y 10 native at hMove
  rw [hMove]
  let focused (z : Qubits 3) (s : V) := focus z (s.2.1,(s.1,s.2.2))
  have hStep := targetCCZPauliPlainTrajectory_ccz v split tracks π aux (b.ccz i) focused q y hY hLow
    native.1 retired spectator
  have hNative : native = (native.1,(),retired,spectator) :=
    Prod.ext rfl (Prod.ext (Subsingleton.elim (α := Unit) _ _) rfl)
  rw [hNative]
  change targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y 10 (native.1,(),retired,spectator) = _
  refine hStep.trans ?_
  let W := (Fin 3 → GadgetMemberEndpoint 2 → Report v) × TargetGateOutside v lam C R i
  let ζ := logicalInstruction (.ccz a d e) φ
  have hLogical : focusSelectedRegister op (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) ζ =
      logicalInstruction (.ccz (0 : Fin 3) 1 2) focus :=
    focusSelectedRegister_ccz op (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
  have hFocus : logicalInstruction (.ccz (0 : Fin 3) 1 2) focused =
      fun z (r : V) => focusSelectedRegister op (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) ζ z (r.2.1,(r.1,r.2.2)) := by
    rw [hLogical]
    rfl
  rw [hFocus]
  have hReg := encodeRegister_select (Ref := W) op (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) ζ live
    (spectator.1,spectator.2.2)
  have hSplit := (selectedRegister op (Report v)).apply_symm_apply (native.1,spectator.2.1)
  change (live ∘ op,(fun r => live r.val)) = (native.1,spectator.2.1) at hSplit
  rw [(Prod.mk.inj hSplit).1,(Prod.mk.inj hSplit).2] at hReg
  exact congrArg (fun value =>
    (targetCCZPauliTrajectoryCoeff v split tracks π (b.ccz i) q y 10 * (branchScale : ℂ)) *
      (nativeUseClearLower v tracks 3 retired * value)) hReg.symm

end

end QSampVerif

end


