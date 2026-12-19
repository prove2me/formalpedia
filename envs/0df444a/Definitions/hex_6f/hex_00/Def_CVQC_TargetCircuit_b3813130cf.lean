-- Prove2me | Definitions.hex_6f.hex_00.Def_CVQC_TargetCircuit_b3813130cf
-- name    : CVQC_TargetCircuit_b3813130cf
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:23:23.461988+00:00
-- url     : https://prove2.me/theorems/6f00d76e-2706-5516-a29a-02a7b44196de
-- title:
--   Target Chronological Basis
-- statement:
--   - **Target Chronological Basis.** The original native read clock uses the compiled gate basis at each gate boundary, the locally loaded basis within a CCZ, and the successive terminal packet deletion chart after the last compiled gate.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetChronologicalBasis](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalBasis.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalBasis.lean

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

import Definitions.hex_e4.hex_32.Def_CVQC_TargetCircuit_0bf61f1ed5



set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev TerminalStart (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)

private def targetCCZBasisAtInstruction {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (Last lam C)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (s : ℕ) :
    (gate : RealInstr (Width lam C)) → (compiledTargetWord lam C)[i] = gate → Type
  | .h _, _ => TargetGateBoundaryBasis v lam C R i
  | .ccz a b c, h =>
    TargetCCZGateWindowBasis v R i (targetCCZOperandEmbedding lam C i ![a,b,c] h) split tracks s

private theorem targetCCZBasisAtInstruction_eq {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (Last lam C)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (s : ℕ)
    (gate : RealInstr (Width lam C)) (h : (compiledTargetWord lam C)[i] = gate) :
    targetCCZBasisAtInstruction (v := v) R i split tracks s (compiledTargetWord lam C)[i] rfl =
      targetCCZBasisAtInstruction (v := v) R i split tracks s gate h := by
  cases h
  rfl

/-- The original native read clock uses the compiled gate basis at each
gate boundary, the locally loaded basis within a CCZ, and the successive
terminal packet deletion chart after the last compiled gate. -/
noncomputable def targetChronologicalBasis (v lam : ℕ) (C : TargetCircuit) (R : Type) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ) : Type :=
  if k < TerminalStart lam C then
    match (targetReadRounds lam C)[k]? with
    | some (.hadamard i) => TargetGateBoundaryBasis v lam C R i
    | some (.ccz i s) =>
      if hi : i < Last lam C then
        targetCCZBasisAtInstruction (v := v) R ⟨i,hi⟩ split tracks s (compiledTargetWord lam C)[i] rfl
      else Unit
    | _ => Unit
  else if k = TerminalStart lam C then TargetGateBoundaryBasis v lam C R (Last lam C)
  else TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C hOut R) k

private noncomputable instance targetCCZBasisAtInstructionFintype {v lam : ℕ} {C : TargetCircuit} (R : Type)
    [Fintype R] (i : Fin (Last lam C)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (s : ℕ)
    (gate : RealInstr (Width lam C)) (h : (compiledTargetWord lam C)[i] = gate) :
    Fintype (targetCCZBasisAtInstruction (v := v) R i split tracks s gate h) := by
  unfold targetCCZBasisAtInstruction
  split <;> infer_instance

noncomputable instance targetChronologicalBasisFintype (v lam : ℕ) (C : TargetCircuit) (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ) :
    Fintype (targetChronologicalBasis v lam C R hOut split tracks k) := by
  unfold targetChronologicalBasis
  split
  · split
    · infer_instance
    · split <;> infer_instance
    · infer_instance
  · split <;> infer_instance

private theorem targetReadGateStart_lt_terminal (lam : ℕ) (C : TargetCircuit) (i : Fin (Last lam C)) :
    targetReadGateStart lam C i < TerminalStart lam C := by
  have h := targetReadGateStart_succ lam C i
  have hMono : targetReadGateStart lam C (i.val+1) ≤ TerminalStart lam C :=
    targetReadGateStart_mono lam C i.isLt
  have hPos : 0 < (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length := by
    cases hGate : (compiledTargetWord lam C)[i] <;> simp only [PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,
      TargetReadRound.gateRounds_ccz,List.length_singleton,List.length_ofFn] <;> decide
  omega

theorem targetReadGateStart_lt_of_lt {lam : ℕ} {C : TargetCircuit} {i j : ℕ}
    (hij : i < j) (hj : j ≤ Last lam C) :
    targetReadGateStart lam C i < targetReadGateStart lam C j := by
  let a : Fin (Last lam C) := ⟨i,hij.trans_le hj⟩
  have hs := targetReadGateStart_succ lam C a
  have hPos : 0 < (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[a]) a.val).length := by
    cases hGate : (compiledTargetWord lam C)[a] <;> simp only [PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,
      TargetReadRound.gateRounds_ccz,List.length_singleton,List.length_ofFn] <;> decide
  have hm : targetReadGateStart lam C (i+1) ≤ targetReadGateStart lam C j := targetReadGateStart_mono lam C hij
  change targetReadGateStart lam C (i+1) = targetReadGateStart lam C i + _ at hs
  omega

theorem targetReadGateStart_injOn {lam : ℕ} {C : TargetCircuit} {i j : ℕ} (hi : i ≤ Last lam C) (hj : j ≤ Last lam C)
    (e : targetReadGateStart lam C i = targetReadGateStart lam C j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((ne_of_lt (targetReadGateStart_lt_of_lt h hj)) e).elim
  · exact h
  · exact ((ne_of_gt (targetReadGateStart_lt_of_lt h hi)) e).elim

theorem targetChronologicalBasis_boundary (v lam : ℕ) (C : TargetCircuit) (R : Type) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : ℕ) (hi : i ≤ Last lam C) :
    targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i) =
      TargetGateBoundaryBasis v lam C R i := by
  rcases hi.eq_or_lt with rfl | h
  · rw [targetChronologicalBasis,if_neg (lt_irrefl _),if_pos rfl]
  let j : Fin (Last lam C) := ⟨i,h⟩
  have ht := targetReadGateStart_lt_terminal lam C j
  rw [targetChronologicalBasis,if_pos ht]
  cases hGate : (compiledTargetWord lam C)[j] with
  | h q =>
    rw [targetReadRound_hadamard lam C j q hGate]
  | ccz a b c =>
    have hRead := targetReadRound_ccz lam C j a b c 0 hGate
    simp only [Fin.val_zero,Nat.add_zero] at hRead
    rw [hRead]
    change (if hj : i < Last lam C then targetCCZBasisAtInstruction (v := v) R ⟨i,hj⟩ split tracks 0
      (compiledTargetWord lam C)[i] rfl else Unit) = _
    rw [dif_pos h]
    change targetCCZBasisAtInstruction (v := v) R j split tracks 0 (compiledTargetWord lam C)[j] rfl = _
    exact (targetCCZBasisAtInstruction_eq R j split tracks 0 _ hGate).trans rfl

theorem targetChronologicalBasis_ccz {v lam : ℕ} {C : TargetCircuit} (R : Type) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin (Last lam C))
    (a b c : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a b c) (s : ℕ) (hs : s ≤ 10) :
    targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+s) =
      TargetCCZGateWindowBasis v R i (targetCCZOperandEmbedding lam C i ![a,b,c] hGate) split tracks s := by
  have hNext := targetReadGateStart_succ lam C i
  rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hNext
  rcases hs.eq_or_lt with rfl | ht
  · rw [← hNext,targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt,
      TargetCCZGateWindowBasis,if_neg (by decide : (10 : ℕ) ≠ 0),if_pos rfl]
  have hMono : targetReadGateStart lam C (i.val+1) ≤ TerminalStart lam C :=
    targetReadGateStart_mono lam C i.isLt
  have hBefore : targetReadGateStart lam C i.val+s < TerminalStart lam C := by omega
  rw [targetChronologicalBasis,if_pos hBefore,targetReadRound_ccz lam C i a b c ⟨s,ht⟩ hGate]
  change (if hi : i.val < Last lam C then targetCCZBasisAtInstruction (v := v) R ⟨i.val,hi⟩ split tracks s
    (compiledTargetWord lam C)[i.val] rfl else Unit) = _
  rw [dif_pos i.isLt]
  change targetCCZBasisAtInstruction (v := v) R i split tracks s (compiledTargetWord lam C)[i] rfl = _
  exact targetCCZBasisAtInstruction_eq R i split tracks s _ hGate

theorem targetChronologicalBasis_terminal {v lam : ℕ} {C : TargetCircuit} (R : Type) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (s : ℕ) (hs : 0 < s) :
    targetChronologicalBasis v lam C R hOut split tracks (TerminalStart lam C+s) =
      TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C hOut R) (TerminalStart lam C+s) := by
  rw [targetChronologicalBasis,if_neg (by omega : ¬ TerminalStart lam C+s < TerminalStart lam C),
    if_neg (by omega : TerminalStart lam C+s ≠ TerminalStart lam C)]

/-- A certified chronological step of the actual compiled read word. -/
inductive TargetChronologicalRead (lam : ℕ) (C : TargetCircuit) : ℕ → Type
  | hadamard (i : Fin (Last lam C)) (q : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .h q) :
      TargetChronologicalRead lam C (targetReadGateStart lam C i.val)
  | ccz (i : Fin (Last lam C)) (a b c : Fin (Width lam C)) (s : Fin 10)
      (h : (compiledTargetWord lam C)[i] = .ccz a b c) :
      TargetChronologicalRead lam C (targetReadGateStart lam C i.val+s.val)
  | terminal (j : Fin (targetTerminalWires lam C).length) :
      TargetChronologicalRead lam C (TerminalStart lam C+j.val)

def TargetChronologicalRead.descriptor {lam : ℕ} {C : TargetCircuit} {k : ℕ} :
    TargetChronologicalRead lam C k → TargetReadRound
  | .hadamard i _ _ => .hadamard i.val
  | .ccz i _ _ _ s _ => .ccz i.val s
  | .terminal j => .terminalZ j.val

theorem TargetChronologicalRead.getElem {lam : ℕ} {C : TargetCircuit} {k : ℕ}
    (r : TargetChronologicalRead lam C k) : (targetReadRounds lam C)[k]? = some r.descriptor := by
  cases r with
  | hadamard i q h => exact targetReadRound_hadamard lam C i q h
  | ccz i a b c s h => exact targetReadRound_ccz lam C i a b c s h
  | terminal j => exact targetReadRound_terminal lam C j

theorem targetChronologicalRead_nonempty {lam : ℕ} {C : TargetCircuit} {k : ℕ}
    (hk : k < (targetReadRounds lam C).length) : Nonempty (TargetChronologicalRead lam C k) := by
  rcases targetReadRound_cases_at lam C ⟨k,hk⟩ with ⟨i,q,h,rfl,_⟩ | ⟨i,a,b,c,s,h,rfl,_⟩ | ⟨j,rfl,_⟩
  · exact ⟨.hadamard i q h⟩
  · exact ⟨.ccz i a b c s h⟩
  · exact ⟨.terminal j⟩

noncomputable def targetChronologicalReadAt {lam : ℕ} {C : TargetCircuit} {k : ℕ}
    (hk : k < (targetReadRounds lam C).length) : TargetChronologicalRead lam C k :=
  Classical.choice (targetChronologicalRead_nonempty hk)

private theorem targetChronologicalRead_sigma_injective (lam : ℕ) (C : TargetCircuit) :
    Function.Injective (fun a : Σ k, TargetChronologicalRead lam C k => a.2.descriptor) := by
  rintro ⟨k,a⟩ ⟨j,b⟩ h
  cases a <;> cases b <;> simp only [TargetChronologicalRead.descriptor] at h
  case hadamard.hadamard i q hi j r hj =>
    have e : i = j := Fin.ext (TargetReadRound.hadamard.inj h)
    subst j
    have er : q = r := RealInstr.h.inj (hi.symm.trans hj)
    subst r
    rfl
  case ccz.ccz i a b c s hi j d e f t hj =>
    obtain ⟨hAt,hStage⟩ := TargetReadRound.ccz.inj h
    have hIndex : i = j := Fin.ext hAt
    subst j
    subst t
    obtain ⟨h₀,h₁,h₂⟩ := RealInstr.ccz.inj (hi.symm.trans hj)
    subst d
    subst e
    subst f
    rfl
  case terminal.terminal i j =>
    have e : i = j := Fin.ext (TargetReadRound.terminalZ.inj h)
    subst j
    rfl
  all_goals contradiction

instance {lam : ℕ} {C : TargetCircuit} {k : ℕ} : Subsingleton (TargetChronologicalRead lam C k) where
  allEq a b := by
    have hd : some a.descriptor = some b.descriptor := a.getElem.symm.trans b.getElem
    have h : (⟨k,a⟩ : Σ k, TargetChronologicalRead lam C k) = ⟨k,b⟩ :=
      targetChronologicalRead_sigma_injective lam C (Option.some.inj hd)
    exact (Sigma.mk.inj_iff.mp h).2.eq

end QSampVerif


