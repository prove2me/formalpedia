-- Prove2me | Definitions.hex_f0.hex_d7.Def_CVQC_CCZ_c8875151a0
-- name    : CVQC_CCZ_c8875151a0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:24:36.659388+00:00
-- url     : https://prove2.me/theorems/f0d7f79e-7682-5e97-b3ab-c05d78b75384
-- title:
--   CCZ Native Original Use Syndrome Joint
-- statement:
--   - **CCZ Native Original Use Syndrome Joint.** Join the terminal native-use carrier, including the original unopened syndrome packets, to the next literal physical syndrome input. The independently selected lower and external wires are kept.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalUseSyndromeJoint](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseSyndromeJoint.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseSyndromeJoint.lean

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

import Definitions.hex_03.hex_8d.Def_CVQC_CCZ_c167060043
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead



set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Aux (v : ℕ) := SyndromeRegisters (Report v)
private abbrev External := P.OriginalUseSyndromeExternal node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)

abbrev OriginalUseSyndromeJointRef := Aux v × P.External node member

/-- Join the terminal native-use carrier, including the original
unopened syndrome packets, to the next literal physical syndrome
input. The independently selected lower and external wires are kept. -/
noncomputable def originalUseSyndromeJointBoundary
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeJointRef node member) ≃ Qubits ambient :=
  let E := nativeUseLayerSyndromeBankEquiv v split tr
  let R := P.originalUseSyndromeReferenceBasis node member
  let regroup : RegisterBasis v 42 × (SyndromeRetiredBank v × (Aux v × P.External node member)) ≃
      (RegisterBasis v 42 × ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v))) × P.Ref node member :=
    let S := fun (A : Type) (n : ℕ) => Fin 3 → Fin n → A
    let regroup' : RegisterBasis v 42 × (SyndromeRetiredBank v × (Aux v × P.External node member)) ≃
        (RegisterBasis v 42 × (S (Report v) 3 × S (Report v) 9)) ×
          (SyndromeRetiredBank v × P.External node member) := {
      toFun x := ((x.1,x.2.2.1.2,x.2.2.1.1),(x.2.1,x.2.2.2))
      invFun x := (x.1.1,x.2.1,((x.1.2.2,x.1.2.1),x.2.2))
      left_inv _ := rfl
      right_inv _ := rfl }
    regroup'.trans ((Equiv.refl _).prodCongr R.symm)
  E.trans (regroup.trans (((syndromeRegisterBasis (Report v)).symm.prodCongr (Equiv.refl _)).trans
    (ambientPacketBasis (P.syndromePlace node member)).symm))

/-- Exact live data, original fresh syndrome columns, and the same
original lower-register coordinates at the 140-to-141 cut boundary. -/
theorem originalUseSyndromeJointBoundary_apply
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeJointRef node member)) :
    let E := P.originalUseSyndromeJointBoundary node member split tr
    let R := P.originalUseSyndromeReferenceBasis node member
    let y := ambientPacketBasis (P.syndromePlace node member) (E x)
    y = ((syndromeRegisterBasis (Report v)).symm (nativeUseLayerSyndromeData v split tr x,x.2.1.2,x.2.1.1),
      R.symm (fun a => (nativeUseLayerTerminalEquiv v split tr _ x).1.2 a.1 a.2,x.2.2)) := by
  intro E R y
  change (ambientPacketBasis (P.syndromePlace node member)) ((ambientPacketBasis (P.syndromePlace node member)).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Tensor the exact original syndrome ancillas into the native-use
terminal register. On its physically placed boundary, this is literally
the original production input of the syndrome command. -/
theorem originalUseSyndromeJointBoundary_input
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (D : RegisterBasis v 42 → P.Ref node member → ℂ)
    (A : SyndromeRegisters (Report v → Unit → ℂ)) :
    let E := P.originalUseSyndromeJointBoundary node member split tr
    let R := P.originalUseSyndromeReferenceBasis node member
    let data (x : NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeJointRef node member)) :=
      D (nativeUseLayerSyndromeData v split tr x)
        (R.symm (fun a => (nativeUseLayerTerminalEquiv v split tr _ x).1.2 a.1 a.2,x.2.2))
    (ambientPacketState (P.syndromePlace node member) (syndromeReadProduct D A)) ∘ E =
      fun x => ((∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (x.2.1.1 j c) ()) *
          (∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (x.2.1.2 j c) ())) * data x := by
  intro E R data
  funext x
  simp only [Function.comp_apply,ambientPacketState,syndromeReadProduct]
  rw [P.originalUseSyndromeJointBoundary_apply]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- Carry the exact original full syndrome response after the terminal
native use operator. The verifier's physical syndrome placement and the
abstract loaded carrier agree by one basis change. -/
theorem originalUseSyndromeJointResponse_factor {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (step : RoundStep n) (msg : QAlgorithms.Complexity.Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeJointRef node member)) ℂ)
    (D : RegisterBasis v 42 → P.Ref node member → ℂ)
    (A : SyndromeRegisters (Report v → Unit → ℂ)) :
    let E := P.originalUseSyndromeJointBoundary node member split tr
    let R := P.originalUseSyndromeReferenceBasis node member
    letI := Fintype.ofEquiv (Qubits ambient) E.symm
    let ψ (x : NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeJointRef node member)) :=
      ((∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (x.2.1.1 j c) ()) *
        (∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (x.2.1.2 j c) ())) *
          D (nativeUseLayerSyndromeData v split tr x)
            (R.symm (fun a => (nativeUseLayerTerminalEquiv v split tr _ x).1.2 a.1 a.2,x.2.2))
    let W := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let G' := G.submatrix id E.symm
    let φ := ambientPacketState (P.syndromePlace node member) (syndromeReadProduct D A)
    answerOperator step msg raw *ᵥ (G *ᵥ ψ) =
      (answerOperator step msg raw * G' * Wᴴ) *ᵥ (W *ᵥ φ) := by
  intro E R ψ W G' φ
  let _ : Fintype _ := Fintype.ofEquiv (Qubits ambient) E.symm
  have hψ : φ ∘ E = ψ := P.originalUseSyndromeJointBoundary_input node member split tr D A
  have hG : G' *ᵥ φ = G *ᵥ ψ := by
    have h := Matrix.submatrix_mulVec_equiv G φ (Equiv.refl (Qubits n)) E.symm
    change G' *ᵥ φ = (G *ᵥ (φ ∘ E)) ∘ id at h
    simpa only [Function.comp_id,hψ] using h
  rw [← hG]
  exact nativeOriginalSyndromeResponse_factor (P.syndromePlace node member) step msg raw G' φ

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ


