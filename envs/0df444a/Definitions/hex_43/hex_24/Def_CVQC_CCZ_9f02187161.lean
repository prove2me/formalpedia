-- Prove2me | Definitions.hex_43.hex_24.Def_CVQC_CCZ_9f02187161
-- name    : CVQC_CCZ_9f02187161
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:42:54.421225+00:00
-- url     : https://prove2.me/theorems/43247f1a-f70a-5fb5-aa34-2bd209097306
-- title:
--   CCZ Native Original Compressed Syndrome Handoff
-- statement:
--   - **CCZ Native Original Compressed Syndrome Handoff.** Reinsert the fixed original use record and move the full terminal frame onto the original syndrome input, for the same arbitrary rectangular ciphertext operator.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeHandoff.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeHandoff.lean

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

import Definitions.hex_04.hex_30.Def_CVQC_CCZ_c03914bed3
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_b9.hex_fe.Def_CVQC_CCZ_7f5201bdb0



set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

attribute [local irreducible] nativeOriginalSyndromePadTape nativeOriginalSyndromePrepare
  nativeOriginalSyndromeRetainedInput nodeSyndromeInputKeyEquiv

theorem matrixTensorIdentity_mulVec {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (T : Matrix A A ℂ) (f : A × B → ℂ) (a : A) (b : B) :
    ((T ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ f) (a,b) = (T *ᵥ fun c => f (c,b)) a := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single b]
  · simp only [if_true,mul_one]
  · intro d _ hd
    simp only [Ne.symm hd,if_false,mul_zero,zero_mul]
  · simp

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Live (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Aux (v : ℕ) := SyndromeRegisters (Report v → Unit → ℂ)
private abbrev AuxKey (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- Reinsert the fixed original use record and move the full terminal
frame onto the original syndrome input, for the same arbitrary
rectangular ciphertext operator. -/
theorem originalNodeCompressedTerminalOuter_syndrome {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (records : Raw v)
    (π : Equiv.Perm (Positions v)) (l : Live v) (d : Lower v) (k : AuxKey v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (D : RegisterBasis v 42 → P.Ref node member → ℂ) (A : Aux v) :
    let place := P.syndromePlace node member
    let E := P.originalNodeUseTerminalBasis node member split tr
    let T := nativeUseLayerTerminalPadMatrix (Ref := P.Load node member) v split tr π l d
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π d
    let p := interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v l) k
    let ξ := ambientPacketState place (syndromeReadProduct D (originalSyndromePaddedAux π k A))
    let η := ambientPacketState place (applyRegisterPads π p (syndromeReadProduct D A))
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    G *ᵥ (T *ᵥ (fun x => ξ (E.symm (x,records)))) = (G' * L) *ᵥ η := by
  intro place E T L p ξ η G'
  let I := T ⊗ₖ (1 : Matrix (Raw v) (Raw v) ℂ)
  let U := I.submatrix E E
  have hFull : U *ᵥ ξ = L *ᵥ η :=
    P.originalNodeCompressedTerminalPad_mulVec node member split tr π l d k D A
  have hReindex : U *ᵥ ξ = (I *ᵥ (ξ ∘ E.symm)) ∘ E :=
    Matrix.submatrix_mulVec_equiv I ξ E E
  have hSlice :
      (fun x => (U *ᵥ ξ) (E.symm (x,records))) = T *ᵥ (fun x => ξ (E.symm (x,records))) := by
    funext x
    rw [hReindex,Function.comp_apply,Equiv.apply_symm_apply]
    exact matrixTensorIdentity_mulVec T (ξ ∘ E.symm) x records
  rw [← hSlice,← P.originalNodeUseTerminalOuter_mulVec node member split tr records G (U *ᵥ ξ),
    hFull,Matrix.mulVec_mulVec]

/-- The grouped physical syndrome outcome after the original compressed
use path, including the exact joint disintegration of the original live
data and fresh syndrome pads. -/
theorem originalNodeCompressedSyndrome_conditioned {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (records : Raw v)
    (π : Equiv.Perm (Positions v)) (lower : Lower v) (retained : RegisterKeys v 42)
    (cap : ℕ) (step : RoundStep n) (msg : QAlgorithms.Complexity.Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (D : RegisterBasis v 42 → P.Ref node member → ℂ) (A : Aux v) :
    let place := P.syndromePlace node member
    let E := P.originalNodeUseTerminalBasis node member split tr
    let S := nativeOriginalSyndromePadTape v
    let e := nodeSyndromeInputKeyEquiv v
    let m := nativeOriginalSyndromeMaskEquiv v
    let p (q : AuxKey v) := S.symm (m q,retained)
    let s (q : AuxKey v) := e.symm (p q)
    let T (q : AuxKey v) := nativeUseLayerTerminalPadMatrix (Ref := P.Load node member) v split tr π (s q).1 lower
    let C (q : AuxKey v) :=
      ambientPacketState place (syndromeReadProduct D (originalSyndromePaddedAux π (s q).2 A))
    let ψ (q : AuxKey v) (x : NativeUseLayerRegister v split tr (14*10) (P.Load node member)) :=
      C q (E.symm (x,records))
    let select := nativeOriginalSyndromeSelector v cap
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π lower
    let G' := P.originalNodeUseTerminalOuter node member split tr records G * L
    let K := G' * (nativeOriginalSyndromePrepare place)ᴴ
    let φ := syndromeReadProduct D A
    let F := nativeOriginalSyndromeRetainedInput place π retained φ
    (Fintype.card (AuxKey v) : ℂ)⁻¹ • (∑ q : AuxKey v,
      if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length ∧
        zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (p q))) (nativeOriginalSyndromeWord v (select raw)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ (T q *ᵥ ψ q)))
      else 0) =
    if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
      ∑ q : Word v × Word v, ∑ y ∈ nativeOriginalSyndromeAccept v π,
        amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) y q *ᵥ F)
    else 0 := by
  intro place E S e m p s T C ψ select L G' K φ F
  have h (q : AuxKey v) : G *ᵥ (T q *ᵥ ψ q) = G' *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ) := by
    have hPad : interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v (s q).1) (s q).2 = p q :=
      (nodeSyndromeInputKeyEquiv_apply (s q).1 (s q).2).symm.trans (e.apply_symm_apply (p q))
    simpa only [hPad] using
      P.originalNodeCompressedTerminalOuter_syndrome node member split tr records π (s q).1 lower (s q).2 G D A
  simp only [h]
  have hLaw := nativeOriginalSyndromeBorn_conditioned place π cap step msg raw G' φ retained
  dsimp only at hLaw
  exact hLaw

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ


