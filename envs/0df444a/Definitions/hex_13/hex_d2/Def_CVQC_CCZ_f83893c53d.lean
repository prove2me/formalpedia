-- Prove2me | Definitions.hex_13.hex_d2.Def_CVQC_CCZ_f83893c53d
-- name    : CVQC_CCZ_f83893c53d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:17:26.677328+00:00
-- url     : https://prove2.me/theorems/13d242a8-3c18-5536-aa05-ea5007696ece
-- title:
--   CCZ One Bad Syndrome Pads
-- statement:
--   - **CCZ One Bad Syndrome Pads.** Place the retained invocation-major packets at their original row-major syndrome positions. Keep all 84 retired packets and the reference as spectators of the syndrome circuit.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadSyndromePads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadSyndromePads.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadSyndromePads.lean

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

import Definitions.hex_38.hex_2e.Def_CVQC_CCZ_e1272c148e
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Kronecker Classical

private abbrev N := 14*10
private abbrev LP (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DP (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

abbrev SyndromeRetiredBank (v : ℕ) := Fin 14 × Fin 6 → Report v

private def syndromeDataAddresses : (Fin 14 × Fin 3) ≃ Fin 42 :=
  (Equiv.prodComm (Fin 14) (Fin 3)).trans finProdFinEquiv

/-- Place the retained invocation-major packets at their original
row-major syndrome positions. Keep all 84 retired packets and the
reference as spectators of the syndrome circuit. -/
def nativeUseLayerSyndromeBankEquiv {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseLayerRegister v split tr N Ref ≃ RegisterBasis v 42 × (SyndromeRetiredBank v × Ref) :=
  (nativeUseLayerTerminalBankEquiv v split tr Ref).trans
    ((Equiv.arrowCongr syndromeDataAddresses (Equiv.refl (Report v))).prodCongr (Equiv.refl _))

theorem nativeUseLayerSyndromeBankEquiv_data {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr N Ref) :
    (nativeUseLayerSyndromeBankEquiv v split tr x).1 = nativeUseLayerSyndromeData v split tr x := rfl

theorem nativeUseLayerSyndromeBankEquiv_retired {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr N Ref) (i : Fin 14) (k : Fin 6) :
    (nativeUseLayerSyndromeBankEquiv v split tr x).2.1 (i,k) =
      (nativeUseLayerTerminalEquiv v split tr Ref x).1.2 i k := rfl

theorem nativeUseLayerSyndromeBankEquiv_ref {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr N Ref) :
    (nativeUseLayerSyndromeBankEquiv v split tr x).2.2 = x.2 := rfl

/-- The actual original live terminal pads in the literal input
ordering of the syndrome extractor. -/
def nativeUseLayerSyndromeKeys (v : ℕ) (p : LP v) : RegisterKeys v 42 :=
  fun j => let i := syndromeDataAddresses.symm j; padComponents (Positions v) (p i.1 i.2)

theorem nativeUseLayerSyndromeKeys_coordinate (v : ℕ) (p : LP v) (i : Fin 14) (r : Fin 3) :
    nativeUseLayerSyndromeKeys v p (transversalAddress i r) = padComponents (Positions v) (p i r) := by
  change padComponents (Positions v) (p (syndromeDataAddresses.symm (syndromeDataAddresses (i,r))).1
    (syndromeDataAddresses.symm (syndromeDataAddresses (i,r))).2) = _
  rw [Equiv.symm_apply_apply]

/-- Original private terminal key retention commutes exactly with the
native syndrome address chart, including phases and reference entries. -/
theorem nativeUseLayerTerminalPadMatrix_syndromeBank {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (l : LP v) (d : DP v) :
    let E := nativeUseLayerSyndromeBankEquiv (Ref := Ref) v split tr
    (nativeUseLayerTerminalPadMatrix v split tr π l d).submatrix E.symm E.symm =
      packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l) ⊗ₖ
        (packetBankPadMatrix π (nativeUseRetiredPacketPad v d) ⊗ₖ (1 : Matrix Ref Ref ℂ)) := by
  dsimp only
  let E := nativeUseLayerTerminalBankEquiv v split tr Ref
  let S := (Equiv.arrowCongr syndromeDataAddresses (Equiv.refl (Report v))).prodCongr (Equiv.refl (SyndromeRetiredBank v × Ref))
  let A := packetBankPadMatrix π (fun i : Fin 14 × Fin 3 => padComponents (Positions v) (l i.1 i.2))
  let B := packetBankPadMatrix π (nativeUseRetiredPacketPad v d) ⊗ₖ (1 : Matrix Ref Ref ℂ)
  change ((A ⊗ₖ B).submatrix E E).submatrix (E.trans S).symm (E.trans S).symm = _
  rw [Matrix.submatrix_submatrix]
  have h : E ∘ (E.trans S).symm = S.symm := by
    funext z
    simp only [Function.comp_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rw [h]
  ext x y
  change A (x.1 ∘ syndromeDataAddresses) (y.1 ∘ syndromeDataAddresses) * B x.2 y.2 =
    packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l) x.1 y.1 * B x.2 y.2
  have hh := packetBankPadMatrix_relabel syndromeDataAddresses.symm π
    (fun i : Fin 14 × Fin 3 => padComponents (Positions v) (l i.1 i.2))
  exact congrArg (· * B x.2 y.2) (congrFun (congrFun hh x.1) y.1)

end QSampVerif.CCZInjection


