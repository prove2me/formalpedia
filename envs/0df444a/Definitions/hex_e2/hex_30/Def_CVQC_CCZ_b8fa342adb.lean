-- Prove2me | Definitions.hex_e2.hex_30.Def_CVQC_CCZ_b8fa342adb
-- name    : CVQC_CCZ_b8fa342adb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:06:29.057991+00:00
-- url     : https://prove2.me/theorems/e2308641-1033-596c-b054-eb833de0580d
-- title:
--   CCZ Native Original Prepared Passive
-- statement:
--   - **CCZ Native Original Prepared Passive.** The originally unopened alternate members, with the outside wire coordinates carried along for an arbitrary continuation.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalPreparedPassive](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPreparedPassive.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPreparedPassive.lean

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

import Definitions.hex_aa.hex_69.Def_CVQC_CCZ_d3839094d0
import Definitions.hex_04.hex_30.Def_CVQC_CCZ_c03914bed3
import Definitions.hex_5d.hex_07.Def_CVQC_CCZ_753bf59572



set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := L.OriginalNodeLoadedReference node member
private abbrev Passive := L.OriginalNodePassiveSpectators node member

/-- The originally unopened alternate members, with the outside wire
coordinates carried along for an arbitrary continuation. -/
def originalNodePreparedInactiveColumn (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (r : L.Passive node member) : ℂ :=
  ∏ i : Fin 14, originalNodeInactive node member π K order i (r.1 i)

private theorem cipherBasis_false_syndrome (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (j : Fin 3) (c : Fin 9) (r : Report v) :
    cipherBasis v π (K (CCZNodeAuxPacket.checkZ j c)) false r =
      (originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)).1 j c r () := by
  let F (k : Bool → Unit → ℂ) := encrypt π (K (CCZNodeAuxPacket.checkZ j c)) (encodeWithTraps v k) r ()
  have h : (fun b (_ : Unit) => if b = false then (1 : ℂ) else 0) =
      (fun b (_ : Unit) => if b then (0 : ℂ) else 1) := by
    funext b u
    cases b <;> rfl
  exact congrArg F h

/-- Split the original loaded auxiliary product into the syndrome
input, the decoder H input and the untouched original alternatives.
This uses the same ancestor packet keys as both original pad averages. -/
theorem originalNodePreparedPassiveColumn_split (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (r : L.Load node member) :
    L.originalNodePreparedPassiveColumn node member π K order r =
      L.originalLoadedAncillaryAmplitude node member
        (originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)) r *
        (L.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K)
          (L.originalNodeLoadedSpectators node member r) *
          L.originalNodePreparedInactiveColumn node member π K order (r.1,r.2.2)) := by
  unfold originalNodePreparedPassiveColumn originalLoadedAncillaryAmplitude
    originalNodeLoadedDecoderAuxiliary originalNodePreparedInactiveColumn originalNodeLoadedSpectators
  simp only [cipherBasis_false_syndrome]
  unfold originalSyndromePaddedAux originalNodeCheckKeys originalNodeDecoderKeys clearSyndromeAncillas
  ac_rfl

/-- The initial clear use input for all fourteen original CCZ
children, with every unopened alternative at its actual packet key
and the entire outside register left in the continuation. -/
def originalNodePreparedClearInput (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (ξ : NativeUseLayerBareRegister v 0 (L.Passive node member) → ℂ)
    (x : NativeUseLayerBareRegister v 0 (L.Passive node member)) : ℂ :=
  L.originalNodePreparedInactiveColumn node member π K order x.2 * ξ x

/-- The initial input of the original arbitrary-use average, with
the decoder and syndrome factors in their individual pad fibers. -/
theorem originalNodePreparedClearInput_load (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (ξ : NativeUseLayerBareRegister v 0 (L.Passive node member) → ℂ)
    (a : NativeUseLayerBareRegister v 0 (L.Load node member)) :
    let p (r : L.Load node member) : L.Passive node member := (r.1,r.2.2)
    let t := nativeUseLayerBareMapRef v 0 (L.originalNodeLoadedSpectators node member) a
    L.originalNodePreparedPassiveColumn node member π K order a.2 * ξ (nativeUseLayerBareMapRef v 0 p a) =
      L.originalLoadedAncillaryAmplitude node member
        (originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)) a.2 *
        (L.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K) t.2 *
          L.originalNodePreparedClearInput node member π K order ξ (nativeUseLayerBareMapRef v 0 p a)) := by
  intro p t
  rw [L.originalNodePreparedPassiveColumn_split]
  unfold originalNodePreparedClearInput t nativeUseLayerBareMapRef p
  ac_rfl

/-- Rechart the original unopened members through the syndrome
reference into their actual surviving decoder carrier. -/
theorem originalNodePreparedInactiveColumn_syndrome
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (r : AmbientPacketReference (L.syndromePlace node member)) :
    let E := L.originalNodeUseTerminalBasis node member split tr
    let y := L.syndromeFiberBase node member r
    let D := L.originalDecoderFullInputBasis node member (0,r)
    let t := ((E y).1).2
    L.originalNodePreparedInactiveColumn node member π K order (t.1,t.2.2) =
      L.originalNodePreparedInactiveColumn node member π K order
        (L.originalNodeDecoderPassiveSpectators node member split tr D.2.2.2) :=
  congrArg (L.originalNodePreparedInactiveColumn node member π K order)
    (L.originalNodeDecoderPassiveSpectators_syndrome node member split tr r)

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


