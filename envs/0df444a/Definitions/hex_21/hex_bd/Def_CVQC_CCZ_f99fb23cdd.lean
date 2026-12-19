-- Prove2me | Definitions.hex_21.hex_bd.Def_CVQC_CCZ_f99fb23cdd
-- name    : CVQC_CCZ_f99fb23cdd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:19:04.682481+00:00
-- url     : https://prove2.me/theorems/21bd6a38-c2ac-5d35-aff6-2cfd78158116
-- title:
--   CCZ Native Original Physical Mass
-- statement:
--   - **CCZ Native Original Physical Mass.** The inactive member on every original routed CNOT resource is a normalized encrypted column at its own actual preparation key.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalPhysicalMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPhysicalMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPhysicalMass.lean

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

import Definitions.hex_42.hex_17.Def_CVQC_CCZ_b23fb2b775
import Definitions.hex_bf.hex_10.Def_CVQC_CCZ_7ae02d90e7
import Definitions.hex_83.hex_80.Def_CVQC_TargetCircuit_6389f2bcea



set_option autoImplicit false
set_option maxRecDepth 13500
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The inactive member on every original routed CNOT resource is a
normalized encrypted column at its own actual preparation key. -/
theorem originalNodeInactive_weight (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (orders : Fin 14 → Fin 3 → Bool) (i : Fin 14) :
    (∑ a, ‖originalNodeInactive node member π K orders i a‖ ^ 2) = 1 := by
  let w (g : Fin 3) (a : GadgetMemberEndpoint 2 → Report v) : ℝ :=
    let m := !(member node i g)
    ‖indexedCipherColumn π (fun e : GadgetMemberEndpoint 2 => K (CCZNodeAuxPacket.gadget i g ((m,e.1),e.2)))
      (decoratedRoutedMember (xor m (orders i g)) 0 1) a‖ ^ 2
  have hPoint (a : Fin 3 → GadgetMemberEndpoint 2 → Report v) :
      ‖originalNodeInactive node member π K orders i a‖ ^ 2 = ∏ g, w g (a g) := by
    unfold originalNodeInactive
    simp only [norm_prod,← Finset.prod_pow,w]
  have h (g : Fin 3) : (∑ a, w g a) = 1 := by
    let m := !(member node i g)
    exact targetUseMemberColumn_weight π (fun e : GadgetMemberEndpoint 2 => K (CCZNodeAuxPacket.gadget i g ((m,e.1),e.2)))
      (xor m (orders i g))
  calc
    _ = ∑ a : Fin 3 → GadgetMemberEndpoint 2 → Report v, ∏ g, w g (a g) := Finset.sum_congr rfl (fun a _ => hPoint a)
    _ = ∏ g, ∑ a, w g a := (Fintype.prod_sum w).symm
    _ = 1 := by simp only [h,Finset.prod_const_one]

/-- The strict original physical node branch has precisely the raw
coefficient weight, times the original unnormalized spectator weight. -/
theorem originalNodeReplay_branch_weight (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3)
    (decoded : Fin 14 → UseDecodedRecord) (order : Fin 14 → Fin 3 → Bool) (raw : OriginalNodeRecords v)
    (final : RegisterKeys v 42) (c : ℂ)
    (hUse : ∀ i, OriginalUseDecoded split tr π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i))
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
    (hSyndrome : zeroSyndromeAccepted v π
      (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child decoded))) raw.2.1)
    (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates
        (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child decoded)))) 11 = some (final,c))
    (η : P.HonestOutsideNode node member → ℂ)
    (syndrome : (Fin 14 → UseBankReports v) → RegisterKeys v 78)
    (decoder : (Fin 14 → UseBankReports v) → SyndromeRegisters (Report v) → DecoderPairKeys v)
    (hs : syndrome raw.1 = originalNodeSyndromeKeys node member split tr π K child decoded)
    (hd : decoder raw.1 raw.2.1 = originalNodeDecoderKeys K) :
    let R := originalNodeReplay node member split tr π K child decoded order raw.1 raw.2.1 raw.2.2 final c
      (fun i => by rw [originalNodeUsePads,hMember]; exact hUse i) hMember hDecoder
    let input := P.honestPlacedNodeInput node member split tr π R η
    bornWeight (P.projectPlacedNode node member split tr raw.1 raw.2.1 raw.2.2 input) =
      originalNodeRecordWeight split tr π order K (originalNodeUseInput K child) syndrome decoder raw *
        (∑ r : AmbientPacketReference (P.fullBankPlace node member), ‖η (P.fullBankOutside node member r)‖^2) := by
  intro R input
  let w (i : Fin 14) := originalUseRecordWeight split tr π i (order i) K (originalNodeUseInput K child i) (raw.1 i)
  let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys R.syndromeKeys)) (zeroSyndromePads v) R.syndromeRaw
  have hInactive (i : Fin 14) : ∑ a, ‖R.inactive i a‖^2 = 1 := originalNodeInactive_weight node member π K order i
  have h := P.honestPlacedNode_branch_weight node member split tr π R η hInactive
  change bornWeight (P.projectPlacedNode node member split tr raw.1 raw.2.1 raw.2.2 input) =
    (∏ i, ∑ lower, ‖nativeAcceptedCoeff split tr π (originalNativeUseAux (R.pads i)) (originalNativeUseKeys (R.pads i))
      (useBankRawRecord (R.useRaw i)) lower‖^2) * (‖c‖^2 * ‖coeff‖^2) * _ at h
  rw [h]
  have hi (i : Fin 14) :
      (∑ lower, ‖nativeAcceptedCoeff split tr π (originalNativeUseAux (R.pads i)) (originalNativeUseKeys (R.pads i))
        (useBankRawRecord (R.useRaw i)) lower‖^2) = w i := by
    have hx := originalUseRecordWeight_eq split tr π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i) (hUse i)
    change (∑ lower, ‖nativeAcceptedCoeff split tr π (originalNativeUseAux (originalNodeUsePads node member tr K child i))
      (originalNativeUseKeys (originalNodeUsePads node member tr K child i)) (useBankRawRecord (raw.1 i)) lower‖^2) = _
    rw [originalNodeUsePads,hMember]
    exact hx.symm
  simp only [hi]
  unfold originalNodeRecordWeight originalNodeTailWeight
  rw [hs,hd]
  change (∏ i, w i) * (‖c‖^2 * ‖coeff‖^2) * _ =
    (∏ i, w i) * (if zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys
      (originalNodeSyndromeKeys node member split tr π K child decoded))) raw.2.1 then
      ‖coeff‖^2 * acceptedTraceWeight (decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates
          (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child decoded)))) 11)
      else 0) * _
  rw [if_pos hSyndrome,hDecoder]
  change _ = (∏ i, w i) * (‖coeff‖^2 * ‖c‖^2) * _
  ring

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


