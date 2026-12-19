-- Prove2me | Definitions.hex_80.hex_78.Def_CVQC_CCZ_76063164d7
-- name    : CVQC_CCZ_76063164d7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:41:21.224836+00:00
-- url     : https://prove2.me/theorems/80787927-0bcf-53f7-8047-00db189a8e28
-- title:
--   CCZ Native Original Frontier Covariance
-- statement:
--   - **CCZ Native Original Frontier Covariance.** Original auxiliary columns depend on the shared physical address, their own original keys and their own preparation order.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierCovariance](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierCovariance.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierCovariance.lean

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

import Definitions.hex_5f.hex_b2.Def_CVQC_CCZ_ca21be55b9
import Definitions.hex_68.hex_4c.Def_CVQC_CCZ_e99986e5dd



set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9600
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after before' after' : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (Q : CCZGlobalPreparationLayout v depth ambient before' after')

/-- Original auxiliary columns depend on the shared physical address,
their own original keys and their own preparation order. -/
theorem originalAuxRootColumn_eq_of_physical
    (hPlace : P.place = Q.place) (hPerm : P.π = Q.π)
    (gates reports : ℕ) (hP : ∀ w ∈ P.keys, w.length ≤ 2) (hQ : ∀ w ∈ Q.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (job : CCZPreparedAuxJob)
    (hKey : ∀ r : Fin job.kind.logicalWires, P.originalPacketPad (.inr (node,job.nodePacket r)) hP =
      Q.originalPacketPad (.inr (node,job.nodePacket r)) hQ)
    (hOrder : P.auxOriginalOrder gates reports hP hSlots node job = Q.auxOriginalOrder gates reports hQ hSlots node job)
    (x : Qubits ambient) :
    P.auxRootColumn gates reports hP hSlots node job x = Q.auxRootColumn gates reports hQ hSlots node job x := by
  rw [P.originalAuxRootColumn_packetPad gates reports hP hSlots node job x,
    Q.originalAuxRootColumn_packetPad gates reports hQ hSlots node job x]
  have hWord (r : Fin job.kind.logicalWires) :
      P.auxPacketBasis node x (job.nodePacket r) = Q.auxPacketBasis node x (job.nodePacket r) := by
    unfold auxPacketBasis decoderPacketReport
    rw [hPlace]
  rw [hPerm,hOrder,funext hKey,funext hWord]

/-- Resampling previously used keys preserves the original pure
physical frontier when its live kept columns, future original
supplies, and disclosed packet placements agree. -/
theorem originalArbitraryFrontier_eq_of_physical
    (hPlace : P.place = Q.place) (hPerm : P.π = Q.π)
    (gates reports : ℕ) (hP : ∀ w ∈ P.keys,w.length ≤ 2) (hQ : ∀ w ∈ Q.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (done future : List (CCZTreeNode depth))
    (left right : MagicSource depth → RegisterBasis v 3 → ℂ) (ρ ext : QState ambient)
    (hLive : ∀ a ∈ cczLiveSources done, left a = right a)
    (hKey : ∀ n ∈ future, ∀ p : CCZNodeAuxPacket, P.originalPacketPad (.inr (n,p)) hP =
      Q.originalPacketPad (.inr (n,p)) hQ)
    (hOrder : ∀ n ∈ future, ∀ a : CCZPreparedAuxJob,
      P.auxOriginalOrder gates reports hP hSlots n a = Q.auxOriginalOrder gates reports hQ hSlots n a) :
    P.originalArbitraryFrontier member gates reports hP hSlots left done future ρ ext =
      Q.originalArbitraryFrontier member gates reports hQ hSlots right done future ρ ext := by
  funext x
  unfold originalArbitraryFrontier
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro a ha
    unfold originalArbitrarySourceColumn decoderPacketReport
    rw [hLive a ha,hPlace]
  · apply congrArg (· * (ρ x * ext x))
    apply congrArg List.prod
    apply List.map_congr_left
    intro n hn
    apply Finset.prod_congr rfl
    intro a _
    exact P.originalAuxRootColumn_eq_of_physical Q hPlace hPerm gates reports hP hQ hSlots n a
      (fun r => hKey n hn (a.nodePacket r)) (hOrder n hn a) x

/-- The outside amplitude at an original node cut is independent of
every consumed child and current auxiliary pad. -/
theorem originalArbitraryFrontierOutside_eq_of_physical
    (hPlace : P.place = Q.place) (hPerm : P.π = Q.π)
    (gates reports : ℕ) (hP : ∀ w ∈ P.keys, w.length ≤ 2) (hQ : ∀ w ∈ Q.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (done future : List (CCZTreeNode depth)) (node : CCZTreeNode depth)
    (left right : MagicSource depth → RegisterBasis v 3 → ℂ) (ρ ext : QState ambient)
    (hLive : ∀ a ∈ cczLiveSources done \ node.childSources, left a = right a)
    (hKey : ∀ n ∈ future, ∀ p : CCZNodeAuxPacket, P.originalPacketPad (.inr (n,p)) hP =
      Q.originalPacketPad (.inr (n,p)) hQ)
    (hOrder : ∀ n ∈ future, ∀ a : CCZPreparedAuxJob,
      P.auxOriginalOrder gates reports hP hSlots n a = Q.auxOriginalOrder gates reports hQ hSlots n a) :
    P.originalArbitraryFrontierOutside member gates reports hP hSlots left done future node ρ ext =
      Q.originalArbitraryFrontierOutside member gates reports hQ hSlots right done future node ρ ext := by
  funext x
  unfold originalArbitraryFrontierOutside
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro a ha
    unfold originalArbitrarySourceColumn decoderPacketReport
    rw [hLive a ha,hPlace]
  · apply congrArg (· * (ρ x * ext x))
    apply congrArg List.prod
    apply List.map_congr_left
    intro n hn
    apply Finset.prod_congr rfl
    intro a _
    exact P.originalAuxRootColumn_eq_of_physical Q hPlace hPerm gates reports hP hQ hSlots n a
      (fun r => hKey n hn (a.nodePacket r)) (hOrder n hn a) x

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


