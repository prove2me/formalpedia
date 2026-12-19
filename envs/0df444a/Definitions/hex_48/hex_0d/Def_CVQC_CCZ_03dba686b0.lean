-- Prove2me | Definitions.hex_48.hex_0d.Def_CVQC_CCZ_03dba686b0
-- name    : CVQC_CCZ_03dba686b0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:45:52.370689+00:00
-- url     : https://prove2.me/theorems/480d9b23-9d57-5482-a511-41a4ff5b5611
-- title:
--   CCZ Native Original Literal First High Budget
-- statement:
--   - **CCZ Native Original Literal First High Budget.** The first high support is entirely on positions unchecked by this original code.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalLiteralFirstHighBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralFirstHighBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralFirstHighBudget.lean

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

import Definitions.hex_08.hex_48.Def_CVQC_CCZ_d62fa093f2
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab



set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 13500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Use := 14*10
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Load := L.OriginalNodeLoadedReference node member
private abbrev Label (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient
private abbrev Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

/-- The first high support is entirely on positions unchecked by this original code. -/
def originalNodeHighUnchecked (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : Label v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (π : Equiv.Perm (Positions v)) : Prop :=
  let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
  let tail := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
  ∃ j : Read split bad, firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn tail = some j ∧
    (oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn tail j).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) j).unchecked

/-- Charges on physical next-boundary references stay nonnegative for
every literal prover response, even if the original guards reject. -/
theorem originalNodeLiteralPlacedCharge_nonneg {n roles later : ℕ}
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (q : Label v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (all : Placed v roles ambient) (advance : Placed v later ambient) (ξ : AmbientPacketReference all → ℂ)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (i : Inactive v) (l : SyndromeRetiredBank v) :
    0 ≤ L.originalNodeLiteralPlacedCharge node member split tr cap F q s d all advance ξ G i l := by
  unfold originalNodeLiteralPlacedCharge originalNodePlacedFrontierBellCharge
  dsimp only
  apply Finset.sum_nonneg
  intro a _
  apply (Complex.nonneg_iff.mp _).1
  apply Matrix.PosSemidef.trace_nonneg
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.submatrix
  exact liveReference_pos _ (Matrix.posSemidef_vecMulVec_self_star _)

/-- Sum first-high mass over the actual original node raw paths and
public Pauli tapes. Prior private clear refinements may depend on
the code, with total conditional weight at most one. -/
theorem originalNodeLiteralFirstHighBudget_le {roles outside later : ℕ}
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (prior : Transcript)
    (all : Placed v roles ambient) (outsideWires : Placed v outside ambient) (advance : Placed v later ambient)
    (hApart : Disjoint (Set.range (L.fullBankPlace node member)) (Set.range outsideWires))
    (hAll : Set.range all = Set.range (L.fullBankPlace node member) ∪ Set.range outsideWires)
    (hNext : Set.range advance = Set.range (L.originalNodeDecoderActivePlace node member) ∪ Set.range outsideWires)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, L.place (z,u) ∉ Set.range advance)
    (ξ : AmbientPacketReference all → ℂ) (G : Matrix (Qubits P.n) (Qubits ambient) ℂ)
    (bad : Fin 14) (H : Equiv.Perm (Positions v) → Type*) [∀ π, Fintype (H π)]
    (weight : (π : Equiv.Perm (Positions v)) → H π → ℝ)
    (mass : Path P start Rounds → Label v → (Syn v × Syn v) → OriginalDecoderPauliTape v →
      (π : Equiv.Perm (Positions v)) → H π → ℝ)
    (hWeight : ∀ π h, 0 ≤ weight π h) (hSum : ∀ π, (∑ h, weight π h) ≤ 1)
    (hEmpty : ∀ raw q s d π h, P.steps.length < start+154 → mass raw q s d π h = 0) :
    let Ω := (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix
      (ambientPacketBasis all) (ambientPacketBasis all)
    let F (raw : Path P start Rounds) := NativePacketPathFields.adaptive P next start Rounds raw prior
    let charge (raw : Path P start Rounds) (q : Label v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :=
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        L.originalNodeLiteralPlacedCharge node member split tr cap (F raw) q s d all advance ξ G i l
    (∀ raw q s d π h, mass raw q s d π h ≤ if originalNodeHighUnchecked v split bad q s d π then charge raw q s d else 0) →
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass raw q s d π h) ≤
      (2/3 : ℝ)^(3^v) * refMass Ω G := by
  intro Ω F charge hMass
  let δ := (2/3 : ℝ)^(3^v)
  let inv := (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹
  by_cases hLength : start+154 ≤ P.steps.length
  · have hPoint (raw : Path P start Rounds) (q : Label v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :
        inv * (∑ π, ∑ h, weight π h * mass raw q s d π h) ≤ δ * charge raw q s d := by
      let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
      let tail := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
      let first := firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn tail
      have hμ : 0 ≤ charge raw q s d := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        L.originalNodeLiteralPlacedCharge_nonneg node member split tr cap (F raw) q s d all advance ξ G i l
      cases hf : first with
      | none =>
        have hz (π : Equiv.Perm (Positions v)) : ¬originalNodeHighUnchecked v split bad q s d π := by
          rintro ⟨j,hj,_⟩
          change first = some j at hj
          rw [hf] at hj
          cases hj
        calc
          _ ≤ inv * (∑ π, ∑ h, weight π h * 0) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro π _
            apply Finset.sum_le_sum
            intro h _
            exact mul_le_mul_of_nonneg_left ((hMass raw q s d π h).trans_eq (if_neg (hz π))) (hWeight π h)
          _ = 0 := by simp
          _ ≤ _ := mul_nonneg (by positivity) hμ
      | some j =>
        let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn tail j
        let unchecked : Finset (Positions v) := (oneBadReadBasis (split := split) (bad := bad) j).unchecked
        have ht : 3^v ≤ t.card :=
          (firstOneBadHighRead_some v split bad (nativeUseLayerTapeTable v q) syn tail j hf).1
        have hCount : Fintype.card (Positions v) = 3*7^v := by simp [Positions,Fintype.card_prod]
        have hUn : unchecked.card = 2*7^v := by
          simpa only [Fintype.card_fin] using unchecked_card (ι := Fin (7^v)) (oneBadReadBasis (split := split) (bad := bad) j)
        have htst (π : Equiv.Perm (Positions v)) : originalNodeHighUnchecked v split bad q s d π ↔
            t.map π.symm.toEmbedding ⊆ unchecked := by
          constructor
          · rintro ⟨j',h',hs⟩
            change first = some j' at h'
            have hj : j = j' := Option.some.inj (hf.symm.trans h')
            subst j'
            exact hs
          · intro hs
            exact ⟨j,hf,hs⟩
        exact originalCCZWeightedFirstHigh_dependent_le H (7^v) (3^v) t unchecked hCount ht hUn
          (charge raw q s d) hμ weight (mass raw q s d) hWeight hSum
          (fun π h => by simpa only [htst π] using hMass raw q s d π h)
    calc
      _ = ∑ raw, ∑ q, ∑ s, ∑ d, inv * (∑ π, ∑ h, weight π h * mass raw q s d π h) := by
        simp only [inv,Finset.mul_sum]
      _ ≤ ∑ raw, ∑ q, ∑ s, ∑ d, δ * charge raw q s d := by
        repeat' (apply Finset.sum_le_sum; intro _ _)
        exact hPoint _ _ _ _
      _ = δ * ∑ raw, ∑ q, ∑ s, ∑ d, charge raw q s d := by simp only [Finset.mul_sum]
      _ = _ := congrArg (δ * ·) (L.originalNodeLiteralPlacedCharge_total node member split tr P next start cap prior
        hLength all outsideWires advance hApart hAll hNext hRetired ξ G)
  · simp only [hEmpty _ _ _ _ _ _ (Nat.lt_of_not_ge hLength),mul_zero,Finset.sum_const_zero]
    have hΩ : Ω.PosSemidef :=
      (liveReference_pos (L := RegisterBasis v roles) _ (Matrix.posSemidef_vecMulVec_self_star ξ)).submatrix _
    exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same G).trace_nonneg).1

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


