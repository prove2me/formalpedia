-- Prove2me | Definitions.hex_e8.hex_a2.Def_CVQC_CCZ_3084a8f7bb
-- name    : CVQC_CCZ_3084a8f7bb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:33:45.434644+00:00
-- url     : https://prove2.me/theorems/e8a2bcc3-653c-5e1f-b6aa-2b6882b3b1f2
-- title:
--   CCZ Native Original Placed Continuation
-- statement:
--   - **CCZ Native Original Placed Continuation.** Reinsert the fixed retired report of one original node into the coherent exterior of an arbitrary larger frontier.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalPlacedContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPlacedContinuation.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPlacedContinuation.lean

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

import Definitions.hex_b8.hex_20.Def_CVQC_CCZ_142b066bde



set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Reports (v : ℕ) := Use v × Tail v × Inactive v × SyndromeRetiredBank v
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

noncomputable def originalCCZPlacedOutsideReference {v ambient bank outside roles : ℕ}
    (p : Placed v bank ambient) (q : Placed v outside ambient) (all : Placed v roles ambient)
    (ξ : AmbientPacketReference all → ℂ) :
    Matrix (AmbientPacketReference p) (AmbientPacketReference p) ℂ :=
  let E := originalCCZOutsideReferenceChart p q all
  (liveReference (RegisterBasis v outside) (amplitudeDensity ξ)).submatrix E E

/-- Reinsert the fixed retired report of one original node into the
coherent exterior of an arbitrary larger frontier. -/
noncomputable def originalCCZPlacedNextOutsideColumn {roles later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (all : Placed v roles ambient) (next : Placed v later ambient) (raw : Reports v)
    (ξ : AmbientPacketReference all → ℂ) : AmbientPacketReference next → ℂ :=
  fun a =>
    let x := (ambientPacketBasis next).symm (0,a)
    if (P.originalNodeRetiredParentPlacement node member split tr x).2 = raw then ξ (ambientPacketBasis all x).2 else 0

/-- The exact outgoing reference on any larger live frontier. It
keeps other trees and future target pads in the same original ambient
coordinates and stores the retired report in the exterior. -/
theorem originalCCZPlacedNextReference {roles outside later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (all : Placed v roles ambient) (q : Placed v outside ambient) (next : Placed v later ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range q))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range q)
    (hNext : Set.range next = Set.range (P.originalNodeDecoderActivePlace node member) ∪ Set.range q)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range next)
    (raw : Reports v) (ξ : AmbientPacketReference all → ℂ) :
    let p := P.fullBankPlace node member
    let X := originalCCZPlacedOutsideReference p q all ξ
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let live (a : RegisterBasis v 3 × P.Passive node member) := (a.1,a.2.2)
    let Ω := (liveReference (RegisterBasis v 3) X).submatrix live live
    let fixed : Matrix (Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
    let Z := amplitudeDensity (P.originalCCZPlacedNextOutsideColumn node member split tr all next raw ξ)
    (Ω ⊗ₖ fixed).submatrix E E =
      (liveReference (RegisterBasis v later) Z).submatrix (ambientPacketBasis next) (ambientPacketBasis next) := by
  intro p X E live Ω fixed Z
  let a := P.originalNodeDecoderActivePlace node member
  let B := ambientPacketBasis next
  let A := ambientPacketBasis all
  let fill (x : Qubits ambient) := B.symm (0,(B x).2)
  have ha : Set.range a ⊆ Set.range p := by
    rw [P.fullBankPlace_range]
    rintro j ⟨⟨r,u⟩,rfl⟩
    exact ⟨node.retainedPacket member r,u,Or.inl ⟨_,rfl⟩,(P.originalNodeDecoderActivePlace_at node member r u).symm⟩
  have hNextApart : Disjoint (Set.range a) (Set.range q) := hApart.mono_left ha
  have hSubset : Set.range next ⊆ Set.range all := by
    rw [hNext,hAll]
    exact Set.union_subset_union_left _ ha
  have hA (x : Qubits ambient) : (A (fill x)).2 = (A x).2 :=
    oldOutside_unchanged all next hSubset x
  have hRaw (x : Qubits ambient) : (E (fill x)).2 = (E x).2 := by
    have hAgree : P.RetiredAgree node member (fill x) x := fun z u hz =>
      originalPlacedBankOutside_fill next x (P.place (z,u)) (hRetired z hz u)
    exact P.originalNodeRetiredParentPlacement_reports_congr node member split tr hAgree
  have hActive (x : Qubits ambient) : (E x).1.1 = (ambientPacketBasis a x).1 :=
    P.originalNodeRetiredParentPlacement_active node member split tr x
  have hEx (x : Qubits ambient) : (E x).1.2.2 = (ambientPacketBasis p x).2 :=
    P.originalNodeRetiredParentPlacement_outside node member split tr x
  have hX (x y : Qubits ambient) : Z (B x).2 (B y).2 =
      if (E x).2 = raw ∧ (E y).2 = raw then amplitudeDensity ξ (A x).2 (A y).2 else 0 := by
    simp only [Z,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,originalCCZPlacedNextOutsideColumn]
    change (if (E (fill x)).2 = raw then ξ (A (fill x)).2 else 0) *
      star (if (E (fill y)).2 = raw then ξ (A (fill y)).2 else 0) = _
    rw [hA,hA,hRaw,hRaw]
    by_cases hx : (E x).2 = raw <;> by_cases hy : (E y).2 = raw <;>
      simp only [hx,hy,if_true,if_false,true_and,false_and,and_false,star_zero,mul_zero,zero_mul]
  exact originalFrontierReference_reindex p q all a next hApart hAll hNextApart hNext E hActive hEx raw
    (amplitudeDensity ξ) Z hX

/-- Sum the physical next-cut reference charge across the original
unopened ciphertext basis refinements. -/
theorem originalCCZPlacedNextReference_charge {n roles outside later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (all : Placed v roles ambient) (q : Placed v outside ambient) (next : Placed v later ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range q))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range q)
    (hNext : Set.range next = Set.range (P.originalNodeDecoderActivePlace node member) ∪ Set.range q)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range next)
    (raw : Reports v) (ξ : AmbientPacketReference all → ℂ)
    (Q : Matrix (Qubits n) (RegisterBasis v 3 × P.Passive node member) ℂ) :
    let p := P.fullBankPlace node member
    let X := originalCCZPlacedOutsideReference p q all ξ
    let M := P.originalNodeRetiredParentAmbient node member split tr raw Q
    let H (a : Alt v) :=
      P.originalNodeRetiredParentInactiveDiagonal node member split tr raw (normalizedBasisForFrontier a)
    let Z := amplitudeDensity (P.originalCCZPlacedNextOutsideColumn node member split tr all next raw ξ)
    let Ω := (liveReference (RegisterBasis v later) Z).submatrix (ambientPacketBasis next) (ambientPacketBasis next)
    (∑ a : Alt v, refMass Ω (M*H a)) = refMass (liveReference (RegisterBasis v 3) (liveReference (Alt v) X)) Q := by
  intro p X M H Z Ω
  have hNextRef := P.originalCCZPlacedNextReference node member split tr all q next hApart hAll hNext hRetired raw ξ
  dsimp only at hNextRef
  have h := P.originalNodeFrontierParent_reference_sum node member split tr raw Q X
  dsimp only at h
  rw [hNextRef] at h
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


