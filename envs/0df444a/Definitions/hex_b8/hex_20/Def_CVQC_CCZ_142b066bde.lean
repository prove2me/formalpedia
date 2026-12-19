-- Prove2me | Definitions.hex_b8.hex_20.Def_CVQC_CCZ_142b066bde
-- name    : CVQC_CCZ_142b066bde
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:33:01.88671+00:00
-- url     : https://prove2.me/theorems/b8203325-bf66-5a36-b1a4-d58e09f17531
-- title:
--   CCZ Native Original Frontier Reference Next
-- statement:
--   - **CCZ Native Original Frontier Reference Next.** Insert the actual retired-basis report into the exterior of the original next live frontier. Exact untouched exterior coherence is pulled back along its physical word chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierReferenceNext](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierReferenceNext.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierReferenceNext.lean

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

import Definitions.hex_c4.hex_a5.Def_CVQC_CCZ_0c5bc0e2ad
import Definitions.hex_70.hex_ad.Def_CVQC_CCZ_f02fd98bbe
import Definitions.hex_89.hex_2e.Def_CVQC_CCZ_3890067b85



set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Reports (v : ℕ) := Use v × Tail v × Inactive v × SyndromeRetiredBank v

/-- Insert the actual retired-basis report into the exterior of the
original next live frontier. Exact untouched exterior coherence is
pulled back along its physical word chart. -/
noncomputable def originalCCZFrontierReference_nextOutside
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (done future : List (CCZTreeNode depth)) (raw : Reports v)
    (Ω : Matrix
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future))))
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future)))) ℂ) :
    Matrix
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member (done ++ [node]) future)))
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member (done ++ [node]) future))) ℂ :=
  let B := ambientPacketBasis (P.originalCCZPacketPlace (originalCCZFrontierPackets member (done ++ [node]) future))
  let A := ambientPacketBasis (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future)))
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let fill x := B.symm (0,x)
  Matrix.of fun a b =>
    if (E (fill a)).2 = raw ∧ (E (fill b)).2 = raw then Ω (A (fill a)).2 (A (fill b)).2 else 0

/-- Pulling the exterior back and fixing the original report preserves
positive semidefiniteness at the next physical frontier. -/
theorem originalCCZFrontierReference_nextOutside_pos
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (done future : List (CCZTreeNode depth)) (raw : Reports v)
    (Ω : Matrix
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future))))
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future)))) ℂ)
    (hΩ : Ω.PosSemidef) :
    (P.originalCCZFrontierReference_nextOutside node member split tr done future raw Ω).PosSemidef := by
  let p := P.originalCCZPacketPlace (originalCCZFrontierPackets member (done ++ [node]) future)
  let B := ambientPacketBasis p
  let A := ambientPacketBasis (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future)))
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let x (a : AmbientPacketReference p) := B.symm (0,a)
  let f (a : AmbientPacketReference p) := (A (x a)).2
  let keeping (a : AmbientPacketReference p) : ℂ := if (E (x a)).2 = raw then 1 else 0
  let D := Matrix.diagonal keeping
  have hEq : P.originalCCZFrontierReference_nextOutside node member split tr done future raw Ω =
      D * (Ω.submatrix f f) * Dᴴ := by
    ext a b
    change (if (E (x a)).2 = raw ∧ (E (x b)).2 = raw then Ω (f a) (f b) else 0) = _
    unfold D
    rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases ha : (E (x a)).2 = raw <;> by_cases hb : (E (x b)).2 = raw <;>
      simp only [keeping,ha,hb,if_true,if_false,true_and,false_and,Matrix.submatrix_apply,Pi.star_apply,
        star_one,star_zero,one_mul,mul_one,mul_zero,zero_mul]
  rw [hEq]
  exact (hΩ.submatrix f).mul_mul_conjTranspose_same D

theorem originalFrontierReference_reindex {w n k l m dim : ℕ} {I S : Type*}
    (p : Fin k × Fin (3*7^w) ↪ Fin dim) (q : Fin l × Fin (3*7^w) ↪ Fin dim)
    (all : Fin n × Fin (3*7^w) ↪ Fin dim) (a : Fin 3 × Fin (3*7^w) ↪ Fin dim)
    (next : Fin m × Fin (3*7^w) ↪ Fin dim)
    (hSource : Disjoint (Set.range p) (Set.range q)) (hSourceSet : Set.range all = Set.range p ∪ Set.range q)
    (hNext : Disjoint (Set.range a) (Set.range q)) (hNextSet : Set.range next = Set.range a ∪ Set.range q)
    (E : Qubits dim ≃ (RegisterBasis w 3 × I × AmbientPacketReference p) × S)
    (hActive : ∀ x, (E x).1.1 = (ambientPacketBasis a x).1)
    (hOutside : ∀ x, (E x).1.2.2 = (ambientPacketBasis p x).2)
    (raw : S) [DecidableEq S]
    (Ω : Matrix (AmbientPacketReference all) (AmbientPacketReference all) ℂ)
    (X' : Matrix (AmbientPacketReference next) (AmbientPacketReference next) ℂ)
    (hX : ∀ x y : Qubits dim, X' (ambientPacketBasis next x).2 (ambientPacketBasis next y).2 =
      if (E x).2 = raw ∧ (E y).2 = raw then Ω (ambientPacketBasis all x).2 (ambientPacketBasis all y).2 else 0) :
    let D := originalCCZOutsideReferenceChart p q all
    let X := (liveReference (RegisterBasis w l) Ω).submatrix D D
    let f (x : RegisterBasis w 3 × I × AmbientPacketReference p) := (x.1,x.2.2)
    let M := (liveReference (RegisterBasis w 3) X).submatrix f f
    let fixed : Matrix S S ℂ := Matrix.of fun x y => if x = raw ∧ y = raw then 1 else 0
    (M ⊗ₖ fixed).submatrix E E =
      (liveReference (RegisterBasis w m) X').submatrix (ambientPacketBasis next) (ambientPacketBasis next) := by
  intro D X f M fixed
  refine Eq.trans ?_ (originalCCZPlacedLiveReference_split a q next hNext hNextSet X')
  ext x y
  have hCurrent (x : Qubits dim) : D (E x).1.2.2 =
      ((ambientPacketBasis q x).1,(ambientPacketBasis all x).2) :=
    (congrArg D (hOutside x)).trans (originalCCZOutsideReferenceChart_at p q all hSource hSourceSet x)
  have hFuture (x : Qubits dim) : originalCCZOutsideReferenceChart a q next (ambientPacketBasis a x).2 =
      ((ambientPacketBasis q x).1,(ambientPacketBasis next x).2) :=
    originalCCZOutsideReferenceChart_at a q next hNext hNextSet x
  simp only [M,f,X,liveReference,Matrix.kroneckerMap_apply,Matrix.submatrix_apply,hActive,hCurrent,hFuture,hX]
  by_cases h : (E x).2 = raw ∧ (E y).2 = raw <;>
    simp only [fixed,Matrix.of_apply,h,true_and,if_true,if_false,mul_one,mul_zero]

theorem oldOutside_unchanged {w n m dim : ℕ}
    (old : Fin n × Fin (3*7^w) ↪ Fin dim) (next : Fin m × Fin (3*7^w) ↪ Fin dim)
    (hSubset : Set.range next ⊆ Set.range old) (x : Qubits dim) :
    (ambientPacketBasis old ((ambientPacketBasis next).symm (0,(ambientPacketBasis next x).2))).2 =
      (ambientPacketBasis old x).2 := by
  funext j
  exact originalPlacedBankOutside_fill next x j.1 (fun h => j.2 (hSubset h))

/-- The actual reinstalled parent reference is the normalized reference
on the next original live packet chart. Previously unmeasured outside
directions and the fixed original retired basis report keep their
literal physical coordinates. -/
theorem originalCCZFrontierReference_next
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future) (raw : Reports v)
    (Ω : Matrix
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future))))
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future)))) ℂ) :
    let p := P.fullBankPlace node member
    let J := originalCCZOutsidePackets member done future node
    let q := P.originalCCZPacketPlace J
    let all := P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future))
    let fresh := originalCCZFrontierPackets member (done ++ [node]) future
    let B := ambientPacketBasis (P.originalCCZPacketPlace fresh)
    let X := (liveReference (RegisterBasis v (Fintype.card J)) Ω).submatrix
      (originalCCZOutsideReferenceChart p q all) (originalCCZOutsideReferenceChart p q all)
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let live (x : RegisterBasis v 3 × P.Passive node member) := (x.1,x.2.2)
    let Ω₀ : Matrix (RegisterBasis v 3 × P.Passive node member) _ ℂ :=
      (liveReference (RegisterBasis v 3) X).submatrix live live
    let fixed : Matrix (Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
    (Ω₀ ⊗ₖ fixed).submatrix E E =
      (liveReference (RegisterBasis v (Fintype.card fresh))
        (P.originalCCZFrontierReference_nextOutside node member split tr done future raw Ω)).submatrix B B := by
  intro p J q all fresh B X E live Ω₀ fixed
  let a := P.originalNodeDecoderActivePlace node member
  let current := ambientPacketBasis p
  let A := ambientPacketBasis all
  let next := P.originalCCZPacketPlace fresh
  let fill (x : Qubits ambient) := B.symm (0,(B x).2)
  let X' := P.originalCCZFrontierReference_nextOutside node member split tr done future raw Ω
  obtain ⟨hCur,hSep⟩ := P.originalCCZFrontierWireChart_cut member hOrder
  have hq : Set.range q = P.originalCCZPacketWires J := P.originalCCZPacketPlace_range J
  have hpq : Disjoint (Set.range p) (Set.range q) := by rw [hq]; exact hSep.symm
  have hAll : Set.range all = Set.range p ∪ Set.range q := by rw [hq]; exact hCur
  have hNext : Set.range next = Set.range a ∪ Set.range q := by
    rw [hq]
    exact P.originalCCZFrontierWireChart_next member hOrder
  have ha : Set.range a ⊆ Set.range p := by
    rw [P.fullBankPlace_range]
    rintro j ⟨⟨r,u⟩,rfl⟩
    exact ⟨node.retainedPacket member r,u,Or.inl ⟨_,rfl⟩,(P.originalNodeDecoderActivePlace_at node member r u).symm⟩
  have hNextApart : Disjoint (Set.range a) (Set.range q) := hpq.mono_left ha
  have hSubset : Set.range next ⊆ Set.range all := P.originalCCZFrontierWireChart_nextSubset member hOrder
  have hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range next :=
    P.originalCCZFrontierWireChart_retiredOutside member hOrder
  have hFill (x : Qubits ambient) (j : Fin ambient) (hj : j ∉ Set.range next) : fill x j = x j :=
    originalPlacedBankOutside_fill next x j hj
  have hA (x : Qubits ambient) : (A (fill x)).2 = (A x).2 :=
    oldOutside_unchanged all next hSubset x
  have hRaw (x : Qubits ambient) : (E (fill x)).2 = (E x).2 := by
    have hAgree : P.RetiredAgree node member (fill x) x :=
      fun z u hz => hFill x (P.place (z,u)) (hRetired z hz u)
    exact P.originalNodeRetiredParentPlacement_reports_congr node member split tr hAgree
  have hActive (x : Qubits ambient) : (E x).1.1 = (ambientPacketBasis a x).1 :=
    P.originalNodeRetiredParentPlacement_active node member split tr x
  have hEx (x : Qubits ambient) : (E x).1.2.2 = (current x).2 :=
    P.originalNodeRetiredParentPlacement_outside node member split tr x
  have hX (x y : Qubits ambient) : X' (B x).2 (B y).2 =
      if (E x).2 = raw ∧ (E y).2 = raw then Ω (A x).2 (A y).2 else 0 := by
    change (if (E (fill x)).2 = raw ∧ (E (fill y)).2 = raw then Ω (A (fill x)).2 (A (fill y)).2 else 0) = _
    rw [hA,hA,hRaw,hRaw]
  exact originalFrontierReference_reindex p q all a next hpq hAll hNextApart hNext E hActive hEx raw Ω X' hX

/-- Summing the normalized unopened basis branches of the original
retained parent consumes precisely its ciphertext reference and
places that reference in the next actual live chart. -/
theorem originalCCZFrontierReference_nextCharge {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future) (raw : Reports v)
    (Q : Matrix (Qubits n) (RegisterBasis v 3 × P.Passive node member) ℂ)
    (Ω : Matrix
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future))))
      (AmbientPacketReference (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future)))) ℂ) :
    let p := P.fullBankPlace node member
    let J := originalCCZOutsidePackets member done future node
    let q := P.originalCCZPacketPlace J
    let all := P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future))
    let fresh := originalCCZFrontierPackets member (done ++ [node]) future
    let B := ambientPacketBasis (P.originalCCZPacketPlace fresh)
    let X := (liveReference (RegisterBasis v (Fintype.card J)) Ω).submatrix
      (originalCCZOutsideReferenceChart p q all) (originalCCZOutsideReferenceChart p q all)
    let M := P.originalNodeRetiredParentAmbient node member split tr raw Q
    let D (a : Alt v) :=
      P.originalNodeRetiredParentInactiveDiagonal node member split tr raw (normalizedBasisForFrontier a)
    let Z := (liveReference (RegisterBasis v (Fintype.card fresh))
      (P.originalCCZFrontierReference_nextOutside node member split tr done future raw Ω)).submatrix B B
    (∑ a : Alt v, refMass Z (M*D a)) =
      refMass (liveReference (RegisterBasis v 3) (liveReference (Alt v) X)) Q := by
  intro p J q all fresh B X M D Z
  have hNext := P.originalCCZFrontierReference_next node member split tr hOrder raw Ω
  dsimp only at hNext
  have h := P.originalNodeFrontierParent_reference_sum node member split tr raw Q X
  dsimp only at h
  rw [hNext] at h
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


