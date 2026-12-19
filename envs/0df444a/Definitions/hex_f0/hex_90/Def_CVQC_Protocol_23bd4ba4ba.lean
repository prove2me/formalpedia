-- Prove2me | Definitions.hex_f0.hex_90.Def_CVQC_Protocol_23bd4ba4ba
-- name    : CVQC_Protocol_23bd4ba4ba
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T11:18:03.715593+00:00
-- url     : https://prove2.me/theorems/f090fb02-3937-5030-81cb-d4f70e42ba52
-- title:
--   Original Graph CCZ Common Columns
-- statement:
--   - **Original Graph CCZ Common Columns.** The CCZ clear columns coincide on two actual private rosters when both read the same decoded and discarded words on the common graph chart.
--   - **Original Graph CCZ Marginal Budget.** The graph mass budget of the retained CCZ copies on the reference roster. The labels retain each selected copy's own decoded and discarded clear rows.
--   - **Original Graph CCZ Common Budget.** Coherent side charges on each actual roster agree across the reference-to-actual chart when they come from the common master.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalGraphCCZCommonColumns](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphCCZCommonColumns.lean), [Lem_QSampVerif_ProtocolOriginalGraphCCZMarginalBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphCCZMarginalBudget.lean), [Lem_QSampVerif_ProtocolOriginalGraphCCZCommonBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphCCZCommonBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphCCZCommonColumns.lean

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

import Definitions.hex_22.hex_69.Def_CVQC_OriginalGraphPolarizedLeafTransport


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphCCZCommonColumns


set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 14500
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] preparationRosterPlans mbqcOriginalRosterCuts

private abbrev cvqcPrivate9_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate9_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate9_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev cvqcPrivate9_ResourceRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

variable {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
  {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

private theorem cvqcPrivate9_decodedWord_cast_compare {A B C : Type} (h : A = B) (k : A = C) (g : B = C)
    (a : A) (b : B) (c : C) (hb : b = cast h a) (hc : c = cast k a) : c = cast g b := by
  subst B C
  exact hc.trans hb.symm

private theorem cvqcPrivate9_rosterRows_ext {p : List MBQCCopyPlan} {a b : cvqcPrivate9_Rows p}
    (hCopy : a.1.val = b.1.val) (hRow : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  have h : a = b := Fin.ext hCopy
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hRow)

/-- The CCZ clear columns coincide on two actual private rosters when
both read the same decoded and discarded words on the common graph chart. -/
def OriginalRosterGraphCCZCommonColumnsSpec {p : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hL : p.map MBQCCopyPlan.dimensions = (cvqcPrivate9_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hR : p.map MBQCCopyPlan.dimensions = (cvqcPrivate9_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (selected : cvqcPrivate9_ResourceRows v d jobs ↪ cvqcPrivate9_Rows p) : Prop :=
  let pL := cvqcPrivate9_Plans v d bits π jobs tapes
  let pR := cvqcPrivate9_Plans v d bits π' jobs tapes'
  let rL := master.transport hL
  let rR := master.transport hR
  let eL := mbqcOriginalRosterGeometryRows hL
  let eR := mbqcOriginalRosterGeometryRows hR
  ∀ (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (hsL : ∀ a, eL (selected a) = L.originalRosterTerminalByLeaf a)
    (hsR : ∀ a, eR (selected a) = R.originalRosterTerminalByLeaf a)
    (cp : ∀ i : Fin pL.length, 0 < pL[i].shape.columns) (cq : ∀ i : Fin pR.length, 0 < pR[i].shape.columns)
    (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
    (leftL rightL : MBQCOriginalRosterCoherentSide P.n pL S 0)
    (leftR rightR : MBQCOriginalRosterCoherentSide P.n pR S 0),
    mbqcOriginalRosterGeometryCharacters hL 0 left.charge = leftL.charge →
    mbqcOriginalRosterGeometryCharacters hL 0 right.charge = rightL.charge →
    mbqcOriginalRosterGeometryCharacters hR 0 left.charge = leftR.charge →
    mbqcOriginalRosterGeometryCharacters hR 0 right.charge = rightR.charge →
    ∀ (l b : ℕ → Bool) (support : Finset (Fin p.length)) (phase : support → Fin 4)
      (word : MBQCOriginalDecodedWords master.width 0 master.count)
      (replyL : NativeFramedOutcomes rL.width rL.accepts 0 rL.count)
      (replyR : NativeFramedOutcomes rR.width rR.accepts 0 rR.count),
    (mbqcOriginalStrictRecordEquiv rL.width rL.accepts 0 rL.count replyL).val = cast (master.decodedWords_geometry hL) word →
    (mbqcOriginalStrictRecordEquiv rR.width rR.accepts 0 rR.count replyR).val = cast (master.decodedWords_geometry hR) word →
    ∀ (a : cvqcPrivate9_Drop selected → Bool) (leaf : PreparationRosterLeaf d jobs), jobs[leaf.1] = .ccz →
    L.originalRosterGraphPolarizedColumns rL (mbqcOriginalRosterGeometryCopies hL) cp leftL rightL l b support phase replyL
        (mbqcOriginalTerminalDiscardedWordsEquiv eL selected L.originalRosterTerminalByLeaf hsL a) leaf.1 leaf.2 =
      R.originalRosterGraphPolarizedColumns rR (mbqcOriginalRosterGeometryCopies hR) cq leftR rightR l b support phase replyR
        (mbqcOriginalTerminalDiscardedWordsEquiv eR selected R.originalRosterTerminalByLeaf hsR a) leaf.1 leaf.2

/-- Comparison of original CCZ clear columns through the common graph chart. -/
theorem originalRosterGraphCCZPolarizedColumn_onCommonChart {p : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hCode : π = π')
    (hL : p.map MBQCCopyPlan.dimensions = (cvqcPrivate9_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hR : p.map MBQCCopyPlan.dimensions = (cvqcPrivate9_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (selected : cvqcPrivate9_ResourceRows v d jobs ↪ cvqcPrivate9_Rows p) :
    OriginalRosterGraphCCZCommonColumnsSpec master L R hL hR selected := by
  delta OriginalRosterGraphCCZCommonColumnsSpec
  intro pL pR rL rR eL eR hSelect hsL hsR cp cq left right leftL rightL leftR rightR hlL hrL hlR hrR
    l b support phase word replyL replyR hWordL hWordR a leaf hKind
  let k := hL.symm.trans hR
  let e := mbqcOriginalRosterGeometryRows k
  have he : eL.trans e = eR := by
    apply Equiv.ext
    intro i
    exact cvqcPrivate9_rosterRows_ext rfl rfl
  have hs (i : cvqcPrivate9_ResourceRows v d jobs) :
      e (L.originalRosterTerminalByLeaf i) = R.originalRosterTerminalByLeaf i := by
    rw [← hsL i,← hsR i]
    exact congrFun (congrArg DFunLike.coe he) (selected i)
  have hChars (u : MBQCOriginalRosterCoherentSide P.n p S 0)
      (uL : MBQCOriginalRosterCoherentSide P.n pL S 0)
      (uR : MBQCOriginalRosterCoherentSide P.n pR S 0)
      (h₁ : mbqcOriginalRosterGeometryCharacters hL 0 u.charge = uL.charge)
      (h₂ : mbqcOriginalRosterGeometryCharacters hR 0 u.charge = uR.charge) :
      mbqcOriginalRosterGeometryCharacters k 0 uL.charge = uR.charge := by
    let leftE := mbqcOriginalRosterGeometryCharacters hL 0
    let crossE := mbqcOriginalRosterGeometryCharacters k 0
    let rightE := mbqcOriginalRosterGeometryCharacters hR 0
    have composed : leftE.trans crossE = rightE := mbqcOriginalRosterGeometryCharacters_trans 0 hL k
    have middle : crossE (leftE u.charge) = rightE u.charge := congrArg (fun E => E u.charge) composed
    exact ((congrArg crossE h₁.symm).trans middle).trans h₂
  let aL := mbqcOriginalTerminalDiscardedWordsEquiv eL selected L.originalRosterTerminalByLeaf hsL a
  let aR := mbqcOriginalTerminalDiscardedWordsEquiv eR selected R.originalRosterTerminalByLeaf hsR a
  have ha : mbqcOriginalTerminalDiscardedWordsEquiv e L.originalRosterTerminalByLeaf R.originalRosterTerminalByLeaf hs aL = aR := by
    have h := mbqcOriginalTerminalDiscardedWordsEquiv_trans eL e selected L.originalRosterTerminalByLeaf
      R.originalRosterTerminalByLeaf hsL hs
    have hCarry (E : cvqcPrivate9_Rows p ≃ cvqcPrivate9_Rows pR) (hE : E = eR)
        (hS : ∀ a, E (selected a) = R.originalRosterTerminalByLeaf a) :
        mbqcOriginalTerminalDiscardedWordsEquiv E selected R.originalRosterTerminalByLeaf hS a = aR := by
      subst E
      rfl
    exact (congrFun (congrArg DFunLike.coe h) a).trans (hCarry _ he _)
  let copiesL := mbqcOriginalRosterGeometryCopies hL
  let copiesR := mbqcOriginalRosterGeometryCopies hR
  have hc : copiesL.trans (mbqcOriginalRosterGeometryCopies k) = copiesR := by
    apply Equiv.ext
    intro i
    exact Fin.ext rfl
  have chargeL : mbqcOriginalRosterGeometryCharacters k 0 leftL.charge = leftR.charge :=
    hChars left leftL leftR hlL hlR
  have chargeR : mbqcOriginalRosterGeometryCharacters k 0 rightL.charge = rightR.charge :=
    hChars right rightL rightR hrL hrR
  have bridge (r : MBQCOriginalRankedGraphRecord P pR S cap start) (h : rL.transport k = r)
      (g : MBQCOriginalDecodedWords master.width 0 master.count = MBQCOriginalDecodedWords r.width 0 r.count)
      (reply : NativeFramedOutcomes r.width r.accepts 0 r.count)
      (hWord : (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count reply).val = cast g word) :
      L.originalRosterGraphPolarizedColumns rL copiesL cp leftL rightL l b support phase replyL aL leaf.1 leaf.2 =
        R.originalRosterGraphPolarizedColumns r copiesR cq leftR rightR l b support phase reply aR leaf.1 leaf.2 := by
    subst r
    have hWord' := cvqcPrivate9_decodedWord_cast_compare (master.decodedWords_geometry hL) g (rL.decodedWords_geometry k)
      word _ _ hWordL hWord
    have hLeaf := L.originalRosterGraphCCZPolarizedColumn_transport R hCode k hSelect hs leaf hKind rL copiesL cp cq
      leftL rightL leftR rightR chargeL chargeR
      l b support phase replyL reply hWord' aL
    exact hLeaf.trans (congrArg₂
      (fun E z => R.originalRosterGraphPolarizedColumns (rL.transport k) E cq leftR rightR l b support phase reply z
        leaf.1 leaf.2) hc ha)
  exact bridge rR (master.transport_trans hL k) (master.decodedWords_geometry hR) replyR hWordR

/-- The original CCZ graph faults on the master record are common to
all private rosters in the same disclosed selection. -/
theorem originalRosterGraphCCZFault_onCommonChart {p : List MBQCCopyPlan} {K : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hL : p.map MBQCCopyPlan.dimensions = (cvqcPrivate9_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hR : p.map MBQCCopyPlan.dimensions = (cvqcPrivate9_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (marks : Finset (Fin K)) :
    L.originalRosterGraphCCZFault marks (master.transport hL).pauli =
      R.originalRosterGraphCCZFault marks (master.transport hR).pauli := by
  let k := hL.symm.trans hR
  have h := L.originalRosterGraphCCZFault_of_selection R hSelect marks (master.transport hL).pauli
  have hPauli : mbqcOriginalRosterGeometryPauli k (master.transport hL).pauli =
      (master.transport hR).pauli :=
    congrArg (fun r : MBQCOriginalRankedGraphRecord P (cvqcPrivate9_Plans v d bits π' jobs tapes') S cap start => r.pauli)
      (master.transport_trans hL k)
  exact h.trans (congrArg (R.originalRosterGraphCCZFault marks) hPauli)

/-- The original Four graph faults on the master record are common to
all private rosters in the same disclosed selection. -/
theorem originalRosterGraphFourFault_onCommonChart {p : List MBQCCopyPlan} {K : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hL : p.map MBQCCopyPlan.dimensions = (cvqcPrivate9_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hR : p.map MBQCCopyPlan.dimensions = (cvqcPrivate9_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (marks : Finset (Fin K)) :
    L.originalRosterGraphFourFault marks (master.transport hL).pauli =
      R.originalRosterGraphFourFault marks (master.transport hR).pauli := by
  let k := hL.symm.trans hR
  have h := L.originalRosterGraphFourFault_of_selection R hSelect k marks (master.transport hL).pauli
  have hPauli : mbqcOriginalRosterGeometryPauli k (master.transport hL).pauli =
      (master.transport hR).pauli :=
    congrArg (fun r : MBQCOriginalRankedGraphRecord P (cvqcPrivate9_Plans v d bits π' jobs tapes') S cap start => r.pauli)
      (master.transport_trans hL k)
  exact h.trans (congrArg (R.originalRosterGraphFourFault marks) hPauli)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphCCZMarginalBudget


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] preparationRosterPlans mbqcOriginalRosterCuts

private abbrev cvqcPrivate10_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate10_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate10_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
  {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] {cap start : ℕ}

/-- The graph mass budget of the retained CCZ copies on the reference roster.
The labels retain each selected copy's own decoded and discarded clear rows. -/
def originalRosterGraphCCZBudget
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate10_Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length)
    (u : ∀ i, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
    (z : ∀ i : {i : J // copies i ∈ R.originalRosterGraphCCZCopies}, r.GraphCopyClearLabel R.originalRosterTerminalByLeaf (copies i.val)) : ℝ :=
  graphCopyClearMarginal (fun i => copies i ∈ R.originalRosterGraphCCZCopies)
    (fun i => r.graphCopyClearProjection R.originalRosterTerminalByLeaf (copies i)) (fun i x => ‖(u i).ofLp x‖^2) z

theorem originalRosterGraphCCZBudget_nonneg_sum_le
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate10_Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length)
    (u : ∀ i, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1) :
    (∀ z, 0 ≤ R.originalRosterGraphCCZBudget r copies u z) ∧ (∑ z, R.originalRosterGraphCCZBudget r copies u z) ≤ 1 := by
  constructor
  · intro z
    unfold originalRosterGraphCCZBudget graphCopyClearMarginal
    exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun x _ => by
      split <;> first | exact sq_nonneg _ | exact le_rfl
  · unfold originalRosterGraphCCZBudget
    let mass (i : J) (x : r.RecordedCopyBasis (copies i)) := ‖(u i).ofLp x‖^2
    have hNorm (i : J) : (∑ x, mass i x) ≤ 1 := by
      have he : ‖u i‖^2 = ∑ x, mass i x := PiLp.norm_sq_eq_of_L2 _ (u i)
      rw [← he]
      nlinarith [hu i,norm_nonneg (u i)]
    have hSum := graphCopyClearMarginal_sum_le (fun i => copies i ∈ R.originalRosterGraphCCZCopies)
      (fun i => r.graphCopyClearProjection R.originalRosterTerminalByLeaf (copies i)) mass (fun i x => sq_nonneg ‖(u i).ofLp x‖) hNorm
    refine (le_of_eq ?_).trans hSum
    exact Finset.sum_congr (by ext x; simp only [Finset.mem_univ]) fun _ _ => rfl

/-- Reindex each private graph row's retained prefix on a reference roster of
the same physical code. The inherited gates contribute at most that roster's
CCZ budget, even when graph records on omitted copies change. -/
def OriginalRosterGraphCCZBudgetTransportSpec
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (cvqcPrivate10_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate10_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate10_Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length, 0 < (cvqcPrivate10_Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (cvqcPrivate10_Plans v d bits π' jobs tapes').length, 0 < (cvqcPrivate10_Plans v d bits π' jobs tapes')[i].shape.columns)
    (t : MBQCOriginalRankedGraphRecord P (cvqcPrivate10_Plans v d bits π' jobs tapes') S cap start)
    (e : J ≃ Fin (cvqcPrivate10_Plans v d bits π' jobs tapes').length) : Prop :=
  let p := cvqcPrivate10_Plans v d bits π jobs tapes
  let q := cvqcPrivate10_Plans v d bits π' jobs tapes'
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  let _ : Fintype (cvqcPrivate10_Drop s') := Fintype.ofFinite _
  let _ : DecidableEq (cvqcPrivate10_Drop s') := Classical.decEq _
  ∀ (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
      (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0),
    mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge →
    mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge →
    ∀ (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
      (keep : NativeFramedOutcomes t.width t.accepts 0 t.count → Prop),
    let u := copywisePolarizedVector support (fun i => r.copyVector cp l left (copies i)) (fun i => r.copyVector cp b right (copies i)) phase
    let u' := copywisePolarizedVector support (fun i => t.copyVector cq l left' (e i)) (fun i => t.copyVector cq b right' (e i)) phase
    ∀ (ht : r.transport h = t) (he : copies.trans (mbqcOriginalRosterGeometryCopies h) = e),
    let label (dec : MBQCOriginalDecodedWords t.width 0 t.count) (a : cvqcPrivate10_Drop s' → Bool) (i : {i : J // copies i ∈ L.originalRosterGraphCCZCopies}) :=
      (r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).symm
        (cast (congrArg₂ (fun T i => T.GraphCopyClearLabel s' i) ht.symm
          (congrArg (fun E : J ≃ Fin q.length => E i.val) he.symm)) (t.graphCopyClearLabelOf s' dec a (e i.val)))
    ∀ z : ∀ i : {i : J // copies i ∈ L.originalRosterGraphCCZCopies}, r.GraphCopyClearLabel s (copies i.val),
      (∑ dec : MBQCOriginalDecodedWords t.width 0 t.count, ∑ a : cvqcPrivate10_Drop s' → Bool,
        if label dec a = z then t.recordedTensorGatedClearMass e s' keep u' dec a else 0) ≤
        L.originalRosterGraphCCZBudget r copies u z

theorem originalRosterGraphCCZBudget_transport
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hCode : π = π')
    (h : (cvqcPrivate10_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate10_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate10_Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length, 0 < (cvqcPrivate10_Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (cvqcPrivate10_Plans v d bits π' jobs tapes').length, 0 < (cvqcPrivate10_Plans v d bits π' jobs tapes')[i].shape.columns)
    (t : MBQCOriginalRankedGraphRecord P (cvqcPrivate10_Plans v d bits π' jobs tapes') S cap start)
    (e : J ≃ Fin (cvqcPrivate10_Plans v d bits π' jobs tapes').length) :
    OriginalRosterGraphCCZBudgetTransportSpec L R h hs r copies cp cq t e := by
  delta OriginalRosterGraphCCZBudgetTransportSpec
  intro p q s s' _ _ left right left' right' hl hr l b support phase keep u u' ht he
  subst t e
  let t := r.transport h
  let e := copies.trans (mbqcOriginalRosterGeometryCopies h)
  intro label z
  let retained (i : J) := copies i ∈ L.originalRosterGraphCCZCopies
  have hNorm (i : J) : ‖u' i‖ ≤ 1 :=
    t.polarizedRecordedCopyVector_norm_le e cq left' right' l b support phase i
  have hCopies (i : {i // retained i}) := L.originalRosterGraphCCZCopies_plan R hCode hSelect h (copies i.val) i.property
  have hBudget := r.realPolarizedGraphMarginal_transport h copies s s' hs cp cq retained
    (fun i => (hCopies i).2) (fun i => (hCopies i).1) left right left' right' hl hr l b support phase z
  change L.originalRosterGraphCCZBudget r copies u z = _ at hBudget
  let z' (i : {i // retained i}) := r.graphCopyClearLabel_geometry h s s' hs (copies i.val) (z i)
  have hMass := t.recordedTensorGatedClearMass_marginal_le e s' keep u' hNorm retained z'
  have hLabel (dec : MBQCOriginalDecodedWords t.width 0 t.count) (a : cvqcPrivate10_Drop s' → Bool) :
      label dec a = z ↔ ∀ i : {i // retained i}, t.graphCopyClearLabelOf s' dec a (e i.val) = z' i := by
    constructor
    · intro he i
      exact ((r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).apply_symm_apply _).symm.trans
        (congrArg (r.graphCopyClearLabel_geometry h s s' hs (copies i.val)) (congrFun he i))
    · intro ha
      funext i
      exact (congrArg (r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).symm (ha i)).trans
        ((r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).symm_apply_apply (z i))
  simp only [hLabel]
  refine (le_of_eq ?_).trans (hMass.trans_eq hBudget.symm)
  refine Finset.sum_congr rfl fun dec _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ∀ i : {i // retained i}, t.graphCopyClearLabelOf s' dec a (e i.val) = z' i
  · simp only [if_pos ha,t,e]
  · simp only [if_neg ha]

/-- Fixing a retained physical copy's reported and omitted clear rows fixes
the original gated product's selected CCZ column. -/
def OriginalRosterGraphCCZGatedLocalSpec
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (cvqcPrivate10_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate10_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate10_Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length, 0 < (cvqcPrivate10_Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (cvqcPrivate10_Plans v d bits π' jobs tapes').length, 0 < (cvqcPrivate10_Plans v d bits π' jobs tapes')[i].shape.columns) : Prop :=
  let t := r.transport h
  let e := copies.trans (mbqcOriginalRosterGeometryCopies h)
  let p := cvqcPrivate10_Plans v d bits π jobs tapes
  let q := cvqcPrivate10_Plans v d bits π' jobs tapes'
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  ∀ (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
      (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0),
    mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge →
    mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge →
    ∀ (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
      (dl : MBQCOriginalDecodedWords r.width 0 r.count) (dr : MBQCOriginalDecodedWords t.width 0 t.count)
      (al : cvqcPrivate10_Drop s → Bool) (ar : cvqcPrivate10_Drop s' → Bool),
    let u := copywisePolarizedVector support (fun i => r.copyVector cp l left (copies i)) (fun i => r.copyVector cp b right (copies i)) phase
    let u' := copywisePolarizedVector support (fun i => t.copyVector cq l left' (e i)) (fun i => t.copyVector cq b right' (e i)) phase
    (∀ i : {i : J // copies i ∈ L.originalRosterGraphCCZCopies}, r.graphCopyClearLabelOf s dl al (copies i.val) =
      (r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).symm (t.graphCopyClearLabelOf s' dr ar (e i.val))) →
    ∀ leaf : PreparationRosterLeaf d jobs, jobs[leaf.1] = .ccz →
      (L.originalRosterGraphGatedSliceProduct r copies u dl al).1 leaf.1 leaf.2 =
        (R.originalRosterGraphGatedSliceProduct t e u' dr ar).1 leaf.1 leaf.2

omit [Fintype J] in
theorem originalRosterGraphCCZGatedColumn_onLocalLabel
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hCode : π = π')
    (h : (cvqcPrivate10_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate10_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate10_Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length, 0 < (cvqcPrivate10_Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (cvqcPrivate10_Plans v d bits π' jobs tapes').length, 0 < (cvqcPrivate10_Plans v d bits π' jobs tapes')[i].shape.columns) :
    OriginalRosterGraphCCZGatedLocalSpec L R h hs r copies cp cq := by
  delta OriginalRosterGraphCCZGatedLocalSpec
  intro t e p q s s' left right left' right' hl hr l b support phase dl dr al ar u u' hLocal leaf hKind
  let i := L.originalRosterLeafCopyEmbedding leaf
  have hi : i ∈ L.originalRosterGraphCCZCopies := ⟨leaf,hKind,rfl⟩
  have hCopy : copies (copies.symm i) = i := copies.apply_symm_apply i
  let j : {j : J // copies j ∈ L.originalRosterGraphCCZCopies} := ⟨copies.symm i,hCopy.symm ▸ hi⟩
  have hLocal' := hLocal j
  change r.graphCopyClearLabelOf s dl al (copies (copies.symm i)) =
    (r.graphCopyClearLabel_geometry h s s' hs (copies (copies.symm i))).symm
      (t.graphCopyClearLabelOf s' dr ar (mbqcOriginalRosterGeometryCopies h (copies (copies.symm i)))) at hLocal'
  rw [hCopy] at hLocal'
  let he := r.graphCopyClearLabel_geometry h s s' hs i
  have hLabel : he (r.graphCopyClearLabelOf s dl al i) = t.graphCopyClearLabelOf s' dr ar (mbqcOriginalRosterGeometryCopies h i) :=
    (congrArg he hLocal').trans (he.apply_symm_apply _)
  have eq := originalRosterCCZColumn_onLocalLabel L R hCode h hSelect hs leaf hKind r copies cp cq
  exact eq left right left' right' hl hr l b support phase dl dr al ar hLabel

omit [Fintype J] [DecidableEq J] in
/-- Every local label of the transported record has a representative on the
reference record's full decoded-and-discarded chart. -/
theorem originalRosterGraphCCZLabel_reference
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (cvqcPrivate10_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate10_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate10_Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (cvqcPrivate10_Plans v d bits π jobs tapes).length) :
    let t := r.transport h
    let e := copies.trans (mbqcOriginalRosterGeometryCopies h)
    let s := L.originalRosterTerminalByLeaf
    let s' := R.originalRosterTerminalByLeaf
    ∀ (dr : MBQCOriginalDecodedWords t.width 0 t.count) (ar : cvqcPrivate10_Drop s' → Bool),
    ∃ (dl : MBQCOriginalDecodedWords r.width 0 r.count) (al : cvqcPrivate10_Drop s → Bool),
      ∀ i : J, r.graphCopyClearLabelOf s dl al (copies i) =
        (r.graphCopyClearLabel_geometry h s s' hs (copies i)).symm (t.graphCopyClearLabelOf s' dr ar (e i)) := by
  intro t e s s' dr ar
  let decoded := Equiv.cast (r.decodedWords_geometry h)
  let discarded := mbqcOriginalTerminalDiscardedWordsEquiv (mbqcOriginalRosterGeometryRows h) s s' hs
  let dl := decoded.symm dr
  let al := discarded.symm ar
  refine ⟨dl,al,fun i => ?_⟩
  have hLabel := r.graphCopyClearLabelOf_geometry h s s' hs dl al (copies i)
  change r.graphCopyClearLabel_geometry h s s' hs (copies i) (r.graphCopyClearLabelOf s dl al (copies i)) =
    t.graphCopyClearLabelOf s' (decoded dl) (discarded al) (e i) at hLabel
  rw [decoded.apply_symm_apply,discarded.apply_symm_apply] at hLabel
  let E := r.graphCopyClearLabel_geometry h s s' hs (copies i)
  exact (E.symm_apply_apply _).symm.trans (congrArg E.symm hLabel)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphCCZCommonBudget


set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] preparationRosterPlans mbqcOriginalRosterCuts

private abbrev cvqcPrivate11_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate11_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate11_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev cvqcPrivate11_ResourceRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

variable {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
  {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] {cap start : ℕ}
  {p : List MBQCCopyPlan}

private abbrev cvqcPrivate11_PL := cvqcPrivate11_Plans v d bits π jobs tapes
private abbrev cvqcPrivate11_PR := cvqcPrivate11_Plans v d bits π' jobs tapes'
variable (master : MBQCOriginalRankedGraphRecord P p S cap start)
variable (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
variable (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
variable (hL : p.map MBQCCopyPlan.dimensions = (cvqcPrivate11_PL (v := v) (d := d) (bits := bits) (π := π) (jobs := jobs) (tapes := tapes)).map MBQCCopyPlan.dimensions)
variable (hR : p.map MBQCCopyPlan.dimensions = (cvqcPrivate11_PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')).map MBQCCopyPlan.dimensions)
variable (selected : cvqcPrivate11_ResourceRows v d jobs ↪ cvqcPrivate11_Rows p)
variable (hsL : ∀ a, mbqcOriginalRosterGeometryRows hL (selected a) = L.originalRosterTerminalByLeaf a)
variable (hsR : ∀ a, mbqcOriginalRosterGeometryRows hR (selected a) = R.originalRosterTerminalByLeaf a)
variable (copies : J ≃ Fin p.length)

private abbrev cvqcPrivate11_refRecord := master.transport hL
private abbrev cvqcPrivate11_actualRecord := master.transport hR
private abbrev cvqcPrivate11_cross := hL.symm.trans hR
private abbrev cvqcPrivate11_refCopies := copies.trans (mbqcOriginalRosterGeometryCopies hL)
private abbrev cvqcPrivate11_actualCopies := copies.trans (mbqcOriginalRosterGeometryCopies hR)
private abbrev cvqcPrivate11_retainedIndex :=
  {i : J // cvqcPrivate11_refCopies hL copies i ∈ L.originalRosterGraphCCZCopies}

private theorem cvqcPrivate11_crossed_record : (cvqcPrivate11_refRecord master hL).transport (cvqcPrivate11_cross hL hR) = cvqcPrivate11_actualRecord master hR :=
  master.transport_trans hL (cvqcPrivate11_cross hL hR)

omit [Fintype J] [DecidableEq J] in
private theorem cvqcPrivate11_crossed_copies :
    (cvqcPrivate11_refCopies hL copies).trans (mbqcOriginalRosterGeometryCopies (cvqcPrivate11_cross hL hR)) = cvqcPrivate11_actualCopies hR copies := by
  apply Equiv.ext
  intro i
  exact Fin.ext rfl

private theorem cvqcPrivate11_rosterRows_ext {p' : List MBQCCopyPlan} {a b : cvqcPrivate11_Rows p'}
    (hCopy : a.1.val = b.1.val) (hRow : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  have h : a = b := Fin.ext hCopy
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hRow)

include hsL hsR in
private theorem cvqcPrivate11_crossed_selection (a : cvqcPrivate11_ResourceRows v d jobs) :
    mbqcOriginalRosterGeometryRows (cvqcPrivate11_cross hL hR) (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a := by
  rw [← hsL a,← hsR a]
  exact cvqcPrivate11_rosterRows_ext rfl rfl

omit [Fintype S] [DecidableEq S] in
/-- Coherent side charges on each actual roster agree across the
reference-to-actual chart when they come from the common master. -/
theorem originalRosterGraphCCZCharges_onCommonChart {q t : List MBQCCopyPlan} {n : ℕ}
    (geoL : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (geoR : p.map MBQCCopyPlan.dimensions = t.map MBQCCopyPlan.dimensions)
    (common : MBQCOriginalRosterCoherentSide n p S 0)
    (sideL : MBQCOriginalRosterCoherentSide n q S 0)
    (sideR : MBQCOriginalRosterCoherentSide n t S 0)
    (hChargeL : mbqcOriginalRosterGeometryCharacters geoL 0 common.charge = sideL.charge)
    (hChargeR : mbqcOriginalRosterGeometryCharacters geoR 0 common.charge = sideR.charge) :
    mbqcOriginalRosterGeometryCharacters (geoL.symm.trans geoR) 0 sideL.charge = sideR.charge := by
  let chartL := mbqcOriginalRosterGeometryCharacters geoL 0
  let chartR := mbqcOriginalRosterGeometryCharacters geoR 0
  let chart := mbqcOriginalRosterGeometryCharacters (geoL.symm.trans geoR) 0
  have hChart : chartL.trans chart = chartR := mbqcOriginalRosterGeometryCharacters_trans 0 geoL (geoL.symm.trans geoR)
  exact (congrArg chart hChargeL.symm).trans ((congrArg (fun e => e common.charge) hChart).trans hChargeR)

/-- The original target-side decoded and omitted clear rows determine a
label on the reference chart containing exactly the retained CCZ copies. -/
def originalRosterGraphCCZCommonLabel
    (decoded : MBQCOriginalDecodedWords (cvqcPrivate11_actualRecord master hR).width 0 (cvqcPrivate11_actualRecord master hR).count)
    (discarded : cvqcPrivate11_Drop R.originalRosterTerminalByLeaf → Bool)
    (i : cvqcPrivate11_retainedIndex L hL copies) :
    (cvqcPrivate11_refRecord master hL).GraphCopyClearLabel L.originalRosterTerminalByLeaf (cvqcPrivate11_refCopies hL copies i.val) :=
  let r := cvqcPrivate11_refRecord master hL
  let t := cvqcPrivate11_actualRecord master hR
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  let k := cvqcPrivate11_cross hL hR
  let e' := cvqcPrivate11_actualCopies hR copies
  let e := cvqcPrivate11_refCopies hL copies
  (r.graphCopyClearLabel_geometry k s s' (cvqcPrivate11_crossed_selection L R hL hR selected hsL hsR) (e i.val)).symm
    (cast (congrArg₂ (fun T j => T.GraphCopyClearLabel s' j) (cvqcPrivate11_crossed_record master hL hR).symm
      (congrArg (fun E => E i.val) (cvqcPrivate11_crossed_copies hL hR copies).symm))
      (t.graphCopyClearLabelOf s' decoded discarded (e' i.val)))

omit [Fintype J] [DecidableEq J] in
/-- Reconstruct a full reference decoded-and-discarded pair for a local
label from any actual row on the common master chart. -/
theorem originalRosterGraphCCZLabelReference_onCommonChart
    (decoded : MBQCOriginalDecodedWords (cvqcPrivate11_actualRecord master hR).width 0 (cvqcPrivate11_actualRecord master hR).count)
    (discarded : cvqcPrivate11_Drop R.originalRosterTerminalByLeaf → Bool) :
    ∃ dr : MBQCOriginalDecodedWords (cvqcPrivate11_refRecord master hL).width 0 (cvqcPrivate11_refRecord master hL).count,
      ∃ ar : cvqcPrivate11_Drop L.originalRosterTerminalByLeaf → Bool,
        (fun i : cvqcPrivate11_retainedIndex L hL copies => (cvqcPrivate11_refRecord master hL).graphCopyClearLabelOf
          L.originalRosterTerminalByLeaf dr ar (cvqcPrivate11_refCopies hL copies i.val)) =
        originalRosterGraphCCZCommonLabel master L R hL hR selected hsL hsR copies decoded discarded := by
  let r := cvqcPrivate11_refRecord master hL
  let e := cvqcPrivate11_refCopies hL copies
  let k := cvqcPrivate11_cross hL hR
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  let hs := cvqcPrivate11_crossed_selection L R hL hR selected hsL hsR
  have hLabel (t : MBQCOriginalRankedGraphRecord P (cvqcPrivate11_PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')) S cap start)
      (et : J ≃ Fin (cvqcPrivate11_PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')).length)
      (ht : r.transport k = t) (he : e.trans (mbqcOriginalRosterGeometryCopies k) = et)
      (d' : MBQCOriginalDecodedWords t.width 0 t.count) (a' : cvqcPrivate11_Drop s' → Bool) :
      ∃ d0 : MBQCOriginalDecodedWords r.width 0 r.count, ∃ a0 : cvqcPrivate11_Drop s → Bool,
        ∀ i : cvqcPrivate11_retainedIndex L hL copies,
          r.graphCopyClearLabelOf s d0 a0 (e i.val) =
            (r.graphCopyClearLabel_geometry k s s' hs (e i.val)).symm
              (cast (congrArg₂ (fun T j => T.GraphCopyClearLabel s' j) ht.symm
                (congrArg (fun E => E i.val) he.symm)) (t.graphCopyClearLabelOf s' d' a' (et i.val))) := by
    subst t et
    obtain ⟨d0,a0,h⟩ := originalRosterGraphCCZLabel_reference L R k hs r e d' a'
    exact ⟨d0,a0,fun i => h i.val⟩
  obtain ⟨d0,a0,h⟩ := hLabel _ _ (cvqcPrivate11_crossed_record master hL hR) (cvqcPrivate11_crossed_copies hL hR copies) decoded discarded
  exact ⟨d0,a0,funext h⟩

variable (hCode : π = π')
variable (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
variable (cp : ∀ i : Fin (cvqcPrivate11_PL (v := v) (d := d) (bits := bits) (π := π) (jobs := jobs) (tapes := tapes)).length,
  0 < (cvqcPrivate11_PL (v := v) (d := d) (bits := bits) (π := π) (jobs := jobs) (tapes := tapes))[i].shape.columns)
variable (cq : ∀ i : Fin (cvqcPrivate11_PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')).length,
  0 < (cvqcPrivate11_PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes'))[i].shape.columns)
variable (left right : MBQCOriginalRosterCoherentSide P.n (cvqcPrivate11_PL (v := v) (d := d) (bits := bits) (π := π) (jobs := jobs) (tapes := tapes)) S 0)
variable (left' right' : MBQCOriginalRosterCoherentSide P.n (cvqcPrivate11_PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')) S 0)
variable (hl : mbqcOriginalRosterGeometryCharacters (cvqcPrivate11_cross hL hR) 0 left.charge = left'.charge)
variable (hr : mbqcOriginalRosterGeometryCharacters (cvqcPrivate11_cross hL hR) 0 right.charge = right'.charge)
variable (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)

private abbrev cvqcPrivate11_refVector :=
  copywisePolarizedVector support (fun i => (cvqcPrivate11_refRecord master hL).copyVector cp l left (cvqcPrivate11_refCopies hL copies i))
    (fun i => (cvqcPrivate11_refRecord master hL).copyVector cp b right (cvqcPrivate11_refCopies hL copies i)) phase

private abbrev cvqcPrivate11_actualVector :=
  copywisePolarizedVector support (fun i => (cvqcPrivate11_actualRecord master hR).copyVector cq l left' (cvqcPrivate11_actualCopies hR copies i))
    (fun i => (cvqcPrivate11_actualRecord master hR).copyVector cq b right' (cvqcPrivate11_actualCopies hR copies i)) phase

include hCode hSelect hl hr in
/-- The sum of all admitted fine graph rows with a common retained
label is bounded by the same reference-roster CCZ budget. -/
theorem originalRosterGraphCCZBudget_onCommonChart
    (keep : NativeFramedOutcomes (cvqcPrivate11_actualRecord master hR).width (cvqcPrivate11_actualRecord master hR).accepts 0 (cvqcPrivate11_actualRecord master hR).count → Prop)
    (z : ∀ i : cvqcPrivate11_retainedIndex L hL copies, (cvqcPrivate11_refRecord master hL).GraphCopyClearLabel L.originalRosterTerminalByLeaf (cvqcPrivate11_refCopies hL copies i.val)) :
    let t := cvqcPrivate11_actualRecord master hR
    let e := cvqcPrivate11_actualCopies hR copies
    let u := cvqcPrivate11_refVector master hL copies cp left right l b support phase
    let u' := cvqcPrivate11_actualVector master hR copies cq left' right' l b support phase
    let _ : Fintype (cvqcPrivate11_Drop R.originalRosterTerminalByLeaf) := Fintype.ofFinite _
    let _ : DecidableEq (cvqcPrivate11_Drop R.originalRosterTerminalByLeaf) := Classical.decEq _
    (∑ dr : MBQCOriginalDecodedWords t.width 0 t.count, ∑ ar : cvqcPrivate11_Drop R.originalRosterTerminalByLeaf → Bool,
      if originalRosterGraphCCZCommonLabel master L R hL hR selected hsL hsR copies dr ar = z
      then t.recordedTensorGatedClearMass e R.originalRosterTerminalByLeaf keep u' dr ar else 0) ≤
      L.originalRosterGraphCCZBudget (cvqcPrivate11_refRecord master hL) (cvqcPrivate11_refCopies hL copies) u z := by
  exact originalRosterGraphCCZBudget_transport L R hCode (cvqcPrivate11_cross hL hR) hSelect (cvqcPrivate11_crossed_selection L R hL hR selected hsL hsR)
    (cvqcPrivate11_refRecord master hL) (cvqcPrivate11_refCopies hL copies) cp cq (cvqcPrivate11_actualRecord master hR) (cvqcPrivate11_actualCopies hR copies)
    left right left' right' hl hr l b support phase keep (cvqcPrivate11_crossed_record master hL hR) (cvqcPrivate11_crossed_copies hL hR copies) z

omit [Fintype J] in
include hCode hSelect hl hr in
/-- Once the actual and reference decoded-and-discarded rows give the
same retained label, their selected gated CCZ column agrees. -/
theorem originalRosterGraphCCZGatedColumn_onCommonChart
    (dl : MBQCOriginalDecodedWords (cvqcPrivate11_refRecord master hL).width 0 (cvqcPrivate11_refRecord master hL).count)
    (dr : MBQCOriginalDecodedWords (cvqcPrivate11_actualRecord master hR).width 0 (cvqcPrivate11_actualRecord master hR).count)
    (al : cvqcPrivate11_Drop L.originalRosterTerminalByLeaf → Bool) (ar : cvqcPrivate11_Drop R.originalRosterTerminalByLeaf → Bool)
    (hLabels : (fun i : cvqcPrivate11_retainedIndex L hL copies => (cvqcPrivate11_refRecord master hL).graphCopyClearLabelOf
      L.originalRosterTerminalByLeaf dl al (cvqcPrivate11_refCopies hL copies i.val)) =
        originalRosterGraphCCZCommonLabel master L R hL hR selected hsL hsR copies dr ar)
    (leaf : PreparationRosterLeaf d jobs) (hKind : jobs[leaf.1] = .ccz) :
    (L.originalRosterGraphGatedSliceProduct (cvqcPrivate11_refRecord master hL) (cvqcPrivate11_refCopies hL copies)
      (cvqcPrivate11_refVector master hL copies cp left right l b support phase) dl al).1 leaf.1 leaf.2 =
    (R.originalRosterGraphGatedSliceProduct (cvqcPrivate11_actualRecord master hR) (cvqcPrivate11_actualCopies hR copies)
      (cvqcPrivate11_actualVector master hR copies cq left' right' l b support phase) dr ar).1 leaf.1 leaf.2 := by
  let r := cvqcPrivate11_refRecord master hL
  let e := cvqcPrivate11_refCopies hL copies
  let k := cvqcPrivate11_cross hL hR
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  let hs := cvqcPrivate11_crossed_selection L R hL hR selected hsL hsR
  let u := cvqcPrivate11_refVector master hL copies cp left right l b support phase
  have hColumn (t : MBQCOriginalRankedGraphRecord P (cvqcPrivate11_PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')) S cap start)
      (et : J ≃ Fin (cvqcPrivate11_PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')).length)
      (ht : r.transport k = t) (he : e.trans (mbqcOriginalRosterGeometryCopies k) = et)
      (d' : MBQCOriginalDecodedWords t.width 0 t.count) (a' : cvqcPrivate11_Drop s' → Bool)
      (hLocal : ∀ i : cvqcPrivate11_retainedIndex L hL copies,
        r.graphCopyClearLabelOf s dl al (e i.val) =
          (r.graphCopyClearLabel_geometry k s s' hs (e i.val)).symm
            (cast (congrArg₂ (fun T j => T.GraphCopyClearLabel s' j) ht.symm
              (congrArg (fun E => E i.val) he.symm)) (t.graphCopyClearLabelOf s' d' a' (et i.val)))) :
      let u' := copywisePolarizedVector support (fun i => t.copyVector cq l left' (et i))
        (fun i => t.copyVector cq b right' (et i)) phase
      (L.originalRosterGraphGatedSliceProduct r e u dl al).1 leaf.1 leaf.2 =
        (R.originalRosterGraphGatedSliceProduct t et u' d' a').1 leaf.1 leaf.2 := by
    subst t et
    exact originalRosterGraphCCZGatedColumn_onLocalLabel L R hCode k hSelect hs r e cp cq
      left right left' right' hl hr l b support phase dl d' al a' hLocal leaf hKind
  exact hColumn _ _ (cvqcPrivate11_crossed_record master hL hR) (cvqcPrivate11_crossed_copies hL hR copies) dr ar (fun i => congrFun hLabels i)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end


