-- Prove2me | Definitions.hex_e3.hex_7d.Def_CVQC_OriginalGraphSelectedLeafMarginals
-- name    : CVQC_OriginalGraphSelectedLeafMarginals
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:33:51.077909+00:00
-- url     : https://prove2.me/theorems/e37d8a5c-89d7-57eb-9d80-79a439afd686
-- title:
--   Original Graph Selected Column Transport
-- statement:
--   - **Original Graph Selected Column Transport.** Comparing the clear factor on one physical selected copy compares its entire original leaf column at the same omitted clear word.
--   - **Original Graph CCZ Leaf Marginal.** The selected CCZ column reads a local real-copy amplitude on the chronological decoded word and the original omitted clear rows.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalGraphSelectedColumnTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphSelectedColumnTransport.lean), [Lem_QSampVerif_ProtocolOriginalGraphCCZLeafMarginal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphCCZLeafMarginal.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphSelectedColumnTransport.lean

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

import Definitions.hex_5f.hex_62.Def_CVQC_Protocol_6b1b2e9dd7
import Definitions.hex_34.hex_80.Def_CVQC_FourState_2bb01c8d72
import Definitions.hex_8b.hex_e0.Def_CVQC_Protocol_b3b7efe3e3
import Definitions.hex_04.hex_26.Def_CVQC_Protocol_61dfe53b40
import Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768
import Definitions.hex_05.hex_a4.Def_CVQC_Protocol_72fbdd92c0
import Definitions.hex_b1.hex_1c.Def_CVQC_GraphState_d9ad512927
import Definitions.hex_64.hex_c0.Def_CVQC_GraphState_3602eadd87
import Definitions.hex_07.hex_ca.Def_CVQC_GraphState_93a5c07088
import Definitions.hex_cd.hex_c9.Def_CVQC_GraphState_6b04a4f783
import Definitions.hex_be.hex_f1.Def_CVQC_OriginalFourDisclosureAndReference


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphSelectedColumnTransport


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate6_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate6_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate6_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

private theorem cvqcPrivate6_rows_eq {p : List MBQCCopyPlan} (x y : cvqcPrivate6_Rows p)
    (hCopy : x.1.val = y.1.val) (hRow : x.2.val = y.2.val) : x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  obtain rfl := Fin.ext hCopy
  exact congrArg (Sigma.mk i) (Fin.ext hRow)

/-- Comparing the clear factor on one physical selected copy compares
its entire original leaf column at the same omitted clear word. -/
theorem originalRosterGraphRecordColumn_transport
    {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (cvqcPrivate6_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate6_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelected : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (a : PreparationRosterLeaf d jobs)
    (hCopy : mbqcOriginalRosterGeometryCopies h (L.originalRosterLeafCopyEmbedding a) =
      R.originalRosterLeafCopyEmbedding a) :
    let p := cvqcPrivate6_Plans v d bits π jobs tapes
    let q := cvqcPrivate6_Plans v d bits π' jobs tapes'
    let i := L.originalRosterLeafCopyEmbedding a
    let j := R.originalRosterLeafCopyEmbedding a
    let hRows : p[i].shape.rows = q[j].shape.rows :=
      (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i)).trans
        (congrArg (fun a : Fin q.length => q[a].shape.rows) hCopy)
    let row := finCongr hRows
    let carry := mbqcOriginalTerminalDiscardedWordsEquiv (mbqcOriginalRosterGeometryRows h)
      L.originalRosterTerminalByLeaf R.originalRosterTerminalByLeaf hSelected
    ∀ (f : ∀ i : Fin p.length, (Fin p[i].shape.rows → Bool) → ℂ)
      (g : ∀ i : Fin q.length, (Fin q[i].shape.rows → Bool) → ℂ)
      (z : cvqcPrivate6_Drop L.originalRosterTerminalByLeaf → Bool),
    (∀ x, f i x = g j (x ∘ row.symm)) →
    L.originalRosterGraphRecordColumns f z a.1 a.2 = R.originalRosterGraphRecordColumns g (carry z) a.1 a.2 := by
  obtain ⟨job,leaf⟩ := a
  intro p q i j hRows row carry f g z hFactor
  funext x
  let a : PreparationRosterLeaf d jobs := ⟨job,leaf⟩
  let bits (a' : Σ t : PreparationRosterLeaf d jobs, Fin (jobs[t.1].resourceRows v)) :=
    @dite Bool (a'.1 = a) (Classical.propDecidable _) (fun ha =>
      (PauliBinary.bitsEquiv (jobs[a.1].resourceRows v)).toFun x (ha ▸ a'.2)) (fun _ => false)
  let e := mbqcOriginalRosterGeometryRows h
  let left := mbqcOriginalTerminalMergedWord L.originalRosterTerminalByLeaf z bits
  let right := mbqcOriginalTerminalMergedWord R.originalRosterTerminalByLeaf (carry z) bits
  unfold originalRosterGraphRecordColumns mbqcOriginalSelectedLeafColumn
  change f i (fun r => left ⟨i,r⟩) = g j (fun r => right ⟨j,r⟩)
  refine (hFactor _).trans (congrArg (g j) ?_)
  funext r
  let x₀ : cvqcPrivate6_Rows p := ⟨i,row.symm r⟩
  let x₁ : cvqcPrivate6_Rows q := ⟨j,r⟩
  have hx : e x₀ = x₁ := cvqcPrivate6_rows_eq _ _ (congrArg Fin.val hCopy) rfl
  have hMerge := mbqcOriginalTerminalMergedWord_transport e L.originalRosterTerminalByLeaf R.originalRosterTerminalByLeaf
    hSelected z bits
  have he := congrFun hMerge (e x₀)
  change left (e.symm (e x₀)) = right (e x₀) at he
  exact (congrArg left (e.symm_apply_apply x₀)).symm.trans (he.trans (congrArg right hx))

/-- A selected graph column depends only on its own copy factor and
the omitted clear rows of that copy. -/
theorem originalRosterGraphRecordColumn_local
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (a : PreparationRosterLeaf d jobs) :
    let p := cvqcPrivate6_Plans v d bits π jobs tapes
    let i := R.originalRosterLeafCopyEmbedding a
    let s := R.originalRosterTerminalByLeaf
    ∀ (f g : ∀ i : Fin p.length, (Fin p[i].shape.rows → Bool) → ℂ) (z z' : cvqcPrivate6_Drop s → Bool),
    f i = g i →
    (∀ (j : Fin p[i].shape.rows) (hj : (⟨i,j⟩ : cvqcPrivate6_Rows p) ∉ Set.range s), z ⟨⟨i,j⟩,hj⟩ = z' ⟨⟨i,j⟩,hj⟩) →
    R.originalRosterGraphRecordColumns f z a.1 a.2 = R.originalRosterGraphRecordColumns g z' a.1 a.2 := by
  obtain ⟨job,leaf⟩ := a
  intro p i s f g z z' hFactor hDiscard
  funext x
  let a : PreparationRosterLeaf d jobs := ⟨job,leaf⟩
  let bits (a' : Σ t : PreparationRosterLeaf d jobs, Fin (jobs[t.1].resourceRows v)) :=
    @dite Bool (a'.1 = a) (Classical.propDecidable _) (fun ha =>
      (PauliBinary.bitsEquiv (jobs[a.1].resourceRows v)).toFun x (ha ▸ a'.2)) (fun _ => false)
  let left := mbqcOriginalTerminalMergedWord s z bits
  let right := mbqcOriginalTerminalMergedWord s z' bits
  unfold originalRosterGraphRecordColumns mbqcOriginalSelectedLeafColumn
  change f i (fun j => left ⟨i,j⟩) = g i (fun j => right ⟨i,j⟩)
  rw [hFactor]
  apply congrArg (g i)
  funext j
  let E := mbqcOriginalTerminalSelectionBasis s Unit
  have hL := E.apply_symm_apply (z,bits,())
  have hR := E.apply_symm_apply (z',bits,())
  by_cases hj : (⟨i,j⟩ : cvqcPrivate6_Rows p) ∈ Set.range s
  · obtain ⟨b,hb⟩ := hj
    have l : left (s b) = bits b := congrFun (congrArg (fun t => t.2.1) hL) b
    have r : right (s b) = bits b := congrFun (congrArg (fun t => t.2.1) hR) b
    exact (congrArg left hb).symm.trans ((l.trans r.symm).trans (congrArg right hb))
  · let j' : cvqcPrivate6_Drop s := ⟨⟨i,j⟩,hj⟩
    exact (congrFun (congrArg Prod.fst hL) j').trans
      ((hDiscard j hj).trans (congrFun (congrArg Prod.fst hR) j').symm)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphCCZLeafMarginal


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14700
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] preparationRosterPlans mbqcOriginalRosterCuts

private abbrev cvqcPrivate7_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate7_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate7_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}

/-- The selected CCZ column reads a local real-copy amplitude on the
chronological decoded word and the original omitted clear rows. -/
def OriginalRosterCCZLeafMarginalSpec
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (cvqcPrivate7_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate7_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hRows : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S] [DecidableEq J] {cap start : ℕ}
    (leaf : PreparationRosterLeaf d jobs)
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate7_Plans v d bits π jobs tapes) S cap start) (copies : J ≃ Fin (cvqcPrivate7_Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (cvqcPrivate7_Plans v d bits π jobs tapes).length, 0 < (cvqcPrivate7_Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (cvqcPrivate7_Plans v d bits π' jobs tapes').length, 0 < (cvqcPrivate7_Plans v d bits π' jobs tapes')[i].shape.columns) : Prop :=
  let p := cvqcPrivate7_Plans v d bits π jobs tapes
  let q := cvqcPrivate7_Plans v d bits π' jobs tapes'
  let t := r.transport h
  let copies' := copies.trans (mbqcOriginalRosterGeometryCopies h)
  let i := L.originalRosterLeafCopyEmbedding leaf
  ∀ (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
      (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0),
    mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge →
    mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge →
    ∀ (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
      (dl : MBQCOriginalDecodedWords r.width 0 r.count) (dr : MBQCOriginalDecodedWords t.width 0 t.count)
      (zl : cvqcPrivate7_Drop L.originalRosterTerminalByLeaf → Bool) (zr : cvqcPrivate7_Drop R.originalRosterTerminalByLeaf → Bool),
    r.graphCopyClearLabel_geometry h L.originalRosterTerminalByLeaf R.originalRosterTerminalByLeaf hRows i
      (r.graphCopyClearLabelOf L.originalRosterTerminalByLeaf dl zl i) =
      t.graphCopyClearLabelOf R.originalRosterTerminalByLeaf dr zr (mbqcOriginalRosterGeometryCopies h i) →
    let u := copywisePolarizedVector support (fun j => r.copyVector cp l left (copies j))
      (fun j => r.copyVector cp b right (copies j)) phase
    let u' := copywisePolarizedVector support (fun j => t.copyVector cq l left' (copies' j))
      (fun j => t.copyVector cq b right' (copies' j)) phase
    let W := copies.piCongr (Z := fun j => EuclideanSpace ℂ (r.RecordedCopyBasis j)) (fun _ => Equiv.refl _) u
    let W' := copies'.piCongr (Z := fun j => EuclideanSpace ℂ (t.RecordedCopyBasis j)) (fun _ => Equiv.refl _) u'
    let f (j : Fin p.length) (x : Fin p[j].shape.rows → Bool) := (W j).ofLp (r.splitRecord dl j,x)
    let g (j : Fin q.length) (x : Fin q[j].shape.rows → Bool) := (W' j).ofLp (t.splitRecord dr j,x)
    L.originalRosterGraphRecordColumns f zl leaf.1 leaf.2 = R.originalRosterGraphRecordColumns g zr leaf.1 leaf.2

/-- The normalized forest can use one CCZ column for every common
local clear label, even when other copies have different clear replies. -/
theorem originalRosterCCZColumn_onLocalLabel
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hCode : π = π')
    (h : (cvqcPrivate7_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate7_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (hRows : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S] [DecidableEq J] {cap start : ℕ}
    (leaf : PreparationRosterLeaf d jobs) (hKind : jobs[leaf.1] = .ccz)
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate7_Plans v d bits π jobs tapes) S cap start) (copies : J ≃ Fin (cvqcPrivate7_Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (cvqcPrivate7_Plans v d bits π jobs tapes).length, 0 < (cvqcPrivate7_Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (cvqcPrivate7_Plans v d bits π' jobs tapes').length, 0 < (cvqcPrivate7_Plans v d bits π' jobs tapes')[i].shape.columns) :
    OriginalRosterCCZLeafMarginalSpec L R h hRows leaf r copies cp cq := by
  delta OriginalRosterCCZLeafMarginalSpec
  intro p q t copies' i left right left' right' hl hr l b support phase dl dr zl zr hLabel u u' W W' f g
  let j := mbqcOriginalRosterGeometryCopies h i
  let E := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
  let keep := L.originalRosterTerminalByLeaf
  let keep' := R.originalRosterTerminalByLeaf
  let carry := mbqcOriginalTerminalDiscardedWordsEquiv (mbqcOriginalRosterGeometryRows h) keep keep' hRows
  have hCopy : j = R.originalRosterLeafCopyEmbedding leaf := L.originalRosterLeafCopyEmbedding_of_selection R hSelect h leaf
  have hPlan : p[i] = q[j] :=
    (L.originalRosterCCZLeafCopy_plan_of_code R hCode leaf hKind).trans (congrArg (fun j : Fin q.length => q[j]) hCopy.symm)
  have hReal : p[i].shape.trapColor = none :=
    (congrArg (fun plan : MBQCCopyPlan => plan.shape.trapColor) (L.originalRosterLeafCopy_plan leaf)).trans rfl
  have hDecoded : cast (r.copyRecord_geometry h i) (r.splitRecord dl i) = t.splitRecord dr j :=
    congrArg Prod.fst hLabel
  have hFactor (x : Fin p[i].shape.rows → Bool) : f i x = g j (x ∘ E.symm) := by
    have hv := r.realPolarizedPhysicalCopyVector_localTransport h copies cp cq i hPlan hReal
      left right left' right' hl hr l b support phase (r.splitRecord dl i,x)
    change f i x = (W' j).ofLp (cast (r.copyRecord_geometry h i) (r.splitRecord dl i),x ∘ E.symm) at hv
    rw [hDecoded] at hv
    exact hv
  have hOther := (r.graphCopyClearLabelOf_geometry h keep keep' hRows dl zl i).symm.trans hLabel
  have hOmitted (j' : Fin q.length) (hj : j = j') (a : Fin q[j'].shape.rows)
      (ha : (⟨j',a⟩ : cvqcPrivate7_Rows q) ∉ Set.range keep') :
      carry zl ⟨⟨j',a⟩,ha⟩ = zr ⟨⟨j',a⟩,ha⟩ := by
    subst j'
    exact congrFun (congrArg Prod.snd hOther) ⟨a,ha⟩
  have hEntry (j' : Fin q.length) (hj : j = j') :
      let row := finCongr ((congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i)).trans
        (congrArg (fun k : Fin q.length => q[k].shape.rows) hj))
      ∀ x, f i x = g j' (x ∘ row.symm) := by
    subst j'
    exact hFactor
  have hAcross := originalRosterGraphRecordColumn_transport L R h hRows leaf hCopy f g zl (hEntry _ hCopy)
  exact hAcross.trans (originalRosterGraphRecordColumn_local R leaf g g (carry zl) zr rfl
    (hOmitted _ hCopy))

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end


