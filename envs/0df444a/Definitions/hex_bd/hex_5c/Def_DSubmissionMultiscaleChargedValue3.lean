-- Prove2me | Definitions.hex_bd.hex_5c.Def_DSubmissionMultiscaleChargedValue3
-- name    : DSubmissionMultiscaleChargedValue3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:02:12.891096+00:00
-- url     : https://prove2.me/theorems/bd5c9a44-c879-5f33-94bc-b723b295cd09
-- title:
--   D module Submission.Multiscale.ChargedValue
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscalePlanRects2
import Definitions.hex_f8.hex_a0.Def_DSubmissionMultiscaleFreeBundleZero
import Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_3b.hex_d6.Def_DSubmissionAdaptiveNativeChargedBundleSemantics
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The value of the charged part of a boundary

The charged prepared plan (`chargedPrepared`) on a source bank: the identity
(padding) query plus, for every real query, the charged mask applied to the
crossed bundles. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
noncomputable section

variable {S : Shape} {m f : ℕ} (hL : Odd S.L) (t src dst : ℕ) (h : Handler ChildPort)

/-- The charged groups' rectangles run correctly: each piece's value is the
charged rectangle image. -/
def ChargedPiecesRun (U : Data) : Prop :=
  ∀ k < (S.chargedGroups).length,
    (PreparedGradeBoundaryRAM.piece h (S.chargedPrepared m f t src dst hL).2.2.2 U k).val =
      ChargedRectangleBoundaryRAM.image h f (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length
        ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
        (((ChargedMask.coeff S.r S.p₀ ((S.chargedGroups).getD k (∅, fun _ => 0)).1 : ℚ) : ℂ) /
          (2 : ℂ) ^ ((S.auxDim + 1) * f))
        ((S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0))).1.2.2)
        ((S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0))).2) U

/-- Facts about the label list (proved in `PlanTreeFacts`). -/
structure LabelFacts (S : Shape) : Prop where
  length : (S.labels).length = 2 ^ S.labelBits
  code_lt : ∀ v : S.Label, S.labelCode v < 2 ^ S.labelBits
  of_code : ∀ v : S.Label, S.labelOf (S.labelCode v) = v
  code_of : ∀ n < 2 ^ S.labelBits, S.labelCode (S.labelOf n) = n


omit hL in
theorem lift_symm_lift {n : ℕ} (e : Bits n ≃ Bits n) (x : Bits (f * n)) :
    ColumnChart.lift (f := f) e.symm (ColumnChart.lift e x) = x := by
  simp [ColumnChart.lift]

omit hL in
theorem signOf_lift {n : ℕ} (e : Bits n ≃ Bits n) (s : Bits n → F) (x : Bits (f * n)) :
    ColumnChart.signOf (s ∘ e.symm) (ColumnChart.lift (f := f) e x) = ColumnChart.signOf s x := by
  simp [ColumnChart.signOf, ColumnChart.lift]

omit hL in
theorem axes_active (j : Fin m) :
    (AdaptiveDFT.LinearBundleRAM.axes (activeFlags (S := S) j)).card = 2 * (S.auxDim + 1) := by
  have he : AdaptiveDFT.LinearBundleRAM.axes (activeFlags (S := S) j) =
      AdaptiveDFT.LinearBundleRAM.axes
        (AdaptiveDFT.LinearBundleAxesRAM.table (m + S.auxDim) m S.auxDim j.val) := by
    unfold AdaptiveDFT.LinearBundleRAM.axes
    apply Finset.filter_congr
    intro i hi
    have hi' : i < 2 * (m + S.auxDim) := Finset.mem_range.mp hi
    have hmod : i % (m + S.auxDim) < m + S.auxDim := Nat.mod_lt _ (by have := j.isLt; omega)
    simp only [activeFlags, AdaptiveDFT.LinearBundleAxesRAM.table, Tape.look_tab, if_pos hi',
]
    rw [AdaptiveDFT.LinearBundleAxesRAM.flag_on]
    split_ifs with h1 <;> omega
  rw [he]
  exact AdaptiveDFT.LinearBundleAxesRAM.charged_axes j.isLt le_rfl

/-- The explicit query `j` of a charged plan. -/
def cq (Ms : List S.Label) (j : Fin m) : AdaptiveDFT.ChargedRectangleQueriesRAM.Query.T :=
  ((activeFlags (S := S) j, f * (2 * (m + S.auxDim))), rankTape t j.val src dst,
    Tape.tab Ms.length fun l => (S.labelCode (Ms.getD l (S.labelOf 0)),
      (S.srcChartInv m f hL (Ms.getD l (S.labelOf 0)) j).tape))

theorem atQuery_plan (g : Finset (Fin S.L) × S.Label) (j : Fin m) :
    AdaptiveDFT.ChargedRectangleQueriesRAM.atQuery (S.chargedPlan m f t src dst hL g).2 j.val =
      cq (f := f) hL t src dst (S.members g) j := by
  simp only [AdaptiveDFT.ChargedRectangleQueriesRAM.atQuery, chargedPlan,
    AdaptiveDFT.ChargedRectangleBoundaryRAM.plan, Tape.look_tab, cq,
    j.isLt, dite_true, ite_true, Fin.eta]


open AdaptiveDFT.ChargedBundleSemantics (Chart code wordAt crossed scalar) in
theorem query_term (g : Finset (Fin S.L) × S.Label) (idx : ℕ) (hidx : idx < (S.members g).length)
    (U : Data) (j : Fin m) (r : ℕ) (y : Addr S m f) (price cap : ℕ) (hf : 0 < f)
    (hc : RectangleCallbackLedgerRAM.AtWidth h (f * (2 * (S.auxDim + 1))) price cap) :
    ChargedRectangleReadoutRAM.term (S.chargedPlan m f t src dst hL g).1.2.2
        (ChargedRectangleBoundaryRAM.images h f (2 ^ (f * (2 * (m + S.auxDim))))
          (S.chargedPlan m f t src dst hL g).2 U) idx r
        ((bits _).loc (original m S.auxDim f y)) j.val =
      if (rankTape t j.val src dst).look r 0 = 0 then 0 else
        ∑ l : Fin (S.members g).length, ∑ x : Addr S m f,
          (2 : ℂ) ^ ((S.auxDim + 1) * f) *
            (S.frames hL S.auxIndex).bundle ((S.members g).getD l (S.labelOf 0))
              ((S.members g).getD idx (S.labelOf 0)) j y x *
            cell U (S.labelCode ((S.members g).getD l (S.labelOf 0)))
              ((rankTape t j.val src dst).look r 0 - 1) ((bits _).loc (original m S.auxDim f x)) := by
  let Ms := S.members g
  let q := cq (f := f) hL t src dst Ms j
  let T := dstChart (f := f) hL (Ms.getD idx (S.labelOf 0)) j
  have hq := atQuery_plan (f := f) hL t src dst g j
  have hchart : ChargedRectangleReadoutRAM.chart (S.chargedPlan m f t src dst hL g).1.2.2 j.val idx =
      T.tape := by
    simp only [ChargedRectangleReadoutRAM.chart, chargedPlan,
      AdaptiveDFT.ChargedRectangleBoundaryRAM.plan, Tape.look_tab,
      if_pos hidx, j.isLt, dite_true, ite_true, Fin.eta, T, Ms]
  have hrow : ChargedRectangleReadoutRAM.queryRow
      (ChargedRectangleBoundaryRAM.images h f (2 ^ (f * (2 * (m + S.auxDim))))
          (S.chargedPlan m f t src dst hL g).2 U) j.val r =
      ((AdaptiveDFT.ChargedRectangleQueriesRAM.queryImage h f (2 ^ (f * (2 * (m + S.auxDim)))) U q).look
        r (Tape.empty _)) := by
    have hj : j.val < (S.chargedPlan m f t src dst hL g).2.len := j.isLt
    simp only [ChargedRectangleReadoutRAM.queryRow, ChargedRectangleBoundaryRAM.images,
      Tape.look_tab, if_pos hj, hq, q, Ms]
  unfold ChargedRectangleReadoutRAM.term
  rw [hchart, hrow]
  change FreeRectangleEndpointsRAM.signed (code T (original m S.auxDim f y)).2
    (((AdaptiveDFT.ChargedRectangleQueriesRAM.queryImage h f (2 ^ (f * (2 * (m + S.auxDim)))) U q).look
        r (Tape.empty _)).look (code T (original m S.auxDim f y)).1 0) = _
  by_cases hr : r < q.2.1.len
  swap
  · have hz : (rankTape t j.val src dst).look r 0 = 0 := Tape.look_of_le _ _ (Nat.le_of_not_lt hr)
    have h0 : (AdaptiveDFT.ChargedRectangleQueriesRAM.queryImage h f (2 ^ (f * (2 * (m + S.auxDim)))) U q).look
        r (Tape.empty _) = Tape.empty _ := Tape.look_of_le _ _ (Nat.le_of_not_lt hr)
    rw [h0, hz]
    simp only [↓reduceIte]
    simp [Tape.look, Tape.empty, FreeRectangleEndpointsRAM.signed]
  let Sc : Fin Ms.length → Chart (f * q.1.1.len) := fun l => srcChart (f := f) hL (Ms.getD l (S.labelOf 0)) j
  have hF : 0 < q.1.1.len := by change 0 < 2 * (m + S.auxDim); have := j.isLt; omega
  have hcard : (AdaptiveDFT.LinearBundleRAM.axes q.1.1).card = 2 * (S.auxDim + 1) := axes_active j
  have hu : 0 < f * (AdaptiveDFT.LinearBundleRAM.axes q.1.1).card := by rw [hcard]; positivity
  have hp : RectangleCallbackLedgerRAM.AtWidth h (f * (AdaptiveDFT.LinearBundleRAM.axes q.1.1).card) price cap := by
    rw [hcard]; exact hc
  have hterm : ∀ (l : Fin Ms.length) x,
      ChargedRectangleSourceRAM.term (q.2.2.look l.val ChargedRectangleSourceRAM.Descriptor.blank) U (q.2.1.look r 0)
        (code (Sc l) x).1 = FreeRectangleEndpointsRAM.signed (code (Sc l) x).2
          (scalar U (S.labelCode (Ms.getD l (S.labelOf 0))) (q.2.1.look r 0) ((bits _).loc x)) := by
    intro l x
    let v := Ms.getD l (S.labelOf 0)
    let e := Multiscale.Transport.colMap (Equiv.ofBijective _ (chargedSrcCol_bijective hL v j))
    let s : Bits (2 * (m + S.auxDim)) → F := chirpCol j ∘ Multiscale.Transport.colSplit
    have hd : q.2.2.look l.val ChargedRectangleSourceRAM.Descriptor.blank =
        (S.labelCode v, (S.srcChartInv m f hL v j).tape) := by
      simp only [q, cq, Tape.look_tab, if_pos l.isLt, v]
    have hc1 : code (Sc l) x = ((bits _).loc (ColumnChart.lift (f := f) e x),
        (ColumnChart.signOf (f := f) s x).val) := ColumnChart.code_chart (f := f) e s x
    have hc2 : (S.srcChartInv m f hL v j).tape.look ((bits _).loc (ColumnChart.lift (f := f) e x)) (0, 0) =
        ((bits _).loc x, (ColumnChart.signOf (f := f) s x).val) := by
      have := ColumnChart.code_chart (f := f) e.symm (s ∘ e.symm) (ColumnChart.lift (f := f) e x)
      rw [lift_symm_lift (f := f) (n := 2 * (m + S.auxDim)) e x, signOf_lift (f := f) (n := 2 * (m + S.auxDim)) e s x] at this
      exact this
    rw [hd, hc1]
    unfold ChargedRectangleSourceRAM.term
    dsimp only
    rw [hc2]
    rfl
  have hR := ChargedBundleSemantics.readout h f U q Sc T (fun l => S.labelCode (Ms.getD l (S.labelOf 0))) r hr
    (original m S.auxDim f y) price cap hF hu hp rfl hterm
  dsimp only at hR
  refine hR.trans ?_
  show (if (rankTape t j.val src dst).look r 0 = 0 then (0 : ℂ) else
    ∑ l : Fin Ms.length, ∑ x : Bits (f * (2 * (m + S.auxDim))),
      crossed (AdaptiveDFT.LinearBundleRAM.selected (activeFlags (S := S) j))
        (srcChart (f := f) hL (Ms.getD l (S.labelOf 0)) j) T (original m S.auxDim f y) x *
      scalar U (S.labelCode (Ms.getD l (S.labelOf 0))) ((rankTape t j.val src dst).look r 0)
        ((bits _).loc x)) = _
  split_ifs with hz
  · rfl
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Fintype.sum_equiv (original m S.auxDim f).symm _ _ fun x => ?_
  conv_lhs => rw [← (original m S.auxDim f).apply_symm_apply x]
  rw [charged_crossed]
  rfl



omit hL in
theorem mem_labels (hlab : LabelFacts S) (v : S.Label) : v ∈ S.labels := by
  unfold labels
  exact List.mem_map.mpr ⟨S.labelCode v, List.mem_range.mpr (hlab.code_lt v), hlab.of_code v⟩

omit hL in
theorem labels_nodup (hlab : LabelFacts S) : (S.labels).Nodup := by
  unfold labels
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb hab
  rw [← hlab.code_of a (List.mem_range.mp ha), ← hlab.code_of b (List.mem_range.mp hb), hab]

theorem sum_fin_getD {α : Type*} (L : List α) (d : α) (G : α → ℂ) :
    ∑ l : Fin L.length, G (L.getD l d) = (L.map G).sum := by
  rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn]
  exact Finset.sum_congr rfl fun l _ => by rw [List.getD_eq_getElem _ _ l.isLt]

theorem sum_range_getD {α : Type*} (L : List α) (d : α) (G : α → ℂ) :
    ∑ i ∈ range L.length, G (L.getD i d) = (L.map G).sum := by
  rw [Finset.sum_range]; exact sum_fin_getD L d G

omit hL in
theorem mem_members (hlab : LabelFacts S) (g : Finset (Fin S.L) × S.Label) (v : S.Label) :
    v ∈ S.members g ↔ S.Agree g.1 v g.2 := by
  simp [members, mem_labels hlab v]

omit hL in
theorem members_sum (hlab : LabelFacts S) (g : Finset (Fin S.L) × S.Label) (G : S.Label → ℂ) :
    ∑ l : Fin (S.members g).length, G ((S.members g).getD l (S.labelOf 0)) =
      ∑ v, if S.Agree g.1 v g.2 then G v else 0 := by
  have hnd : (S.members g).Nodup := (labels_nodup hlab).filter _
  rw [sum_fin_getD, ← List.sum_toFinset _ hnd, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v
  rw [List.mem_toFinset, mem_members hlab]
  simp

theorem sum_filterMap {α β : Type*} (φ : α → Option β) (F : β → ℂ) (L : List α) :
    ((L.filterMap φ).map F).sum = (L.map fun a => (φ a).elim 0 F).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filterMap_cons]
    cases h : φ a <;> simp [h, ih]

theorem sum_flatMap {α β : Type*} (L : List α) (f : α → List β) (Θ : β → ℂ) :
    ((L.flatMap f).map Θ).sum = (L.map fun a => ((f a).map Θ).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, ih]

theorem sum_filter_list {α : Type*} (p : α → Bool) (F : α → ℂ) (L : List α)
    (h : ∀ a, p a = false → F a = 0) : ((L.filter p).map F).sum = (L.map F).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filter_cons]
    cases hp : p a
    · simp [ih, h a hp]
    · simp [ih]

omit hL in
theorem setOf_injOn : Set.InjOn S.setOf ↑(range (2 ^ S.L)) := by
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < S.L
  · have := congrArg (fun J => (⟨i, hi⟩ : Fin S.L) ∈ J) hab
    simpa [setOf] using this
  · rw [Nat.testBit_eq_false_of_lt (ha.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_eq_false_of_lt (hb.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]

omit hL in
theorem image_setOf : (range (2 ^ S.L)).image S.setOf = univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn setOf_injOn, card_range, Fintype.card_finset, Fintype.card_fin]

omit hL in
theorem chargedSets_sum (G : Finset (Fin S.L) → ℂ) :
    ((S.chargedSets).map fun J => ((ChargedMask.coeff S.r S.p₀ J : ℚ) : ℂ) * G J).sum =
      ∑ J, ((ChargedMask.coeff S.r S.p₀ J : ℚ) : ℂ) * G J := by
  unfold chargedSets
  rw [sum_filter_list _ _ _ ?_]
  · rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← image_setOf,
      Finset.sum_image setOf_injOn]
    exact Finset.sum_congr rfl fun _ _ => rfl
  · intro J hJ
    have : ChargedMask.coeff S.r S.p₀ J = 0 := by simpa using hJ
    simp [this]

omit hL in
theorem agree_unique (J : Finset (Fin S.L)) (w a : S.Label) (ha : ∀ p ∉ J, a p = 0) :
    S.Agree J w a ↔ a = fun p => if p ∈ J then w p else 0 := by
  constructor
  · intro h
    funext p
    by_cases hp : p ∈ J
    · simp [hp, h p hp]
    · simp [hp, ha p hp]
  · rintro rfl p hp
    simp [hp]

omit hL in
theorem groups_sum (hlab : LabelFacts S) (w : S.Label) (Ψ : Finset (Fin S.L) → ℂ)
    (Ψ' : Finset (Fin S.L) × S.Label → ℂ) (hΨ : ∀ g, S.Agree g.1 w g.2 → Ψ' g = Ψ g.1) :
    ((S.chargedGroups).map fun g =>
        if w ∈ S.members g then ((ChargedMask.coeff S.r S.p₀ g.1 : ℚ) : ℂ) * Ψ' g else 0).sum =
      ∑ J, ((ChargedMask.coeff S.r S.p₀ J : ℚ) : ℂ) * Ψ J := by
  unfold chargedGroups
  rw [sum_flatMap, ← chargedSets_sum]
  congr 1
  apply List.map_congr_left
  intro J _
  rw [List.map_map]
  have hnd := (labels_nodup hlab).filter (fun a => decide (∀ p ∉ J, a p = 0))
  rw [← List.sum_toFinset _ hnd]
  let a0 : S.Label := fun p => if p ∈ J then w p else 0
  have ha0 : a0 ∈ (S.labels.filter fun a => decide (∀ p ∉ J, a p = 0)).toFinset := by
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨mem_labels hlab a0, ?_⟩
    simp only [decide_eq_true_eq]
    intro p hp
    simp [a0, hp]
  have hsum : ∑ a ∈ (S.labels.filter fun a => decide (∀ p ∉ J, a p = 0)).toFinset,
      (if a = a0 then ((ChargedMask.coeff S.r S.p₀ J : ℚ) : ℂ) * Ψ J else 0) =
      ((ChargedMask.coeff S.r S.p₀ J : ℚ) : ℂ) * Ψ J :=
    (Finset.sum_eq_single a0 (fun b _ hb => if_neg hb) (fun h => absurd ha0 h)).trans (if_pos rfl)
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha
  simp only [Function.comp_apply, mem_members hlab]
  by_cases h1 : a = a0
  · have hag : S.Agree J w a := (agree_unique J w a ha.2).mpr h1
    rw [if_pos hag, if_pos h1, hΨ (J, a) hag]
  · have hag : ¬ S.Agree J w a := fun h => h1 ((agree_unique J w a ha.2).mp h)
    rw [if_neg hag, if_neg h1]


omit hL in
theorem identity_cell (V : ℕ) (R : Tape ℕ) (U : Data) (l r x : ℕ) :
    cell (PreparedGradeBoundaryRAM.identityImage V R U) l r x =
      if R.look r 0 = 0 then 0 else cell U l (R.look r 0 - 1) x := by
  unfold PreparedGradeBoundaryRAM.identityImage MiddleIdentityBoundaryRAM.image cell
  have he : ∀ i : ℕ, (Tape.empty (Tape ℂ)).look i (Tape.empty ℂ) = Tape.empty ℂ :=
    fun i => Tape.look_of_le _ _ (Nat.zero_le i)
  have he' : ∀ i : ℕ, (Tape.empty ℂ).look i 0 = 0 := fun i => Tape.look_of_le _ _ (Nat.zero_le i)
  by_cases hl : l < U.len
  swap
  · have hU : U.look l (Tape.empty _) = Tape.empty _ := Tape.look_of_le _ _ (Nat.le_of_not_lt hl)
    rw [Tape.look_tab, if_neg hl, hU]
    simp only [he, he']
    split_ifs <;> rfl
  by_cases hr : r < R.len
  swap
  · have hR0 : R.look r 0 = 0 := Tape.look_of_le _ _ (Nat.le_of_not_lt hr)
    rw [Tape.look_tab, if_pos hl, Tape.look_tab, if_neg hr, hR0, he']
    simp
  rw [Tape.look_tab, if_pos hl, Tape.look_tab, if_pos hr]
  dsimp only
  split_ifs with hz
  · rw [MiddleIdentityBoundaryRAM.zeroRow, Tape.look_tab]
    split_ifs <;> rfl
  · rfl

theorem final_algebra {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (c : ι → ℂ) (A : ι → ν → Prop) [∀ i v, Decidable (A i v)] (Z : κ → Prop) [DecidablePred Z]
    (X : κ → ν → ℂ) :
    ∑ J, c J * ∑ j, (if Z j then 0 else ∑ v, if A J v then X j v else 0) =
      ∑ j, if Z j then 0 else ∑ v, (∑ J, c J * if A J v then 1 else 0) * X j v := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : Z j
  · simp [hz]
  · simp only [hz, ite_false, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> ring

theorem sum_tab_getD {β : Type*} (L : List β) (d : β) (G : β → ℂ) :
    ∑ i ∈ range (Tape.tab L.length fun i => L.getD i d).len,
        G ((Tape.tab L.length fun i => L.getD i d).look i d) = (L.map G).sum := by
  rw [← sum_range_getD L d G]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Tape.look_tab, if_pos (Finset.mem_range.mp hi)]

theorem piece_cell (U : Data) (hrun : ChargedPiecesRun hL t src dst h (m := m) (f := f) U)
    (price cap : ℕ) (hf : 0 < f)
    (hc : RectangleCallbackLedgerRAM.AtWidth h (f * (2 * (S.auxDim + 1))) price cap)
    (k : ℕ) (hk : k < (S.chargedGroups).length) (g : Finset (Fin S.L) × S.Label)
    (hg : (S.chargedGroups).getD k (∅, fun _ => 0) = g) (idx : ℕ)
    (hidx : idx < (S.members g).length)
    (r : ℕ) (hr : r < (2 * t).choose dst) (y : Addr S m f) :
    let Ms := S.members g
    cell ((PreparedGradeBoundaryRAM.pieceImage h (S.chargedPrepared m f t src dst hL).2.2.2 U).look k
        (Tape.empty _)) idx r ((bits _).loc (original m S.auxDim f y)) =
      ((ChargedMask.coeff S.r S.p₀ g.1 : ℚ) : ℂ) * ∑ j : Fin m,
        if (rankTape t j.val src dst).look r 0 = 0 then 0 else
          ∑ l : Fin Ms.length, ∑ x : Addr S m f,
            (S.frames hL S.auxIndex).bundle (Ms.getD l (S.labelOf 0)) (Ms.getD idx (S.labelOf 0)) j y x *
              cell U (S.labelCode (Ms.getD l (S.labelOf 0)))
                ((rankTape t j.val src dst).look r 0 - 1) ((bits _).loc (original m S.auxDim f x)) := by
  subst hg
  intro Ms
  have hk' : k < (S.chargedPrepared m f t src dst hL).2.2.2.len := hk
  have hx : (bits _).loc (original m S.auxDim f y) < 2 ^ (f * (2 * (m + S.auxDim))) := (bits _).bd _
  have hp : (PreparedGradeBoundaryRAM.pieceImage h (S.chargedPrepared m f t src dst hL).2.2.2 U).look k
      (Tape.empty _) = (PreparedGradeBoundaryRAM.piece h (S.chargedPrepared m f t src dst hL).2.2.2 U k).val := by
    simp only [PreparedGradeBoundaryRAM.pieceImage, Tape.look_tab, if_pos hk']
  rw [hp, hrun k hk]
  unfold ChargedRectangleBoundaryRAM.image
  simp only [cell, ChargedRectangleReadoutRAM.output, Tape.look_tab, if_pos hidx, if_pos hr,
    if_pos hx]
  change _ * ∑ j ∈ range m, _ = _
  rw [Finset.sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [query_term hL t src dst h _ idx hidx U j r y price cap hf hc]
  split_ifs with hz
  · simp
  have h2 : (2 : ℂ) ^ ((S.auxDim + 1) * f) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp
  rfl


/-- One query's charged sum over a source label. -/
def cX (U : Data) (w : S.Label) (r : ℕ) (y : Addr S m f) (j : Fin m) (v : S.Label) : ℂ :=
  ∑ x : Addr S m f, (S.frames hL S.auxIndex).bundle v w j y x *
    cell U (S.labelCode v) ((rankTape t j.val src dst).look r 0 - 1) ((bits _).loc (original m S.auxDim f x))

/-- The value of one charged group, as a sum over its members. -/
def gVal (U : Data) (w : S.Label) (r : ℕ) (y : Addr S m f) (g : Finset (Fin S.L) × S.Label) : ℂ :=
  ∑ j : Fin m, if (rankTape t j.val src dst).look r 0 = 0 then 0 else
    ∑ l : Fin (S.members g).length, cX hL t src dst U w r y j ((S.members g).getD l (S.labelOf 0))

/-- The value of one position set. -/
def sVal (U : Data) (w : S.Label) (r : ℕ) (y : Addr S m f) (J : Finset (Fin S.L)) : ℂ :=
  ∑ j : Fin m, if (rankTape t j.val src dst).look r 0 = 0 then 0 else
    ∑ v, if S.Agree J v w then cX hL t src dst U w r y j v else 0

theorem gVal_eq (hlab : LabelFacts S) (U : Data) (w : S.Label) (r : ℕ) (y : Addr S m f)
    (g : Finset (Fin S.L) × S.Label) (hg : S.Agree g.1 w g.2) :
    gVal hL t src dst U w r y g = sVal hL t src dst U w r y g.1 := by
  unfold gVal sVal
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hz
  · rfl
  refine (members_sum hlab g _).trans (Finset.sum_congr rfl fun v _ => ?_)
  have hiff : S.Agree g.1 v g.2 ↔ S.Agree g.1 v w := by
    constructor
    · intro h p hp; rw [h p hp, hg p hp]
    · intro h p hp; rw [h p hp, ← hg p hp]
  by_cases h1 : S.Agree g.1 v w
  · rw [if_pos h1, if_pos (hiff.mpr h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h))]

theorem charged_value (hlab : LabelFacts S) (hf : 0 < f) (U : Data) (hrun : ChargedPiecesRun hL t src dst h (m := m) (f := f) U)
    (price cap : ℕ)
    (hc : RectangleCallbackLedgerRAM.AtWidth h (f * (2 * (S.auxDim + 1))) price cap)
    (w : S.Label) (r : ℕ) (hr : r < (2 * t).choose dst) (y : AdaptiveDFT.PairedWalshProduct.Address
      (AdaptiveDFT.PairedWalshProduct.PackedHalf m S.auxDim f)) :
    let P := S.chargedPrepared m f t src dst hL
    let z (j : ℕ) := (rankTape t j src dst).look r 0
    cell (PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 U) (S.labelCode w) r
        ((bits _).loc (original m S.auxDim f y)) =
      (if z m = 0 then 0 else cell U (S.labelCode w) (z m - 1) ((bits _).loc (original m S.auxDim f y))) +
      ∑ j : Fin m, if z j.val = 0 then 0 else
        ∑ v : S.Label, ((S.charged v w : ℚ) : ℂ) *
          ∑ x, (S.frames hL S.auxIndex).bundle v w j y x *
            cell U (S.labelCode v) (z j.val - 1) ((bits _).loc (original m S.auxDim f x)) := by
  intro P z
  let xo := (bits (f * (2 * (m + S.auxDim)))).loc (original m S.auxDim f y)
  have hw : S.labelCode w < (S.chargedDirectory).len := hlab.code_lt w
  have hx : xo < 2 ^ (f * (2 * (m + S.auxDim))) := (bits _).bd _
  have hout : cell (PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 U) (S.labelCode w) r xo =
      RectangleBankAccumulationRAM.sumTo
        (PreparedGradeBoundaryRAM.pieceImage h (S.chargedPrepared m f t src dst hL).2.2.2 U)
        (PreparedGradeBoundaryRAM.identityImage (2 ^ (f * (2 * (m + S.auxDim)))) (rankTape t m src dst) U)
        (RectangleBankAccumulationRAM.entries S.chargedDirectory (S.labelCode w)) (S.labelCode w) r xo
        (RectangleBankAccumulationRAM.entries S.chargedDirectory (S.labelCode w)).len := by
    show cell (RectangleBankAccumulationRAM.output ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
      S.chargedDirectory
      (PreparedGradeBoundaryRAM.pieceImage h (S.chargedPrepared m f t src dst hL).2.2.2 U)
      (PreparedGradeBoundaryRAM.identityImage (2 ^ (f * (2 * (m + S.auxDim)))) (rankTape t m src dst) U))
      (S.labelCode w) r xo = _
    simp only [RectangleBankAccumulationRAM.output, cell, Tape.look_tab, if_pos hw, if_pos hr,
      if_pos hx]
  rw [hout]
  unfold RectangleBankAccumulationRAM.sumTo
  rw [identity_cell]
  congr 1
  unfold RectangleBankAccumulationRAM.entries chargedDirectory
  rw [Tape.look_tab, if_pos (hlab.code_lt w)]
  simp only [hlab.of_code]
  refine (sum_tab_getD _ _ (fun e : ℕ × ℕ => cell
    ((PreparedGradeBoundaryRAM.pieceImage h (S.chargedPrepared m f t src dst hL).2.2.2 U).look e.1
      (Tape.empty _)) e.2 r xo)).trans ?_
  refine (sum_filterMap _ _ _).trans ?_
  rw [List.map_congr_left (g := fun a : (Finset (Fin S.L) × S.Label) × ℕ =>
    if w ∈ S.members a.1 then ((ChargedMask.coeff S.r S.p₀ a.1.1 : ℚ) : ℂ) *
      gVal hL t src dst U w r y a.1 else 0) ?_]
  · rw [show (fun a : (Finset (Fin S.L) × S.Label) × ℕ =>
        if w ∈ S.members a.1 then ((ChargedMask.coeff S.r S.p₀ a.1.1 : ℚ) : ℂ) *
          gVal hL t src dst U w r y a.1 else 0) =
        (fun g : Finset (Fin S.L) × S.Label =>
        if w ∈ S.members g then ((ChargedMask.coeff S.r S.p₀ g.1 : ℚ) : ℂ) *
          gVal hL t src dst U w r y g else 0) ∘ Prod.fst from rfl, ← List.map_map,
      List.zipIdx_map_fst]
    rw [groups_sum hlab w (sVal hL t src dst U w r y) (gVal hL t src dst U w r y)
      (gVal_eq hL t src dst hlab U w r y)]
    unfold sVal
    rw [final_algebra]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hz
    · rfl
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [S.charged_expand v w, Rat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> simp
  · rintro ⟨g, k⟩ hmem
    obtain ⟨-, hk, hg⟩ := List.mem_zipIdx hmem
    simp only [zero_add, Nat.sub_zero] at hk hg
    have hg' : (S.chargedGroups).getD k (∅, fun _ => 0) = g := by
      rw [List.getD_eq_getElem _ _ hk, hg]
    by_cases hm : w ∈ S.members g
    · simp only [hm, ite_true, Option.elim]
      have hidx : (S.members g).idxOf w < (S.members g).length := List.idxOf_lt_length_iff.mpr hm
      have hgw : (S.members g).getD ((S.members g).idxOf w) (S.labelOf 0) = w := by
        rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
      rw [piece_cell hL t src dst h U hrun price cap hf hc k hk g hg' _ hidx r hr y]
      rw [hgw]
      rfl
    · simp [hm]

end
end Multiscale.Shape


