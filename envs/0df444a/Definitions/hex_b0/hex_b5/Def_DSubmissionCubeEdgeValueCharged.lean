-- Prove2me | Definitions.hex_b0.hex_b5.Def_DSubmissionCubeEdgeValueCharged
-- name    : DSubmissionCubeEdgeValueCharged
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:26:01.853609+00:00
-- url     : https://prove2.me/theorems/b0b57b48-c5e1-53d2-9a36-41c73c098192
-- title:
--   D module Submission.Cube.EdgeValueCharged
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_d8.hex_13.Def_DSubmissionCubeEdgeValueFree2
import Definitions.hex_53.hex_67.Def_DSubmissionAdaptiveNativeAdaptiveLabelFrames
import Definitions.hex_e4.hex_f5.Def_DSubmissionAdaptiveNativeMiddleGradeTraversalRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_3b.hex_d6.Def_DSubmissionAdaptiveNativeChargedBundleSemantics
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_c9.hex_21.Def_DSubmissionMultiscaleLabels2
import Definitions.hex_e8.hex_d7.Def_DSubmissionMultiscaleCompositePlain2
import Definitions.hex_39.hex_0f.Def_DSubmissionMultiscaleComposite2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_bd.hex_5c.Def_DSubmissionMultiscaleChargedValue3

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The charged part of one cube edge

The one-query version of `Multiscale.Shape.charged_value`: the charged prepared plan of
query `j` (`chargedPrepared1`, no identity ranks) on a row bank `U` gives, at every
destination label `w` and address `y`,
`Σ_v charged(v, w) · Σ_x bundle(v, w, j)(y, x) · U_v(x)`.
Adapted from `Multiscale.ChargedValue` (`query_term`, `piece_cell`, `charged_value`). -/

namespace Cube.Edge
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
open Multiscale Multiscale.Shape
open Multiscale.Shape
noncomputable section

variable {S : Shape} {m f : ℕ} (t : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-- The charged groups' one-query rectangles run correctly. -/
def ChargedRun1 (j : Fin m) (U : Data) : Prop :=
  ∀ k < (S.chargedGroups).length,
    (PreparedGradeBoundaryRAM.piece h (chargedPrepared1 m f t hL j).2.2.2 U k).val =
      ChargedRectangleBoundaryRAM.image h f (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length
        ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim))))
        (((ChargedMask.coeff S.r S.p₀ ((S.chargedGroups).getD k (∅, fun _ => 0)).1 : ℚ) : ℂ) /
          (2 : ℂ) ^ ((S.auxDim + 1) * f))
        ((chargedPlan1 m f t hL ((S.chargedGroups).getD k (∅, fun _ => 0)) j).1.2.2)
        ((chargedPlan1 m f t hL ((S.chargedGroups).getD k (∅, fun _ => 0)) j).2) U

open AdaptiveDFT.ChargedBundleSemantics (Chart code wordAt crossed scalar) in
theorem query_term1 (g : Finset (Fin S.L) × S.Label) (idx : ℕ) (hidx : idx < (S.members g).length)
    (U : Data) (j : Fin m) (y : Addr S m f) (price cap : ℕ) (hf : 0 < f)
    (hc : RectangleCallbackLedgerRAM.AtWidth h (f * (2 * (S.auxDim + 1))) price cap) :
    ChargedRectangleReadoutRAM.term (chargedPlan1 m f t hL g j).1.2.2
        (ChargedRectangleBoundaryRAM.images h f (2 ^ (f * (2 * (m + S.auxDim))))
          (chargedPlan1 m f t hL g j).2 U) idx 0
        ((bits _).loc (original m S.auxDim f y)) 0 =
      ∑ l : Fin (S.members g).length, ∑ x : Addr S m f,
        (2 : ℂ) ^ ((S.auxDim + 1) * f) *
          (S.frames hL S.auxIndex).bundle ((S.members g).getD l (S.labelOf 0))
            ((S.members g).getD idx (S.labelOf 0)) j y x *
          cell U (S.labelCode ((S.members g).getD l (S.labelOf 0))) 0
            ((bits _).loc (original m S.auxDim f x)) := by
  let Ms := S.members g
  let q := cq1 m f hL Ms j
  let T := dstChart (f := f) hL (Ms.getD idx (S.labelOf 0)) j
  have hq : AdaptiveDFT.ChargedRectangleQueriesRAM.atQuery (chargedPlan1 m f t hL g j).2 0 = q := by
    simp only [AdaptiveDFT.ChargedRectangleQueriesRAM.atQuery, chargedPlan1,
      AdaptiveDFT.ChargedRectangleBoundaryRAM.plan, Tape.look_tab, q, Ms]
    rfl
  have hchart : ChargedRectangleReadoutRAM.chart (chargedPlan1 m f t hL g j).1.2.2 0 idx = T.tape := by
    simp only [ChargedRectangleReadoutRAM.chart, chargedPlan1,
      AdaptiveDFT.ChargedRectangleBoundaryRAM.plan, Tape.look_tab, T, Ms]
    rw [if_pos Nat.one_pos, Tape.look_tab, if_pos hidx]
  have hrow : ChargedRectangleReadoutRAM.queryRow
      (ChargedRectangleBoundaryRAM.images h f (2 ^ (f * (2 * (m + S.auxDim))))
          (chargedPlan1 m f t hL g j).2 U) 0 0 =
      ((AdaptiveDFT.ChargedRectangleQueriesRAM.queryImage h f (2 ^ (f * (2 * (m + S.auxDim)))) U q).look
        0 (Tape.empty _)) := by
    have hj : 0 < (chargedPlan1 m f t hL g j).2.len := Nat.one_pos
    simp only [ChargedRectangleReadoutRAM.queryRow, ChargedRectangleBoundaryRAM.images,
      Tape.look_tab, if_pos hj, hq]
  have hz : q.2.1.look 0 0 = 1 := by
    show oneRank.look 0 0 = 1
    unfold oneRank; rw [Tape.look_tab, if_pos Nat.one_pos]
  unfold ChargedRectangleReadoutRAM.term
  rw [hchart, hrow]
  change FreeRectangleEndpointsRAM.signed (code T (original m S.auxDim f y)).2
    (((AdaptiveDFT.ChargedRectangleQueriesRAM.queryImage h f (2 ^ (f * (2 * (m + S.auxDim)))) U q).look
        0 (Tape.empty _)).look (code T (original m S.auxDim f y)).1 0) = _
  have hr : 0 < q.2.1.len := Nat.one_pos
  let Sc : Fin Ms.length → Chart (f * q.1.1.len) := fun l => srcChart (f := f) hL (Ms.getD l (S.labelOf 0)) j
  have hF : 0 < q.1.1.len := by change 0 < 2 * (m + S.auxDim); have := j.isLt; omega
  have hcard : (AdaptiveDFT.LinearBundleRAM.axes q.1.1).card = 2 * (S.auxDim + 1) := axes_active j
  have hu : 0 < f * (AdaptiveDFT.LinearBundleRAM.axes q.1.1).card := by rw [hcard]; positivity
  have hp : RectangleCallbackLedgerRAM.AtWidth h (f * (AdaptiveDFT.LinearBundleRAM.axes q.1.1).card) price cap := by
    rw [hcard]; exact hc
  have hterm : ∀ (l : Fin Ms.length) x,
      ChargedRectangleSourceRAM.term (q.2.2.look l.val ChargedRectangleSourceRAM.Descriptor.blank) U (q.2.1.look 0 0)
        (code (Sc l) x).1 = FreeRectangleEndpointsRAM.signed (code (Sc l) x).2
          (scalar U (S.labelCode (Ms.getD l (S.labelOf 0))) (q.2.1.look 0 0) ((bits _).loc x)) := by
    intro l x
    let v := Ms.getD l (S.labelOf 0)
    let e := Multiscale.Transport.colMap (Equiv.ofBijective _ (chargedSrcCol_bijective hL v j))
    let s : Bits (2 * (m + S.auxDim)) → F := chirpCol j ∘ Multiscale.Transport.colSplit
    have hd : q.2.2.look l.val ChargedRectangleSourceRAM.Descriptor.blank =
        (S.labelCode v, (S.srcChartInv m f hL v j).tape) := by
      simp only [q, cq1, Tape.look_tab, if_pos l.isLt, v]
    have hc1 : code (Sc l) x = ((bits _).loc (ColumnChart.lift (f := f) e x),
        (ColumnChart.signOf (f := f) s x).val) := ColumnChart.code_chart (f := f) e s x
    have hc2 : (S.srcChartInv m f hL v j).tape.look ((bits _).loc (ColumnChart.lift (f := f) e x)) (0, 0) =
        ((bits _).loc x, (ColumnChart.signOf (f := f) s x).val) := by
      have := ColumnChart.code_chart (f := f) e.symm (s ∘ e.symm) (ColumnChart.lift (f := f) e x)
      rw [lift_symm_lift (f := f) (n := 2 * (m + S.auxDim)) e x,
        signOf_lift (f := f) (n := 2 * (m + S.auxDim)) e s x] at this
      exact this
    rw [hd, hc1]
    unfold ChargedRectangleSourceRAM.term
    dsimp only
    rw [hc2]
    rfl
  have hR := ChargedBundleSemantics.readout h f U q Sc T (fun l => S.labelCode (Ms.getD l (S.labelOf 0))) 0 hr
    (original m S.auxDim f y) price cap hF hu hp rfl hterm
  dsimp only at hR
  refine hR.trans ?_
  rw [hz]
  show (if (1 : ℕ) = 0 then (0 : ℂ) else
    ∑ l : Fin Ms.length, ∑ x : Bits (f * (2 * (m + S.auxDim))),
      crossed (AdaptiveDFT.LinearBundleRAM.selected (activeFlags (S := S) j))
        (srcChart (f := f) hL (Ms.getD l (S.labelOf 0)) j) T (original m S.auxDim f y) x *
      scalar U (S.labelCode (Ms.getD l (S.labelOf 0))) 1 ((bits _).loc x)) = _
  rw [if_neg one_ne_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Fintype.sum_equiv (original m S.auxDim f).symm _ _ fun x => ?_
  conv_lhs => rw [← (original m S.auxDim f).apply_symm_apply x]
  rw [charged_crossed]
  rfl

theorem piece_cell1 (j : Fin m) (U : Data) (hrun : ChargedRun1 t hL h (f := f) j U)
    (price cap : ℕ) (hf : 0 < f)
    (hc : RectangleCallbackLedgerRAM.AtWidth h (f * (2 * (S.auxDim + 1))) price cap)
    (k : ℕ) (hk : k < (S.chargedGroups).length) (g : Finset (Fin S.L) × S.Label)
    (hg : (S.chargedGroups).getD k (∅, fun _ => 0) = g) (idx : ℕ)
    (hidx : idx < (S.members g).length) (y : Addr S m f) :
    let Ms := S.members g
    cell ((PreparedGradeBoundaryRAM.pieceImage h (chargedPrepared1 m f t hL j).2.2.2 U).look k
        (Tape.empty _)) idx 0 ((bits _).loc (original m S.auxDim f y)) =
      ((ChargedMask.coeff S.r S.p₀ g.1 : ℚ) : ℂ) *
        ∑ l : Fin Ms.length, ∑ x : Addr S m f,
          (S.frames hL S.auxIndex).bundle (Ms.getD l (S.labelOf 0)) (Ms.getD idx (S.labelOf 0)) j y x *
            cell U (S.labelCode (Ms.getD l (S.labelOf 0))) 0 ((bits _).loc (original m S.auxDim f x)) := by
  subst hg
  intro Ms
  have hk' : k < (chargedPrepared1 m f t hL j).2.2.2.len := hk
  have hx : (bits _).loc (original m S.auxDim f y) < 2 ^ (f * (2 * (m + S.auxDim))) := (bits _).bd _
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  have hp : (PreparedGradeBoundaryRAM.pieceImage h (chargedPrepared1 m f t hL j).2.2.2 U).look k
      (Tape.empty _) = (PreparedGradeBoundaryRAM.piece h (chargedPrepared1 m f t hL j).2.2.2 U k).val := by
    simp only [PreparedGradeBoundaryRAM.pieceImage, Tape.look_tab, if_pos hk']
  rw [hp, hrun k hk]
  unfold ChargedRectangleBoundaryRAM.image
  simp only [cell, ChargedRectangleReadoutRAM.output, Tape.look_tab, if_pos hidx, if_pos hr0,
    if_pos hx]
  change _ * ∑ j ∈ range 1, _ = _
  rw [Finset.sum_range_one]
  rw [query_term1 t hL h _ idx hidx U j y price cap hf hc]
  have h2 : (2 : ℂ) ^ ((S.auxDim + 1) * f) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp
  rfl

/-- One query's charged sum over a source label. -/
def cX1 (j : Fin m) (U : Data) (w : S.Label) (y : Addr S m f) (v : S.Label) : ℂ :=
  ∑ x : Addr S m f, (S.frames hL S.auxIndex).bundle v w j y x *
    cell U (S.labelCode v) 0 ((bits _).loc (original m S.auxDim f x))

/-- The value of one charged group, as a sum over its members. -/
def gVal1 (j : Fin m) (U : Data) (w : S.Label) (y : Addr S m f) (g : Finset (Fin S.L) × S.Label) : ℂ :=
  ∑ l : Fin (S.members g).length, cX1 hL j U w y ((S.members g).getD l (S.labelOf 0))

/-- The value of one position set. -/
def sVal1 (j : Fin m) (U : Data) (w : S.Label) (y : Addr S m f) (J : Finset (Fin S.L)) : ℂ :=
  ∑ v, if S.Agree J v w then cX1 hL j U w y v else 0

theorem gVal1_eq (hlab : LabelFacts S) (j : Fin m) (U : Data) (w : S.Label) (y : Addr S m f)
    (g : Finset (Fin S.L) × S.Label) (hg : S.Agree g.1 w g.2) :
    gVal1 hL j U w y g = sVal1 hL j U w y g.1 := by
  unfold gVal1 sVal1
  refine (members_sum hlab g _).trans (Finset.sum_congr rfl fun v _ => ?_)
  have hiff : S.Agree g.1 v g.2 ↔ S.Agree g.1 v w := by
    constructor
    · intro h p hp; rw [h p hp, hg p hp]
    · intro h p hp; rw [h p hp, ← hg p hp]
  by_cases h1 : S.Agree g.1 v w
  · rw [if_pos h1, if_pos (hiff.mpr h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h))]

theorem final_algebra1 {ι ν : Type*} [Fintype ι] [Fintype ν]
    (c : ι → ℂ) (A : ι → ν → Prop) [∀ i v, Decidable (A i v)] (X : ν → ℂ) :
    ∑ J, c J * (∑ v, if A J v then X v else 0) = ∑ v, (∑ J, c J * if A J v then 1 else 0) * X v := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun J _ => ?_
  split_ifs <;> ring

/-- The charged value of one edge. -/
theorem charged_value1 (hlab : LabelFacts S) (hf : 0 < f) (j : Fin m) (U : Data)
    (hrun : ChargedRun1 t hL h (f := f) j U) (price cap : ℕ)
    (hc : RectangleCallbackLedgerRAM.AtWidth h (f * (2 * (S.auxDim + 1))) price cap)
    (w : S.Label) (y : Addr S m f) :
    cell (chargedOut m f t hL h j U) (S.labelCode w) 0 ((bits _).loc (original m S.auxDim f y)) =
      ∑ v : S.Label, ((S.charged v w : ℚ) : ℂ) *
        ∑ x, (S.frames hL S.auxIndex).bundle v w j y x *
          cell U (S.labelCode v) 0 ((bits _).loc (original m S.auxDim f x)) := by
  let P := chargedPrepared1 m f t hL j
  let xo := (bits (f * (2 * (m + S.auxDim)))).loc (original m S.auxDim f y)
  have hw : S.labelCode w < (S.chargedDirectory).len := hlab.code_lt w
  have hx : xo < 2 ^ (f * (2 * (m + S.auxDim))) := (bits _).bd _
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  have hout : cell (chargedOut m f t hL h j U) (S.labelCode w) 0 xo =
      RectangleBankAccumulationRAM.sumTo
        (PreparedGradeBoundaryRAM.pieceImage h P.2.2.2 U)
        (PreparedGradeBoundaryRAM.identityImage (2 ^ (f * (2 * (m + S.auxDim)))) (Tape.tab 0 fun _ => 0) U)
        (RectangleBankAccumulationRAM.entries S.chargedDirectory (S.labelCode w)) (S.labelCode w) 0 xo
        (RectangleBankAccumulationRAM.entries S.chargedDirectory (S.labelCode w)).len := by
    show cell (RectangleBankAccumulationRAM.output ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim))))
      S.chargedDirectory (PreparedGradeBoundaryRAM.pieceImage h P.2.2.2 U)
      (PreparedGradeBoundaryRAM.identityImage (2 ^ (f * (2 * (m + S.auxDim)))) (Tape.tab 0 fun _ => 0) U))
      (S.labelCode w) 0 xo = _
    simp only [RectangleBankAccumulationRAM.output, cell, Tape.look_tab, if_pos hw, if_pos hr0,
      if_pos hx]
  rw [hout]
  unfold RectangleBankAccumulationRAM.sumTo
  rw [cell_identity_empty, zero_add]
  unfold RectangleBankAccumulationRAM.entries chargedDirectory
  rw [Tape.look_tab, if_pos (hlab.code_lt w)]
  simp only [hlab.of_code]
  refine (sum_tab_getD _ _ (fun e : ℕ × ℕ => cell
    ((PreparedGradeBoundaryRAM.pieceImage h P.2.2.2 U).look e.1 (Tape.empty _)) e.2 0 xo)).trans ?_
  refine (sum_filterMap _ _ _).trans ?_
  rw [List.map_congr_left (g := fun a : (Finset (Fin S.L) × S.Label) × ℕ =>
    if w ∈ S.members a.1 then ((ChargedMask.coeff S.r S.p₀ a.1.1 : ℚ) : ℂ) *
      gVal1 hL j U w y a.1 else 0) ?_]
  · rw [show (fun a : (Finset (Fin S.L) × S.Label) × ℕ =>
        if w ∈ S.members a.1 then ((ChargedMask.coeff S.r S.p₀ a.1.1 : ℚ) : ℂ) *
          gVal1 hL j U w y a.1 else 0) =
        (fun g : Finset (Fin S.L) × S.Label =>
        if w ∈ S.members g then ((ChargedMask.coeff S.r S.p₀ g.1 : ℚ) : ℂ) *
          gVal1 hL j U w y g else 0) ∘ Prod.fst from rfl, ← List.map_map,
      List.zipIdx_map_fst]
    rw [groups_sum hlab w (sVal1 hL j U w y) (gVal1 hL j U w y) (gVal1_eq hL hlab j U w y)]
    unfold sVal1
    rw [final_algebra1]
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
      rw [piece_cell1 t hL h j U hrun price cap hf hc k hk g hg' _ hidx y]
      rw [hgw]
      rfl
    · simp [hm]

end
end Cube.Edge


