-- Prove2me | Definitions.hex_11.hex_0d.Def_DSubmissionCubeEdgeValueLinear
-- name    : DSubmissionCubeEdgeValueLinear
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:26:48.451898+00:00
-- url     : https://prove2.me/theorems/110d15f1-7fe2-544f-8cf4-47d233f79872
-- title:
--   D module Submission.Cube.EdgeValueLinear
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_d8.hex_13.Def_DSubmissionCubeEdgeValueFree2
import Definitions.hex_53.hex_67.Def_DSubmissionAdaptiveNativeAdaptiveLabelFrames
import Definitions.hex_e4.hex_f5.Def_DSubmissionAdaptiveNativeMiddleGradeTraversalRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_c9.hex_21.Def_DSubmissionMultiscaleLabels2
import Definitions.hex_e8.hex_d7.Def_DSubmissionMultiscaleCompositePlain2
import Definitions.hex_39.hex_0f.Def_DSubmissionMultiscaleComposite2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The destination side of a cube edge is additive

`finish_add`: the destination side `finishV` of the cellwise sum `addV u v` of two
accumulators is the sum of the destination sides, on every label row. Each sub-stage is
linear in its input for arbitrary input: the destination endpoint image
(`FreeBundleZero.target`), the accumulation into the egress leaves
(`FreeRects.cell_output`), the egress tree and final chirp (`egress_side1`, from an
arbitrary leaf bank), and the injection of the pending charged row. -/

namespace Cube.Edge
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular addBank addBank_at)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open Multiscale Multiscale.Shape
noncomputable section

/-- Injection keeps the shape of its first bank (as `BoundaryOK.addBank_shape`). -/
theorem addBank_rect (c : ℂ) (u v : Data) (W R V : ℕ) (hu : Rectangular W R V u) :
    Rectangular W R V (addBank c u v) := by
  refine ⟨hu.1, fun l hl => ?_⟩
  change ((Tape.tab u.len _).look l (Tape.empty _)).len = R ∧ _
  rw [Tape.look_tab, if_pos (hu.1 ▸ hl)]
  refine ⟨(hu.2 l hl).1, fun r hr => ?_⟩
  change (((Tape.tab u.len _).look l (Tape.empty _)).look r (Tape.empty _)).len = V
  rw [Tape.look_tab, if_pos (hu.1 ▸ hl)]
  change ((Tape.tab (u.look l (Tape.empty _)).len _).look r (Tape.empty _)).len = V
  rw [Tape.look_tab, if_pos ((hu.2 l hl).1 ▸ hr)]
  exact (hu.2 l hl).2 r hr

/-- A cell of an injected bank, in the `cell` notation. -/
theorem cell_addBank (c : ℂ) (u v : Data) (W R V : ℕ) (hu : Rectangular W R V u)
    (l r x : ℕ) (hl : l < W) (hr : r < R) (hx : x < V) :
    cell (addBank c u v) l r x = cell u l r x + c * cell v l r x :=
  addBank_at c u v W R V hu l r x hl hr hx

variable {S : Shape} (B : S.Banks) (m f t : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-! ## Shapes -/

/-- The shape of an accumulator: a row bank and one local bank per key. -/
def AccShape (u : Acc.T) : Prop :=
  Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) u.1 ∧
    u.2.len = nKeys B ∧ ∀ k < nKeys B,
      Rectangular (2 ^ S.ell (keyAt B k)) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim))))
        (u.2.look k (Tape.empty _))

theorem chargedOut_rect (j : Fin m) (U : Data) :
    Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim))))
      (chargedOut m f t hL h j U) := by
  have := PreparedGradeBoundaryRAM.image_rectangular h ((2 * t).choose 0)
    (2 ^ (f * (2 * (m + S.auxDim)))) (Tape.tab 0 fun _ => 0) (S.chargedDirectory)
    (chargedPrepared1 m f t hL j).2.2.2 U
  rwa [show (S.chargedDirectory).len = 2 ^ S.labelBits from Tape.len_tab _ _] at this

/-- Every contribution has the accumulator shape. -/
theorem mixV_shape (j : Fin m) (c : Cache.T) : AccShape B m f t (mixV B m f t hL h j c) := by
  refine ⟨chargedOut_rect m f t hL h j c.1, Tape.len_tab _ _, fun k hk => ?_⟩
  simp only [mixV, Tape.look_tab, if_pos hk]
  have := FreeQueryMixingRAM.image_rectangular (S.ell (keyAt B k)) (2 ^ (f * (2 * (m + S.auxDim))))
    ((2 * t).choose 0) (spectrum B (keyAt B k)) (edgeQueries B m f (keyAt B k) j)
    (c.2.look k (Tape.empty _))
  rwa [show (spectrum B (keyAt B k)).len = 2 ^ S.ell (keyAt B k) from Tape.len_tab _ _] at this

/-- Sums keep the accumulator shape. -/
theorem addV_shape (u v : Acc.T) (hu : AccShape B m f t u) : AccShape B m f t (addV u v) := by
  refine ⟨addBank_rect 1 _ _ _ _ _ hu.1, by rw [← hu.2.1]; exact Tape.len_tab _ _, fun k hk => ?_⟩
  simp only [addV, Tape.look_tab, if_pos (hu.2.1 ▸ hk : k < u.2.len)]
  exact addBank_rect 1 _ _ _ _ _ (hu.2.2 k hk)

/-! ## Additivity of the stages -/

/-- The destination endpoint image is additive, at every local label. -/
theorem dst_add (hf : 0 < f) (hH : 0 < m + S.auxDim) (σ : S.Key) (price cap : ℕ)
    (hc : AtWidth h (f * (2 * S.hdOf σ)) price cap) (Y Y' : Data)
    (hY : Rectangular (2 ^ S.ell σ) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) Y)
    (hY' : Rectangular (2 ^ S.ell σ) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) Y')
    (e : ℕ) (x' : Bits (f * (2 * (m + S.auxDim)))) :
    cell (dstImage B m f t h σ (addBank 1 Y Y')) e 0 ((bits _).loc x') =
      cell (dstImage B m f t h σ Y) e 0 ((bits _).loc x') +
        cell (dstImage B m f t h σ Y') e 0 ((bits _).loc x') := by
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  let D := (S.freePlan B m f t 0 0 σ).2.2.2
  have hDlen : D.len = 2 ^ S.ell σ := Tape.len_tab _ _
  by_cases he : e < 2 ^ S.ell σ
  swap
  · have h0 : ∀ Z : Data, cell (dstImage B m f t h σ Z) e 0 ((bits _).loc x') = 0 := by
      intro Z
      unfold dstImage FreeRectangleEndpointsRAM.image cell
      rw [Tape.look_of_le _ _ (show (Tape.tab D.len _).len ≤ e by
          simp only [Tape.len_tab, hDlen]; omega),
        Tape.look_of_le _ _ (show (Tape.empty (Tape ℂ)).len ≤ 0 from le_rfl),
        Tape.look_of_le _ _ (show (Tape.empty ℂ).len ≤ _ from Nat.zero_le _)]
    rw [h0, h0, h0, add_zero]
  let C := S.chartOf m f (S.dstHalvesOf B σ (S.dstLabel B σ (unpackLocal (S.ell σ) e)))
  have hmap : FreeRectangleEndpointsRAM.mapAt D e = C.tape := by
    simp only [FreeRectangleEndpointsRAM.mapAt, D, freePlan, FreeRectangleBoundaryRAM.plan,
      Tape.look_tab, if_pos he, C]
  have hspan : m + S.hdOf σ ≤ m + S.auxDim := by have := hdOf_le σ; omega
  have formula : ∀ Z : Data,
      ((Z.look e (Tape.empty _)).look 0 (Tape.empty _)).len = 2 ^ (f * (2 * (m + S.auxDim))) →
      cell (dstImage B m f t h σ Z) e 0 ((bits _).loc x') =
        ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ * ∑ x : Bits (f * (2 * (m + S.auxDim))),
          FreeBundleSemantics.targetEntry (m := m) (h := S.hdOf σ) C x' x * cell Z e 0 ((bits _).loc x) := by
    intro Z hZ
    unfold dstImage FreeRectangleEndpointsRAM.image cell
    rw [Tape.look_tab, if_pos (show e < D.len by rw [hDlen]; exact he), Tape.look_tab,
      if_pos hr0, hmap]
    exact FreeBundleZero.target h (m + S.auxDim) m (S.hdOf σ) f _ _ C hH hspan hf hZ price cap hc x'
  have hlen : ∀ Z : Data,
      Rectangular (2 ^ S.ell σ) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) Z →
      ((Z.look e (Tape.empty _)).look 0 (Tape.empty _)).len = 2 ^ (f * (2 * (m + S.auxDim))) :=
    fun Z hZ => (hZ.2 e he).2 0 hr0
  rw [formula _ (hlen _ (addBank_rect 1 _ _ _ _ _ hY)), formula _ (hlen _ hY), formula _ (hlen _ hY'),
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cell_addBank 1 Y Y' _ _ _ hY e 0 _ he hr0 ((bits _).bd x), one_mul, mul_add]

/-- The destination pieces of a sum of accumulators. -/
theorem pieces_add (hf : 0 < f) (hH : 0 < m + S.auxDim) (price cap : ℕ)
    (hc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hdOf σ)) price cap)
    (u v : Acc.T) (hu : AccShape B m f t u) (hv : AccShape B m f t v) (k e : ℕ)
    (x' : Bits (f * (2 * (m + S.auxDim)))) :
    let Ps : Tape Data → Tape Data := fun Bs =>
      Tape.tab (nKeys B) fun k => dstImage B m f t h (keyAt B k) (Bs.look k (Tape.empty _))
    cell ((Ps (addV u v).2).look k (Tape.empty _)) e 0 ((bits _).loc x') =
      cell ((Ps u.2).look k (Tape.empty _)) e 0 ((bits _).loc x') +
        cell ((Ps v.2).look k (Tape.empty _)) e 0 ((bits _).loc x') := by
  intro Ps
  by_cases hk : k < nKeys B
  swap
  · have h0 : ∀ Bs : Tape Data, cell ((Ps Bs).look k (Tape.empty _)) e 0 ((bits _).loc x') = 0 := by
      intro Bs
      unfold cell
      rw [Tape.look_of_le _ _ (show (Ps Bs).len ≤ k from by simp only [Ps, Tape.len_tab]; omega),
        Tape.look_of_le _ _ (show (Tape.empty (Tape (Tape ℂ))).len ≤ e from Nat.zero_le _),
        Tape.look_of_le _ _ (show (Tape.empty (Tape ℂ)).len ≤ 0 from le_rfl),
        Tape.look_of_le _ _ (show (Tape.empty ℂ).len ≤ _ from Nat.zero_le _)]
    rw [h0, h0, h0, add_zero]
  have hmem : keyAt B k ∈ S.keyList B := by
    unfold keyAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  simp only [Ps, Tape.look_tab, if_pos hk]
  have hadd : (addV u v).2.look k (Tape.empty _) =
      addBank 1 (u.2.look k (Tape.empty _)) (v.2.look k (Tape.empty _)) := by
    simp only [addV, Tape.look_tab, if_pos (hu.2.1 ▸ hk : k < u.2.len)]
  rw [hadd]
  exact dst_add B m f t h hf hH (keyAt B k) price cap (hc _ hmem) _ _ (hu.2.2 k hk) (hv.2.2 k hk) e x'

/-- The accumulated leaf bank of a sum of accumulators. -/
theorem leafBank_add (hf : 0 < f) (hH : 0 < m + S.auxDim) (price cap : ℕ)
    (hc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hdOf σ)) price cap)
    (u v : Acc.T) (hu : AccShape B m f t u) (hv : AccShape B m f t v) (e : ℕ)
    (he : e < (S.level B (dstOK S B) S.d).length) (x' : Bits (f * (2 * (m + S.auxDim)))) :
    cell (leafBank B m f t h (addV u v).2) e 0 ((bits _).loc x') =
      cell (leafBank B m f t h u.2) e 0 ((bits _).loc x') +
        cell (leafBank B m f t h v.2) e 0 ((bits _).loc x') := by
  have he' : e < (S.freeDirectory B).len := he
  have hx : (bits (f * (2 * (m + S.auxDim)))).loc x' < 2 ^ (f * (2 * (m + S.auxDim))) := (bits _).bd x'
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  unfold leafBank
  simp only [cell_output _ _ (S.freeDirectory B) _ _ _ _ _ he' hr0 hx, RectangleBankAccumulationRAM.sumTo,
    cell_emptyVal, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact pieces_add B m f t h hf hH price cap hc u v hu hv _ _ x'

/-- The free destination side of a sum of accumulators. -/
theorem freeFinish_add (hf : 0 < f) (hH : 0 < m + S.auxDim) (price : ℕ → ℕ → ℕ) (cap : ℕ)
    (hw : TreeWidths B m f h price cap) (rp : ℕ)
    (hc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hdOf σ)) rp cap)
    (u v : Acc.T) (hu : AccShape B m f t u) (hv : AccShape B m f t v)
    (w : S.Label) (y : Addr S m f) :
    cell (freeFinish B m f t hL h (addV u v).2) (S.labelCode w) 0 ((bits _).loc (original m S.auxDim f y)) =
      cell (freeFinish B m f t hL h u.2) (S.labelCode w) 0 ((bits _).loc (original m S.auxDim f y)) +
        cell (freeFinish B m f t hL h v.2) (S.labelCode w) 0 ((bits _).loc (original m S.auxDim f y)) := by
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  have side := fun Bs : Tape Data => egress_side1 B m f t hL h 0 0 hf hH (leafBank B m f t h Bs)
    (leafBank_rect B m f t h Bs) price cap hw w 0 hr0 y
  unfold freeFinish
  dsimp only
  dsimp only at side
  rw [side, side, side, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [leafBank_add B m f t h hf hH rp cap hc u v hu hv l
    (Finset.mem_range.mp (Finset.mem_filter.mp hl).1) y', mul_add]

/-- The destination side has the shape of a row bank. -/
theorem finishV_rect (hf : 0 < f) (hH : 0 < m + S.auxDim) (price : ℕ → ℕ → ℕ) (cap : ℕ)
    (hw : TreeWidths B m f h price cap) (u : Acc.T) :
    Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim))))
      (finishV B m f t hL h u) :=
  addBank_rect 1 _ _ _ _ _ (freeFinish_rect B m f t hL h hf hH price cap hw u.2)

/-- **Linearity of the destination side**: on every label row, the destination side
of a sum of accumulators is the sum of their destination sides. -/
theorem finish_add (hlab : LabelFacts S) (hf : 0 < f) (hH : 0 < m + S.auxDim)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap) (rp : ℕ)
    (hc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hdOf σ)) rp cap)
    (u v : Acc.T) (hu : AccShape B m f t u) (hv : AccShape B m f t v)
    (l : ℕ) (hl : l < 2 ^ S.labelBits) :
    (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (finishV B m f t hL h (addV u v)) l 0 x.val) =
      (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (finishV B m f t hL h u) l 0 x.val) +
        (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (finishV B m f t hL h v) l 0 x.val) := by
  funext x
  obtain ⟨y, rfl⟩ := (PackedWalshGauge.address m S.auxDim f).surjective x
  obtain ⟨w, rfl⟩ : ∃ w : S.Label, S.labelCode w = l := ⟨_, hlab.code_of l hl⟩
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  have hloc : ((PackedWalshGauge.address m S.auxDim f) y).val = (bits _).loc (original m S.auxDim f y) :=
    (FreeFrameEndpointEntry.original_loc y).symm
  have hx : (bits (f * (2 * (m + S.auxDim)))).loc (original m S.auxDim f y) < 2 ^ (f * (2 * (m + S.auxDim))) :=
    (bits _).bd _
  have hcw := hlab.code_lt w
  rw [Pi.add_apply]
  show cell (finishV B m f t hL h (addV u v)) (S.labelCode w) 0 _ =
    cell (finishV B m f t hL h u) (S.labelCode w) 0 _ + cell (finishV B m f t hL h v) (S.labelCode w) 0 _
  rw [hloc]
  unfold finishV
  rw [cell_addBank 1 _ _ _ _ _ (freeFinish_rect B m f t hL h hf hH price cap hw _) _ _ _ hcw hr0 hx,
    cell_addBank 1 _ _ _ _ _ (freeFinish_rect B m f t hL h hf hH price cap hw _) _ _ _ hcw hr0 hx,
    cell_addBank 1 _ _ _ _ _ (freeFinish_rect B m f t hL h hf hH price cap hw _) _ _ _ hcw hr0 hx,
    freeFinish_add B m f t hL h hf hH price cap hw rp hc u v hu hv w y]
  rw [show (addV u v).1 = addBank 1 u.1 v.1 from rfl,
    cell_addBank 1 _ _ _ _ _ hu.1 _ _ _ hcw hr0 hx]
  ring

/-- The finished row is the old row plus the destination side. -/
theorem finV_rows (row0 : Data) (hrow : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0)
      (2 ^ (f * (2 * (m + S.auxDim)))) row0)
    (u : Acc.T) (l : ℕ) (hl : l < 2 ^ S.labelBits) :
    (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (finV B m f t hL h row0 u) l 0 x.val) =
      (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell row0 l 0 x.val) +
        (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (finishV B m f t hL h u) l 0 x.val) := by
  funext x
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  have hx : x.val < 2 ^ (f * (2 * (m + S.auxDim))) := by
    have := x.isLt
    exact this.trans_eq (by rw [show 2 * (m + S.auxDim) * f = f * (2 * (m + S.auxDim)) by ring])
  rw [Pi.add_apply]
  show cell (finV B m f t hL h row0 u) l 0 x.val = cell row0 l 0 x.val + cell (finishV B m f t hL h u) l 0 x.val
  unfold finV
  rw [cell_addBank 1 _ _ _ _ _ hrow _ _ _ hl hr0 hx, one_mul]

theorem finV_rect (row0 : Data)
    (hrow : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) row0)
    (u : Acc.T) :
    Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim))))
      (finV B m f t hL h row0 u) :=
  addBank_rect 1 _ _ _ _ _ hrow

end
end Cube.Edge


