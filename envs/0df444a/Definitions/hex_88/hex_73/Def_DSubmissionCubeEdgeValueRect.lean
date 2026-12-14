-- Prove2me | Definitions.hex_88.hex_73.Def_DSubmissionCubeEdgeValueRect
-- name    : DSubmissionCubeEdgeValueRect
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:52:29.677004+00:00
-- url     : https://prove2.me/theorems/8873f719-740a-58a2-9f83-1865962717b2
-- title:
--   D module Submission.Cube.EdgeValueRect
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_8b.hex_7c.Def_DSubmissionCubeEdgePlan
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
import Definitions.hex_7e.hex_cc.Def_DSubmissionAdaptiveNativeLinearCoverFamilyRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_3b.hex_d6.Def_DSubmissionAdaptiveNativeChargedBundleSemantics
import Definitions.hex_29.hex_fb.Def_DSubmissionAdaptiveNativeFreeRectangleEndpointsRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_2a.hex_e3.Def_DSubmissionMultiscaleEndpointPlain
import Definitions.hex_01.hex_e5.Def_DSubmissionMultiscaleCosetLetters
import Definitions.hex_43.hex_20.Def_DSubmissionMultiscaleRectangleAction
import Definitions.hex_0a.hex_e8.Def_DSubmissionMultiscaleFreeSides2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # One-query free rectangles of a cube edge

The one-query version of `Multiscale.RectangleAction.image` (`image1`), the free piece
of key `σ` with the edge query tape (`free_piece_value1`), and their accumulation into
the egress leaves (`free_rects_value1`). Adapted from `Multiscale.RectangleAction`,
`Multiscale.FreeRects` (the `Σ_j` over the query tape collapses to the single query). -/

namespace Cube.Edge
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open AdaptiveDFT.ChargedBundleSemantics (Chart)
open AdaptiveDFT.FreeRectangleEndpointsRAM (dataRow mapAt)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open Multiscale Multiscale.Shape
open Multiscale.RectangleAction (Local coeff)
open Multiscale.RectangleAction
noncomputable section

theorem tab_congr {α : Type*} {n : ℕ} {g g' : ℕ → α} (hg : ∀ k < n, g k = g' k) :
    Tape.tab n g = Tape.tab n g' := by
  unfold Tape.tab
  congr 1
  funext i
  exact hg i i.isLt

/-- One-query output of a free rectangle on arbitrary data (row `0`, rank `1`). -/
theorem image1 {H m f ell : ℕ} (hs hd : ℕ) (use : Handler ChildPort) (rin rout : ℕ) (hf : 0 < f)
    (hspan : ∀ dst : Bool, m + (if dst then hd else hs) ≤ H) (hin : 0 < rin) (hout : 0 < rout)
    (scale : ℂ) (S D : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spec : Tape ℂ)
    (A Bt : FreeQueryMixingRAM.Routes.T) (X : Data)
    (hSpec : spec.len = 2^ell) (hS : S.len = 2^ell) (hD : D.len = 2^ell)
    (E : Bool → Local ell → Chart (f*(2*H)))
    (RC : Bool → Fin m → Local ell → Chart (f*(2*H))) (j : Fin m)
    (hC : ∀ dst b, mapAt (if dst then D else S) (FlatLabelConvolutionRAM.pack ell b) = (E dst b).tape)
    (hA : ∀ b, A.look (FlatLabelConvolutionRAM.pack ell b) (Tape.empty _) = (RC false j b).tape)
    (hB : ∀ b, Bt.look (FlatLabelConvolutionRAM.pack ell b) (Tape.empty _) = (RC true j b).tape)
    (price : Bool → ℕ) (cap : ℕ)
    (huse : ∀ dst : Bool, AtWidth use (f*(2*(if dst then hd else hs))) (price dst) cap)
    (hcap : spec.len + 2*(spec.len*2^(f*(2*H))) + 2^(f*(2*H))*2^ell + rin + ell + 5 ≤ cap)
    (mask : Local ell → ℂ)
    (hspec : ∀ u, spec.look (FlatLabelConvolutionRAM.pack ell u) 0 =
      AdaptiveLinearCover.walsh mask u / Fintype.card (Local ell))
    (t : Local ell) (y : Bits (f*(2*H))) :
    let V := 2^(f*(2*H))
    let Q : Tape FreeQueryMixingRAM.Query.T := Tape.tab 1 fun _ => (Edge.oneRank, A, Bt)
    FreeQueryMixingRAM.valueAt (FreeRectangleBoundaryRAM.image use H m hs hd f rin rout ell V scale S D spec Q X)
      (FlatLabelConvolutionRAM.pack ell t) 0 ((bits _).loc y) =
    ∑ b : Local ell, scale * mask (t + b) *
      ∑ x : Bits (f*(2*H)), coeff hs hd E RC j b t y x *
        (dataRow false S X (FlatLabelConvolutionRAM.pack ell b) 0).look ((bits _).loc x) 0 := by
  classical
  intro V Q
  have hsp : m+hs ≤ H := hspan false
  have hdp : m+hd ≤ H := hspan true
  have hh : 0 < H := by have := j.isLt; omega
  have h := FreeBundleZero.target_queries use H m hs hd f rin rout ell scale S D spec Q X
    (FlatLabelConvolutionRAM.pack ell t) 0
    hh hdp hf (hD ▸ FlatLabelConvolutionRAM.pack_lt _ _) (hSpec ▸ FlatLabelConvolutionRAM.pack_lt _ _)
    hout (E true t) (hC true t) (price true) cap (huse true) y
  rw [h, show Q.len = 1 from rfl, Finset.sum_range_one]
  have hq : FreeQueryMixingRAM.queryAt Q 0 = (Edge.oneRank, A, Bt) := by
    change (Tape.tab 1 _).look 0 _ = _
    rw [Tape.look_tab, if_pos (by norm_num)]
  have hr1 : Edge.oneRank.look 0 0 = 1 := by
    unfold Edge.oneRank; rw [Tape.look_tab, if_pos (by norm_num)]
  simp only [FreeQueryMixingRAM.edgeAt, hq, hr1]
  have ep := positive (m := m) hs hd use j 1 rin one_ne_zero hin hf hh hsp
    scale S spec A Bt X hSpec hS E RC (hC false) hA hB (price false) cap (huse false)
    (le_trans (by omega) hcap) mask hspec t y
  refine ep.trans ?_
  apply sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {S : Shape} (B : S.Banks) (m f t : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-- The free piece of key `σ` with the edge query `j`, on arbitrary leaves `X`. -/
theorem free_piece_value1 (hf : 0 < f) (X : Data) (price cap : ℕ) (σ : S.Key)
    (hσ : σ ∈ S.keyList B) (j : Fin m)
    (hc : AtWidth h (f * (2 * S.hsOf σ)) price cap ∧ AtWidth h (f * (2 * S.hdOf σ)) price cap)
    (hcap : 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose 0 + S.ell σ + 5 ≤ cap)
    (tl : RectangleAction.Local (S.ell σ)) (y : Bits (f * (2 * (m + S.auxDim)))) :
    cell (FreeRectangleBoundaryRAM.image h (m + S.auxDim) m (S.hsOf σ) (S.hdOf σ) f
        ((2 * t).choose 0) ((2 * t).choose 0) (S.ell σ) (2 ^ (f * (2 * (m + S.auxDim))))
        ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).1.2
        (S.freePlan B m f t 0 0 σ).2.2.2 (spectrum B σ) (edgeQueries B m f σ j) X)
        (AdaptiveDFT.FlatLabelConvolutionRAM.pack (S.ell σ) tl) 0 ((bits _).loc y) =
      ∑ b : RectangleAction.Local (S.ell σ),
          ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ * S.maskOf B σ (tl + b) *
            ∑ x : Bits (f * (2 * (m + S.auxDim))),
              S.freeCoeff B m f σ j b tl y x *
                cell X (S.leafIndex B σ (S.srcLabel B σ b)) 0 ((bits _).loc x) := by
  let n := S.ell σ
  let srcE (k : ℕ) := S.srcHalvesOf B σ (S.srcLabel B σ (unpackLocal n k))
  let dstE (k : ℕ) := S.dstHalvesOf B σ (S.dstLabel B σ (unpackLocal n k))
  let Sd : Tape AdaptiveDFT.FreeRectangleEndpointsRAM.Descriptor.T := Tape.tab (2 ^ n) fun k =>
    (S.leafIndex B σ (S.srcLabel B σ (unpackLocal n k)), (S.chartOf m f (srcE k)).tape)
  let Dd : Tape AdaptiveDFT.FreeRectangleEndpointsRAM.Descriptor.T :=
    Tape.tab (2 ^ n) fun k => (0, (S.chartOf m f (dstE k)).tape)
  let E : Bool → RectangleAction.Local n → S.PChart m f := fun dst b =>
    S.chartOf m f (if dst then S.dstHalvesOf B σ (S.dstLabel B σ b)
      else S.srcHalvesOf B σ (S.srcLabel B σ b))
  let RC : Bool → Fin m → RectangleAction.Local n → S.PChart m f := fun dst j b =>
    if dst then S.dstRouteOf m f (S.dstHalvesOf B σ (S.dstLabel B σ b)) j
      else S.srcRouteOf m f (S.srcHalvesOf B σ (S.srcLabel B σ b)) j
  have hspan : ∀ dst : Bool, m + (if dst then S.hdOf σ else S.hsOf σ) ≤ m + S.auxDim := by
    intro dst
    cases dst
    · simpa using hsOf_le B hσ
    · simpa using hdOf_le σ
  have hC : ∀ dst b, AdaptiveDFT.FreeRectangleEndpointsRAM.mapAt (if dst then Dd else Sd)
      (AdaptiveDFT.FlatLabelConvolutionRAM.pack n b) = (E dst b).tape := by
    intro dst b
    cases dst <;>
      simp [AdaptiveDFT.FreeRectangleEndpointsRAM.mapAt, Sd, Dd, E, srcE, dstE, Tape.look_tab,
        AdaptiveDFT.FlatLabelConvolutionRAM.pack_lt, unpack_pack, n]
  have hA : ∀ b, (srcRoutes B m f σ j).look (AdaptiveDFT.FlatLabelConvolutionRAM.pack n b)
      (Tape.empty _) = (RC false j b).tape := by
    intro b
    simp [srcRoutes, RC, Tape.look_tab, AdaptiveDFT.FlatLabelConvolutionRAM.pack_lt, unpack_pack, n]
  have hB : ∀ b, (dstRoutes B m f σ j).look (AdaptiveDFT.FlatLabelConvolutionRAM.pack n b)
      (Tape.empty _) = (RC true j b).tape := by
    intro b
    simp [dstRoutes, RC, Tape.look_tab, AdaptiveDFT.FlatLabelConvolutionRAM.pack_lt, unpack_pack, n]
  have huse : ∀ d : Bool,
      AtWidth h (f * (2 * (if d then S.hdOf σ else S.hsOf σ))) ((fun _ => price) d) cap := by
    intro d
    cases d
    · exact hc.1
    · exact hc.2
  have hspec : ∀ u, (spectrum B σ).look (AdaptiveDFT.FlatLabelConvolutionRAM.pack n u) 0 =
      AdaptiveDFT.AdaptiveLinearCover.walsh (S.maskOf B σ) u / Fintype.card (RectangleAction.Local n) := by
    intro u
    simp [spectrum, Tape.look_tab, AdaptiveDFT.FlatLabelConvolutionRAM.pack_lt, unpack_pack, n,
      ZMod.card]
  have h1 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  have key := image1 (H := m + S.auxDim) (m := m) (f := f) (ell := n)
    (S.hsOf σ) (S.hdOf σ) h ((2 * t).choose 0) ((2 * t).choose 0) hf hspan h1 h1
    ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ Sd Dd (spectrum B σ) (srcRoutes B m f σ j)
    (dstRoutes B m f σ j) X (Tape.len_tab _ _) rfl rfl E RC j hC hA hB
    (fun _ => price) cap huse hcap (S.maskOf B σ) hspec tl y
  dsimp only at key
  refine key.trans ?_
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  simp [AdaptiveDFT.FreeRectangleEndpointsRAM.dataRow, AdaptiveDFT.FreeRectangleEndpointsRAM.labelAt,
    AdaptiveDFT.FreeRectangleEndpointsRAM.indexAt, Sd, Tape.look_tab,
    AdaptiveDFT.FlatLabelConvolutionRAM.pack_lt, unpack_pack, n, cell]

/-- The empty base bank of an accumulation has zero cells. -/
theorem cell_emptyVal (l r x : ℕ) : cell Multiscale.BoundaryRAM.emptyVal l r x = 0 := by
  unfold cell Multiscale.BoundaryRAM.emptyVal
  rw [Tape.look_of_le _ _ (show (Tape.tab 0 _).len ≤ l from Nat.zero_le _),
    Tape.look_of_le _ _ (show (Tape.empty (Tape ℂ)).len ≤ r from Nat.zero_le _),
    Tape.look_of_le _ _ (show (Tape.empty ℂ).len ≤ x from Nat.zero_le _)]

/-- The pieces of one edge: destination endpoints of the one-query mixing of the
source endpoints of `X`. -/
theorem dst_mix_src (σ : S.Key) (j : Fin m) (X : Data) :
    dstImage B m f t h σ (mixFree B m f t σ j (srcImage B m f t h σ X)) =
      FreeRectangleBoundaryRAM.image h (m + S.auxDim) m (S.hsOf σ) (S.hdOf σ) f
        ((2 * t).choose 0) ((2 * t).choose 0) (S.ell σ) (2 ^ (f * (2 * (m + S.auxDim))))
        ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).1.2
        (S.freePlan B m f t 0 0 σ).2.2.2 (spectrum B σ) (edgeQueries B m f σ j) X := rfl

open Classical in
/-- The accumulated free rectangles of one edge at an egress leaf. -/
theorem free_rects_value1 (hf : 0 < f) (X : Data) (j : Fin m) (Bs : Tape Data)
    (hBs : ∀ k < nKeys B, Bs.look k (Tape.empty _) =
      mixFree B m f t (keyAt B k) j (srcImage B m f t h (keyAt B k) X))
    (price cap : ℕ)
    (hc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hsOf σ)) price cap ∧
      AtWidth h (f * (2 * S.hdOf σ)) price cap)
    (hcap : ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose 0 + S.ell σ + 5 ≤ cap)
    (e : ℕ) (he : e < (S.level B (dstOK S B) S.d).length)
    (y : Bits (f * (2 * (m + S.auxDim)))) :
    let nd := (S.level B (dstOK S B) S.d).getD e (S.labelOf 0, [])
    cell (leafBank B m f t h Bs) e 0 ((bits _).loc y) =
      (((S.keyList B).filter fun σ => S.keyStates σ = nd.2 ∧ B.Dst σ nd.1).map fun σ =>
        ∑ b : RectangleAction.Local (S.ell σ),
          ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ * S.maskOf B σ (S.localOf B σ nd.1 + b) *
            ∑ x : Bits (f * (2 * (m + S.auxDim))),
              S.freeCoeff B m f σ j b (S.localOf B σ nd.1) y x *
                cell X (S.leafIndex B σ (S.srcLabel B σ b)) 0 ((bits _).loc x)).sum := by
  intro nd
  have he' : e < (S.freeDirectory B).len := he
  have hy' : (bits (f * (2 * (m + S.auxDim)))).loc y < 2 ^ (f * (2 * (m + S.auxDim))) :=
    (bits _).bd y
  have h0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  let Ps : Tape Data := Tape.tab (nKeys B) fun k => dstImage B m f t h (keyAt B k) (Bs.look k (Tape.empty _))
  let refs := (S.keyList B).zipIdx.filterMap fun ⟨σ, k⟩ =>
    if S.keyStates σ = nd.2 ∧ B.Dst σ nd.1 then
      some (k, AdaptiveDFT.FlatLabelConvolutionRAM.pack (S.ell σ) (S.localOf B σ nd.1)) else none
  have hent : RectangleBankAccumulationRAM.entries (S.freeDirectory B) e =
      Tape.tab refs.length fun i => refs.getD i (0, 0) := by
    unfold RectangleBankAccumulationRAM.entries freeDirectory
    dsimp only
    rw [Tape.look_tab, if_pos he]
  let G : ℕ × ℕ → ℂ := fun en => cell (Ps.look en.1 (Tape.empty _)) en.2 0 ((bits _).loc y)
  rw [show leafBank B m f t h Bs = RectangleBankAccumulationRAM.output ((2 * t).choose 0)
      (2 ^ (f * (2 * (m + S.auxDim)))) (S.freeDirectory B) Ps Multiscale.BoundaryRAM.emptyVal from rfl,
    cell_output _ _ (S.freeDirectory B) _ _ _ _ _ he' h0 hy', RectangleBankAccumulationRAM.sumTo,
    cell_emptyVal, zero_add, hent, Tape.len_tab]
  rw [Finset.sum_congr rfl (g := fun i => G (refs.getD i (0, 0))) (fun i hi => by
    simp only [Tape.look_tab, Finset.mem_range.mp hi, ↓reduceIte, G]), sum_range_getD]
  refine zipIdx_filterMap_sum (fun σ => S.keyStates σ = nd.2 ∧ B.Dst σ nd.1)
    (fun σ => AdaptiveDFT.FlatLabelConvolutionRAM.pack (S.ell σ) (S.localOf B σ nd.1)) G _ _
    (fun _ _ => rfl) (S.keyList B) 0 ?_
  intro k hk _
  have hmem := List.getElem_mem hk
  have hka : keyAt B k = (S.keyList B)[k] := by
    unfold keyAt; rw [List.getD_eq_getElem _ _ hk]
  have hpiece : Ps.look k (Tape.empty _) =
      dstImage B m f t h (keyAt B k) (mixFree B m f t (keyAt B k) j (srcImage B m f t h (keyAt B k) X)) := by
    simp only [Ps, Tape.look_tab, if_pos (show k < nKeys B from hk), hBs k hk]
  simp only [G, Nat.add_zero, hpiece, dst_mix_src]
  rw [hka]
  exact free_piece_value1 B m f t h hf X price cap _ hmem j (hc _ hmem) (hcap _ hmem) _ y

end
end Cube.Edge


