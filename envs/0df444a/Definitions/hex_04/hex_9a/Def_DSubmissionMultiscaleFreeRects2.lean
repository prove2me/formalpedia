-- Prove2me | Definitions.hex_04.hex_9a.Def_DSubmissionMultiscaleFreeRects2
-- name    : DSubmissionMultiscaleFreeRects2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:41:27.430859+00:00
-- url     : https://prove2.me/theorems/049a8b9c-b824-5083-8470-d3aa2922a57b
-- title:
--   D module Submission.Multiscale.FreeRects
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b9.hex_79.Def_DSubmissionMultiscalePlanRects
import Definitions.hex_93.hex_2b.Def_DSubmissionMultiscaleKeyFacts2
import Definitions.hex_ca.hex_16.Def_DSubmissionAdaptiveNativeLinearCoverTapRAM
import Definitions.hex_ce.hex_d0.Def_DSubmissionAdaptiveNativeChargedRectangleQueriesRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The free rectangles of a boundary, accumulated into the egress leaves

The free prepared plan on the ingress leaf bank `X`: at egress leaf `(w, cs)`, the
sum over realized keys with states `cs` that have `w` as a destination, of the
rectangle output (`RectangleAction.image`) at the local label of `w`. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
noncomputable section

variable {S : Shape} (B : S.Banks) (m f t src dst : ℕ) (h : Handler ChildPort)

/-- The per-query chart coefficient of the rectangle of `σ`. -/
def freeCoeff (σ : S.Key) (j : Fin m) (b u : RectangleAction.Local (S.ell σ))
    (y x : Bits (f * (2 * (m + S.auxDim)))) : ℂ :=
  RectangleAction.coeff (S.hsOf σ) (S.hdOf σ)
    (fun dst b => S.chartOf m f (if dst then S.dstHalvesOf B σ (S.dstLabel B σ b)
      else S.srcHalvesOf B σ (S.srcLabel B σ b)))
    (fun dst j b => if dst then S.dstRouteOf m f (S.dstHalvesOf B σ (S.dstLabel B σ b)) j
      else S.srcRouteOf m f (S.srcHalvesOf B σ (S.srcLabel B σ b)) j) j b u y x

/-- Each free piece computes its rectangle image. -/
def FreePiecesRun (X : Data) : Prop :=
  ∀ k < (S.keyList B).length,
    let σ := (S.keyList B).getD k ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩
    let pl := S.freePlan B m f t src dst σ
    (PreparedGradeBoundaryRAM.piece h (S.freePrepared B m f t src dst).2.2.2 X k).val =
      FreeRectangleBoundaryRAM.image h (m + S.auxDim) m (S.hsOf σ) (S.hdOf σ) f
        ((2 * t).choose src) ((2 * t).choose dst) (S.ell σ) (2 ^ (f * (2 * (m + S.auxDim))))
        ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ pl.1.2 pl.2.2.2 pl.2.1.2.1 pl.2.1.2.2 X


/-! ## List bookkeeping -/

theorem sum_range_getD__gc38a73 {α β : Type*} [AddCommMonoid β] (l : List α) (d : α) (g : α → β) :
    ∑ i ∈ range l.length, g (l.getD i d) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

theorem zipIdx_filterMap_sum {α γ β : Type*} [AddCommMonoid β] (p : α → Prop) [DecidablePred p]
    (c : α → γ) (g : ℕ × γ → β) (φ : α → β) (F : α × ℕ → Option (ℕ × γ))
    (hF : ∀ a k, F (a, k) = if p a then some (k, c a) else none) :
    ∀ (L : List α) (n : ℕ), (∀ k (hk : k < L.length), p L[k] → g (k + n, c L[k]) = φ L[k]) →
      (((L.zipIdx n).filterMap F).map g).sum = ((L.filter fun a => decide (p a)).map φ).sum := by
  have hF' : F = fun x => if p x.1 then some (x.2, c x.1) else none :=
    funext fun ⟨a, k⟩ => hF a k
  subst hF'
  intro L
  induction L with
  | nil => intro n _; simp
  | cons a L ih =>
    intro n hg
    have ht : ∀ k (hk : k < L.length), p L[k] → g (k + (n + 1), c L[k]) = φ L[k] := by
      intro k hk hpk
      rw [show k + (n + 1) = k + 1 + n by omega]
      exact hg (k + 1) (by simp; omega) hpk
    by_cases hp : p a
    · have h0 : g (n, c a) = φ a := by
        have := hg 0 (Nat.succ_pos _) hp
        rw [Nat.zero_add] at this
        exact this
      simp [List.zipIdx_cons, hp, h0, ih (n + 1) ht]
    · simp [List.zipIdx_cons, hp, ih (n + 1) ht]

/-! ## Bounds for the rectangle widths -/

theorem one_le_auxDim_of_mem {σ : S.Key} (hσ : σ ∈ S.keyList B) : 1 ≤ S.auxDim := by
  unfold keyList at hσ
  obtain ⟨vw, hvw, -⟩ := List.mem_map.mp (List.mem_dedup.mp hσ)
  unfold freePairs at hvw
  have hdec := (List.mem_filter.mp hvw).2
  simp only [decide_eq_true_eq] at hdec
  have hodd := hdec.1
  have hne : (S.diff vw.1 vw.2).Nonempty := by
    rw [← Finset.card_pos]
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨p, hp⟩ := hne
  have hvp : vw.1 p ≠ vw.2 p := (Finset.mem_filter.mp hp).2
  have hr : 1 ≤ S.r p := by
    by_contra h0
    apply hvp
    funext i
    exact absurd i.isLt (by omega)
  have h2 : 2 ≤ 2 ^ S.r p :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ S.r p := Nat.pow_le_pow_right (by norm_num) hr
  have hsum : 2 ^ S.r p - 1 ≤ S.outTotal :=
    Finset.single_le_sum (f := fun q => 2 ^ S.r q - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  unfold auxDim
  omega

theorem hsOf_le {σ : S.Key} (hσ : σ ∈ S.keyList B) : S.hsOf σ ≤ S.auxDim := by
  have := one_le_auxDim_of_mem B hσ
  unfold hsOf
  split_ifs <;> omega

theorem hdOf_le (σ : S.Key) : S.hdOf σ ≤ S.auxDim := by
  unfold hdOf auxDim
  split_ifs <;> omega

theorem rankTape_le (j r : ℕ) : (rankTape t j src dst).look r 0 ≤ (2 * t).choose src := by
  unfold rankTape AdaptiveDFT.QueryGradeDirectoryRAM.ranks
  rw [Tape.look_tab]
  split_ifs
  · exact (AdaptiveDFT.SparseMiddleRoutingRAM.directory_le _ _ _).trans
      (AdaptiveDFT.SparseMiddleGradesRAM.grade_len _ _).le
  · exact Nat.zero_le _

/-! ## One free piece -/

theorem free_piece_value (hf : 0 < f) (hm : 0 < m) (X : Data) (price cap : ℕ) (σ : S.Key)
    (hσ : σ ∈ S.keyList B)
    (hc : RectangleCallbackLedgerRAM.AtWidth h (f * (2 * S.hsOf σ)) price cap ∧
      RectangleCallbackLedgerRAM.AtWidth h (f * (2 * S.hdOf σ)) price cap)
    (hcap : 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose src + S.ell σ + 5 ≤ cap)
    (tl : RectangleAction.Local (S.ell σ)) (r : ℕ) (hr : r < (2 * t).choose dst)
    (y : Bits (f * (2 * (m + S.auxDim)))) :
    cell (FreeRectangleBoundaryRAM.image h (m + S.auxDim) m (S.hsOf σ) (S.hdOf σ) f
        ((2 * t).choose src) ((2 * t).choose dst) (S.ell σ) (2 ^ (f * (2 * (m + S.auxDim))))
        ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t src dst σ).1.2
        (S.freePlan B m f t src dst σ).2.2.2 (S.freePlan B m f t src dst σ).2.1.2.1
        (S.freePlan B m f t src dst σ).2.1.2.2 X)
        (AdaptiveDFT.FlatLabelConvolutionRAM.pack (S.ell σ) tl) r ((bits _).loc y) =
      ∑ b : RectangleAction.Local (S.ell σ),
          ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ * S.maskOf B σ (tl + b) *
          ∑ j : Fin m, if (rankTape t j.val src dst).look r 0 = 0 then 0 else
            ∑ x : Bits (f * (2 * (m + S.auxDim))),
              S.freeCoeff B m f σ j b tl y x *
                cell X (S.leafIndex B σ (S.srcLabel B σ b)) ((rankTape t j.val src dst).look r 0 - 1)
                  ((bits _).loc x) := by
  let n := S.ell σ
  let srcE (k : ℕ) := S.srcHalvesOf B σ (S.srcLabel B σ (unpackLocal n k))
  let dstE (k : ℕ) := S.dstHalvesOf B σ (S.dstLabel B σ (unpackLocal n k))
  let Sd : Tape AdaptiveDFT.FreeRectangleEndpointsRAM.Descriptor.T := Tape.tab (2 ^ n) fun k =>
    (S.leafIndex B σ (S.srcLabel B σ (unpackLocal n k)), (S.chartOf m f (srcE k)).tape)
  let Dd : Tape AdaptiveDFT.FreeRectangleEndpointsRAM.Descriptor.T :=
    Tape.tab (2 ^ n) fun k => (0, (S.chartOf m f (dstE k)).tape)
  let spec : Tape ℂ := Tape.tab (2 ^ n) fun k =>
    AdaptiveDFT.AdaptiveLinearCover.walsh (S.maskOf B σ) (unpackLocal n k) / (2 ^ n : ℂ)
  let Rt : AdaptiveDFT.FreePreparedPlanRAM.Ranks.T := Tape.tab m fun j => rankTape t j src dst
  let At : (Ty.a AdaptiveDFT.FreeQueryMixingRAM.Routes).T := Tape.tab m fun j => Tape.tab (2 ^ n) fun k =>
    if hj : j < m then (S.srcRouteOf m f (srcE k) ⟨j, hj⟩).tape else Tape.empty _
  let Bt : (Ty.a AdaptiveDFT.FreeQueryMixingRAM.Routes).T := Tape.tab m fun j => Tape.tab (2 ^ n) fun k =>
    if hj : j < m then (S.dstRouteOf m f (dstE k) ⟨j, hj⟩).tape else Tape.empty _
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
  have hMaps : ∀ dst (j : Fin m) b, ((if dst then Bt else At).look j.val (Tape.empty _)).look
      (AdaptiveDFT.FlatLabelConvolutionRAM.pack n b) (Tape.empty _) = (RC dst j b).tape := by
    intro dst j b
    cases dst <;>
      simp [At, Bt, RC, srcE, dstE, Tape.look_tab, j.isLt,
        AdaptiveDFT.FlatLabelConvolutionRAM.pack_lt, unpack_pack, n]
  have huse : ∀ d : Bool, 0 < (if d then (2 * t).choose dst else (2 * t).choose src) →
      RectangleCallbackLedgerRAM.AtWidth h (f * (2 * (if d then S.hdOf σ else S.hsOf σ)))
        ((fun _ => price) d) cap := by
    intro d _
    cases d
    · exact hc.1
    · exact hc.2
  have hspec : ∀ u, spec.look (AdaptiveDFT.FlatLabelConvolutionRAM.pack n u) 0 =
      AdaptiveDFT.AdaptiveLinearCover.walsh (S.maskOf B σ) u / Fintype.card (RectangleAction.Local n) := by
    intro u
    simp [spec, Tape.look_tab, AdaptiveDFT.FlatLabelConvolutionRAM.pack_lt, unpack_pack, n,
      ZMod.card]
  have hrank : ∀ j : Fin m, (Rt.look j.val (Tape.empty _)).look r 0 ≤ (2 * t).choose src := by
    intro j
    simp only [Rt, Tape.look_tab, j.isLt, if_true]
    exact rankTape_le t src dst j.val r
  have key := RectangleAction.image (H := m + S.auxDim) (m := m) (f := f) (ell := n)
    (S.hsOf σ) (S.hdOf σ) h ((2 * t).choose src) ((2 * t).choose dst) hf hspan hm
    ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ Sd Dd spec Rt At Bt X rfl rfl rfl E RC hC hMaps
    (fun _ => price) cap huse hcap (S.maskOf B σ) hspec tl ⟨r, hr⟩ hrank y
  dsimp only at key
  refine key.trans ?_
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hRj : (Rt.look j.val (Tape.empty _)).look r 0 = (rankTape t j.val src dst).look r 0 := by
    simp only [Rt, Tape.look_tab, j.isLt, ↓reduceIte]
  simp only [hRj]
  by_cases hz : (rankTape t j.val src dst).look r 0 = 0
  · rw [if_pos hz, if_pos hz]
  · rw [if_neg hz, if_neg hz]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    simp [AdaptiveDFT.FreeRectangleEndpointsRAM.dataRow, AdaptiveDFT.FreeRectangleEndpointsRAM.labelAt,
      AdaptiveDFT.FreeRectangleEndpointsRAM.indexAt, Sd, Tape.look_tab,
      AdaptiveDFT.FlatLabelConvolutionRAM.pack_lt, unpack_pack, n, cell]

/-! ## The accumulated boundary -/

theorem cell_output (Bn V : ℕ) (D : RectangleBankAccumulationRAM.Lists)
    (Xs : RectangleBankAccumulationRAM.Pieces) (U : Data) (l row x : ℕ) (hl : l < D.len)
    (hrow : row < Bn) (hx : x < V) :
    cell (RectangleBankAccumulationRAM.output Bn V D Xs U) l row x =
      RectangleBankAccumulationRAM.sumTo Xs U (RectangleBankAccumulationRAM.entries D l) l row x
        (RectangleBankAccumulationRAM.entries D l).len := by
  simp only [cell, RectangleBankAccumulationRAM.output, Tape.look_tab, hl, hrow, hx, ↓reduceIte]

theorem cell_identity_empty (V : ℕ) (U : Data) (l row x : ℕ) :
    cell (PreparedGradeBoundaryRAM.identityImage V (Tape.tab 0 fun _ => 0) U) l row x = 0 := by
  unfold PreparedGradeBoundaryRAM.identityImage MiddleIdentityBoundaryRAM.image cell
  rw [Tape.look_tab]
  split_ifs <;> simp [Tape.len_tab, Tape.look, Tape.empty]

open Classical in
theorem free_rects_value (hf : 0 < f) (hm : 0 < m) (X : Data)
    (hrun : FreePiecesRun B m f t src dst h X) (price cap : ℕ)
    (hc : ∀ σ ∈ S.keyList B, RectangleCallbackLedgerRAM.AtWidth h (f * (2 * S.hsOf σ)) price cap ∧
      RectangleCallbackLedgerRAM.AtWidth h (f * (2 * S.hdOf σ)) price cap)
    (hcap : ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose src + S.ell σ + 5 ≤ cap)
    (hsrc : src ≤ 2 * t) (hdst : dst ≤ 2 * t)
    (e : ℕ) (he : e < (S.level B (dstOK S B) S.d).length) (r : ℕ) (hr : r < (2 * t).choose dst)
    (y : Bits (f * (2 * (m + S.auxDim)))) :
    let P := S.freePrepared B m f t src dst
    let nd := (S.level B (dstOK S B) S.d).getD e (S.labelOf 0, [])
    let z (j : Fin m) := (rankTape t j.val src dst).look r 0
    cell (PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 X) e r ((bits _).loc y) =
      (((S.keyList B).filter fun σ => S.keyStates σ = nd.2 ∧ B.Dst σ nd.1).map fun σ =>
        ∑ b : RectangleAction.Local (S.ell σ),
          ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ * S.maskOf B σ (S.localOf B σ nd.1 + b) *
          ∑ j : Fin m, if z j = 0 then 0 else
            ∑ x : Bits (f * (2 * (m + S.auxDim))),
              S.freeCoeff B m f σ j b (S.localOf B σ nd.1) y x *
                cell X (S.leafIndex B σ (S.srcLabel B σ b)) (z j - 1) ((bits _).loc x)).sum := by
  intro P nd z
  have he' : e < (S.freeDirectory B).len := he
  have hy' : (bits (f * (2 * (m + S.auxDim)))).loc y < 2 ^ (f * (2 * (m + S.auxDim))) :=
    (bits _).bd y
  let refs := (S.keyList B).zipIdx.filterMap fun ⟨σ, k⟩ =>
    if S.keyStates σ = nd.2 ∧ B.Dst σ nd.1 then
      some (k, AdaptiveDFT.FlatLabelConvolutionRAM.pack (S.ell σ) (S.localOf B σ nd.1)) else none
  have hent : RectangleBankAccumulationRAM.entries (S.freeDirectory B) e =
      Tape.tab refs.length fun i => refs.getD i (0, 0) := by
    unfold RectangleBankAccumulationRAM.entries freeDirectory
    dsimp only
    rw [Tape.look_tab, if_pos he]
  let G : ℕ × ℕ → ℂ := fun en =>
    cell ((PreparedGradeBoundaryRAM.pieceImage h P.2.2.2 X).look en.1 (Tape.empty _)) en.2 r
      ((bits _).loc y)
  rw [show PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 X =
      RectangleBankAccumulationRAM.output ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
        (S.freeDirectory B) (PreparedGradeBoundaryRAM.pieceImage h P.2.2.2 X)
        (PreparedGradeBoundaryRAM.identityImage (2 ^ (f * (2 * (m + S.auxDim))))
          (Tape.tab 0 fun _ => 0) X) from rfl,
    cell_output _ _ (S.freeDirectory B) _ _ _ _ _ he' hr hy', RectangleBankAccumulationRAM.sumTo,
    cell_identity_empty, zero_add, hent, Tape.len_tab]
  rw [Finset.sum_congr rfl (g := fun i => G (refs.getD i (0, 0))) (fun i hi => by
    simp only [Tape.look_tab, Finset.mem_range.mp hi, ↓reduceIte, G]), sum_range_getD__gc38a73]
  refine zipIdx_filterMap_sum (fun σ => S.keyStates σ = nd.2 ∧ B.Dst σ nd.1)
    (fun σ => AdaptiveDFT.FlatLabelConvolutionRAM.pack (S.ell σ) (S.localOf B σ nd.1)) G _ _
    (fun _ _ => rfl) (S.keyList B) 0 ?_
  intro k hk _
  have hk2 : k < P.2.2.2.len := hk
  have hmem := List.getElem_mem hk
  have hpiece : (PreparedGradeBoundaryRAM.pieceImage h P.2.2.2 X).look k (Tape.empty _) =
      (PreparedGradeBoundaryRAM.piece h P.2.2.2 X k).val := by
    unfold PreparedGradeBoundaryRAM.pieceImage
    rw [Tape.look_tab, if_pos hk2]
  simp only [G, Nat.add_zero, hpiece]
  have hk' := hrun k hk
  dsimp only at hk'
  refine (congrArg (fun D => cell D _ r ((bits _).loc y)) hk').trans ?_
  rw [List.getD_eq_getElem _ _ hk]
  exact free_piece_value B m f t src dst h hf hm X price cap _ hmem (hc _ hmem) (hcap _ hmem) _ r hr y

end
end Multiscale.Shape


