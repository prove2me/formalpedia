-- Prove2me | Definitions.hex_8d.hex_44.Def_DSubmissionCubePlanStageLabels
-- name    : DSubmissionCubePlanStageLabels
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:23:10.85189+00:00
-- url     : https://prove2.me/theorems/8d4428c7-9a2d-554d-b0d8-902e99681027
-- title:
--   D module Submission.Cube.PlanStageLabels
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_29.hex_4f.Def_DSubmissionCubePlanStageLabelsKit
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_77.hex_20.Def_DSubmissionCubePlanStageChargedKit
import Definitions.hex_76.hex_e2.Def_DSubmissionCubePlanStageCharged
import Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
import Definitions.hex_4a.hex_e9.Def_DSubmissionCubePlanStageCodesEnc
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_2d.hex_11.Def_DSubmissionMultiscalePlanStageEndsRAM
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! # Planner stage C4: the charged charts per label

`stage_labels' : Lin b10 nLabel TLabel labelCharts` (work item C4 of `PlannerSpec`).

* **Math** (`PlanStageLabelsMath`): `labelCharts k = labelN k`, the column lifts of the
  tables `dstT k l j` (a `tab` of `(chargedDstNat, chirpNat)`) and `srcT k l j` (a `sow` of
  `(x, chirpNat x)` to `chargedSrcNat x`), with `vl = dig k l` and out offsets read from
  `ooT k = finTab L outOffset`. Both tables are `bounded`, of length `2^{2(m+a)}`.
* **Words** (`PlanStageLabelsKit`): the column words are `Grain`s on any bench above `b1`.
* **Here.** The tables are `Dry` (`dstT_dry`, `srcT_dry`); each is materialized on an
  extended bench and lifted by `PlannerPoC.lift_moves` at cost `V + f` (`lift_one`), for
  every `j < m` (`arrayM`) and every label code `l < W` (`arrayM`).

Cube port of `Multiscale/PlanStageLabels.lean` (credit to its authors). The cube `b10`, `Cube.PlanStageCharged.inst91`, the generic `Multiscale.PlannerPoC.lift_moves`, and `Cube.PlanPortFacts2.vol_eq`/`V_le` in place of `PlanStageVTapes.vol_eq`/`V_le`. -/

namespace Cube.PlanStageLabels
open Multiscale
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Cube.PlannerSpec
open Multiscale.PlannerSpec (finTab maskCode flipCode can_of_prog Cell TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol TEnds TRoutes TSpec TGroup TCharged TLabel)
open Multiscale.ChartDigits
open Cube.PlanStageCodes (scanI prmM rL dig)
open Cube.PlanStageCharged (Lk LG LS upG ZB ZS mG aG inst91)
open Multiscale.PlanStageEnds (G_eq G_ite G_mod2)
open Multiscale.PlanCanParams (grain_sub grain_min sumG)
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns bounded)

noncomputable section

section Tabs
variable {κ : Type} {q : Bench false κ} {φ : κ → ℕ}

local notation "Gr" x => q.Grain (fun e => small (φ e)) x

/-- The out-offset table. -/
theorem ooT_dry (g : q.Instant b1 φ) : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e) := by
  have g' : (q.scan fun e => Lk (φ e)).Instant b1 fun d => φ d.i := scanI g _
  have hj : (q.scan fun e => Lk (φ e)).Grain (fun d => small (φ d.i)) During.j := chopG (LG g)
  have hjS : Small (fun d : During (fun e => Lk (φ e)) => small (φ d.i)) During.j :=
    ((LS (f := φ)).reindex During.i).mono fun d => d.hj.le
  have body := PlanStageCodes.outG g' hj hjS fun d => d.hj.le
  refine (arrayG (LG g) LS (fun e p => PlanStageCodes.outL (φ e) p) body.dry).congr fun e => ?_
  unfold ooT finTab
  refine PlanCanList.tab_congr fun p hp => ?_
  rw [dif_pos (show p < (Sh (φ e)).L from hp)]
  exact PlanStageCodes.outL_eq (φ e) ⟨p, hp⟩

theorem NNG (g : q.Instant b1 φ) : Gr fun e => NN (φ e) :=
  Grain.twoPow (H2G g) (ZS fun e => (H2_le _).trans (pZ _))
    (ZB g fun e => Nat.pow_le_pow_right (by norm_num) (H2_le _))

theorem NNS : Small (fun e => small (φ e)) fun e => NN (φ e) :=
  ZS fun e => Nat.pow_le_pow_right (by norm_num) (H2_le _)

theorem H2S : Small (fun e => small (φ e)) fun e => H2 (φ e) :=
  ZS fun e => (H2_le _).trans (pZ _)

/-- One bit of a charged column word, `b < 2(m+a)`; `s` selects the source. -/
theorem bitTermG (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    (src : Bool) {lab x jv bv : κ → ℕ} (hlab : Gr lab) (hx : Gr x) (hxl : ∀ e, x e < 2 ^ H2 (φ e))
    (hj : Gr jv) (hb : Gr bv) (hbl : ∀ e, bv e < H2 (φ e)) :
    Gr fun e =>
      (if bv e < WidthPlan.m (φ e) + WidthPlan.a (φ e) then
        encBit (WidthPlan.m (φ e)) (Lk (φ e)) 0 (jv e) (!src) (rL (φ e)) (oo (φ e)) (dig (φ e) (lab e))
          (fun c => wbit (x e) (0 + c))
          (fun c => wbit (x e) ((if src then 0 else WidthPlan.m (φ e) + WidthPlan.a (φ e)) + c)) (bv e)
       else
        encBit (WidthPlan.m (φ e)) (Lk (φ e)) 0 (jv e) src (rL (φ e)) (oo (φ e)) (dig (φ e) (lab e))
          (fun c => wbit (x e) ((WidthPlan.m (φ e) + WidthPlan.a (φ e)) + c))
          (fun c => wbit (x e) ((if src then WidthPlan.m (φ e) + WidthPlan.a (φ e) else 0) + c))
          (bv e - (WidthPlan.m (φ e) + WidthPlan.a (φ e)))) * 2 ^ bv e := by
  have hma := (mG g).add (aG g)
  have o1 : Gr fun e => if src then 0 else WidthPlan.m (φ e) + WidthPlan.a (φ e) := by
    cases src
    · exact hma
    · exact Grain.wc 0
  have o2 : Gr fun e => if src then WidthPlan.m (φ e) + WidthPlan.a (φ e) else 0 := by
    cases src
    · exact Grain.wc 0
    · exact hma
  have e1 := encG g hO (!src) hlab hx hxl (Grain.wc 0) o1 hj hb fun e => (hbl e).le
  have e2 := encG g hO src hlab hx hxl hma o2 hj (grain_sub hb hma) fun e => by
    have := hbl e; omega
  have tp := Grain.twoPow hb (ZS fun e => (hbl e).le.trans ((H2_le _).trans (pZ _)))
    (ZB g fun e => Nat.pow_le_pow_right (by norm_num) ((hbl e).le.trans (H2_le _)))
  exact ((G_ite (grain_sub (Grain.wc 1) (hb.cmp hma)) e1 e2).mul tp).congr fun e => by
    simp only [ite01]

/-- A charged column word: the source (`src`) or destination image address. -/
theorem wordG (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    (src : Bool) {lab x jv : κ → ℕ} (hlab : Gr lab) (hx : Gr x) (hxl : ∀ e, x e < 2 ^ H2 (φ e))
    (hj : Gr jv) :
    Gr fun e => ∑ b ∈ range (H2 (φ e)),
      (if b < WidthPlan.m (φ e) + WidthPlan.a (φ e) then
        encBit (WidthPlan.m (φ e)) (Lk (φ e)) 0 (jv e) (!src) (rL (φ e)) (oo (φ e)) (dig (φ e) (lab e))
          (fun c => wbit (x e) (0 + c))
          (fun c => wbit (x e) ((if src then 0 else WidthPlan.m (φ e) + WidthPlan.a (φ e)) + c)) b
       else
        encBit (WidthPlan.m (φ e)) (Lk (φ e)) 0 (jv e) src (rL (φ e)) (oo (φ e)) (dig (φ e) (lab e))
          (fun c => wbit (x e) ((WidthPlan.m (φ e) + WidthPlan.a (φ e)) + c))
          (fun c => wbit (x e) ((if src then WidthPlan.m (φ e) + WidthPlan.a (φ e) else 0) + c))
          (b - (WidthPlan.m (φ e) + WidthPlan.a (φ e)))) * 2 ^ b := by
  have g' : (q.scan fun e => H2 (φ e)).Instant b1 fun d => φ d.i := scanI g _
  have hb : (q.scan fun e => H2 (φ e)).Grain (fun d => small (φ d.i)) During.j := chopG (H2G g)
  have hO' : (q.scan fun e => H2 (φ e)).Dry (fun d => small (φ d.i)) (a w) fun d => ooT (φ d.i) :=
    Dry.transfer (S := fun e => small (φ e)) (f := During.i) hO (Instant.scan q fun e => H2 (φ e))
  have up : ∀ {y : κ → ℕ}, (Gr y) → (q.scan fun e => H2 (φ e)).Grain (fun d => small (φ d.i)) fun d => y d.i :=
    fun h => Grain.transfer (S := fun e => small (φ e)) (f := During.i) h (Instant.scan q fun e => H2 (φ e))
  have t := bitTermG g' hO' src (up hlab) (up hx) (fun d => hxl d.i) (up hj) hb fun d => d.hj
  refine sumG (H2G g) H2S _ t.dry (ZB g fun e => ?_)
  refine le_trans (le_of_lt (PlanStageEnds.digits_lt _ (fun b => ?_) _))
    (Nat.pow_le_pow_right (by norm_num) (H2_le _))
  split
  · exact encBit_lt _ _ _ _ _ _ _ _ _ _ (fun c => wbit_lt _ _) _
  · exact encBit_lt _ _ _ _ _ _ _ _ _ _ (fun c => wbit_lt _ _) _

theorem chirpG (g : q.Instant b1 φ) {x jv : κ → ℕ} (hx : Gr x) (hxl : ∀ e, x e < 2 ^ H2 (φ e))
    (hj : Gr jv) : Gr fun e => chirpNat (WidthPlan.m (φ e)) (WidthPlan.a (φ e)) (jv e) (x e) := by
  have hm := mG g
  have ha := aG g
  have t1 := (wbXG g hx hxl hj).mul (wbXG g hx hxl ((hm.add ha).add hj))
  have g' : (q.scan fun e => WidthPlan.a (φ e)).Instant b1 fun d => φ d.i := scanI g _
  have hi : (q.scan fun e => WidthPlan.a (φ e)).Grain (fun d => small (φ d.i)) During.j := chopG ha
  have up : ∀ {y : κ → ℕ}, (Gr y) →
      (q.scan fun e => WidthPlan.a (φ e)).Grain (fun d => small (φ d.i)) fun d => y d.i :=
    fun h => Grain.transfer (S := fun e => small (φ e)) (f := During.i) h
      (Instant.scan q fun e => WidthPlan.a (φ e))
  have hm' := up hm
  have t2 := (wbXG g' (up hx) (fun d => hxl d.i) (hm'.add hi)).mul
    (wbXG g' (up hx) (fun d => hxl d.i) ((hm'.add (up ha)).add (hm'.add hi)))
  have aS : Small (fun e => small (φ e)) fun e => WidthPlan.a (φ e) :=
    ZS fun e => Cube.PlanStageCharged.a_le_Z _
  have hs := sumG ha aS (fun e i => wbit (x e) (WidthPlan.m (φ e) + i) *
      wbit (x e) (WidthPlan.m (φ e) + WidthPlan.a (φ e) + (WidthPlan.m (φ e) + i))) t2.dry
    (ZB g fun e => by
      have : ∑ i ∈ range (WidthPlan.a (φ e)), wbit (x e) (WidthPlan.m (φ e) + i) *
          wbit (x e) (WidthPlan.m (φ e) + WidthPlan.a (φ e) + (WidthPlan.m (φ e) + i)) ≤
          ∑ _i ∈ range (WidthPlan.a (φ e)), 1 := sum_le_sum fun i _ => by
        have := wbit_lt (x e) (WidthPlan.m (φ e) + i)
        have := wbit_lt (x e) (WidthPlan.m (φ e) + WidthPlan.a (φ e) + (WidthPlan.m (φ e) + i))
        nlinarith
      simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
      exact this.trans (Cube.PlanStageCharged.a_le_Z _))
  exact G_mod2 (t1.add hs)

theorem dstT_dry (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    {lab jv : κ → ℕ} (hlab : Gr lab) (hj : Gr jv) :
    q.Dry (fun e => small (φ e)) (a (p w w)) fun e => dstT (φ e) (lab e) (jv e) := by
  have g' : (q.scan fun e => NN (φ e)).Instant b1 fun d => φ d.i := scanI g _
  have hx : (q.scan fun e => NN (φ e)).Grain (fun d => small (φ d.i)) During.j := chopG (NNG g)
  have hO' : (q.scan fun e => NN (φ e)).Dry (fun d => small (φ d.i)) (a w) fun d => ooT (φ d.i) :=
    Dry.transfer (S := fun e => small (φ e)) (f := During.i) hO (Instant.scan q fun e => NN (φ e))
  have up : ∀ {y : κ → ℕ}, (Gr y) → (q.scan fun e => NN (φ e)).Grain (fun d => small (φ d.i)) fun d => y d.i :=
    fun h => Grain.transfer (S := fun e => small (φ e)) (f := During.i) h (Instant.scan q fun e => NN (φ e))
  have hw := wordG g' hO' false (up hlab) hx (fun d => d.hj) (up hj)
  have hc := chirpG g' hx (fun d => d.hj) (up hj)
  refine (arrayG (NNG g) NNS (fun e x =>
      (chargedDstNat (WidthPlan.m (φ e)) (WidthPlan.a (φ e)) (Lk (φ e)) 0 (jv e) (rL (φ e)) (oo (φ e))
        (dig (φ e) (lab e)) x, chirpNat (WidthPlan.m (φ e)) (WidthPlan.a (φ e)) (jv e) x))
    (Dry.pair (hw.congr fun d => ?_).dry hc.dry)).congr fun e => rfl
  unfold chargedDstNat
  simp only [zero_add, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

theorem srcT_dry (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    {lab jv : κ → ℕ} (hlab : Gr lab) (hj : Gr jv) :
    q.Dry (fun e => small (φ e)) (a (p w w)) fun e => srcT (φ e) (lab e) (jv e) := by
  have g' : (q.scan fun e => NN (φ e)).Instant b1 fun d => φ d.i := scanI g _
  have hx : (q.scan fun e => NN (φ e)).Grain (fun d => small (φ d.i)) During.j := chopG (NNG g)
  have hO' : (q.scan fun e => NN (φ e)).Dry (fun d => small (φ d.i)) (a w) fun d => ooT (φ d.i) :=
    Dry.transfer (S := fun e => small (φ e)) (f := During.i) hO (Instant.scan q fun e => NN (φ e))
  have up : ∀ {y : κ → ℕ}, (Gr y) → (q.scan fun e => NN (φ e)).Grain (fun d => small (φ d.i)) fun d => y d.i :=
    fun h => Grain.transfer (S := fun e => small (φ e)) (f := During.i) h (Instant.scan q fun e => NN (φ e))
  have hw := wordG g' hO' true (up hlab) hx (fun d => d.hj) (up hj)
  have hc := chirpG g' hx (fun d => d.hj) (up hj)
  refine (sowG (NNG g) NNS (fun e x =>
      (chargedSrcNat (WidthPlan.m (φ e)) (WidthPlan.a (φ e)) (Lk (φ e)) 0 (jv e) (rL (φ e)) (oo (φ e))
        (dig (φ e) (lab e)) x, (x, chirpNat (WidthPlan.m (φ e)) (WidthPlan.a (φ e)) (jv e) x)))
    (Dry.pair (hw.congr fun d => ?_).dry (Dry.pair hx.dry hc.dry))).congr fun e => rfl
  unfold chargedSrcNat
  simp only [zero_add, Bool.not_true, ↓reduceIte]

end Tabs

/-! ## Lifting one table -/

theorem NN_Z (k : ℕ) : NN k ≤ 2 ^ smallExp k := Nat.pow_le_pow_right (by norm_num) (H2_le k)

theorem lift_one {κ : Type} {c : Bench false κ} {φ : κ → ℕ} (g : c.Instant b1 φ)
    (X : κ → Tape (ℕ × ℕ)) (hX : c.Dry (fun e => small (φ e)) (a (p w w)) X)
    (hlen : ∀ e, (X e).len = NN (φ e)) (hbd : ∀ e, bounded (X e)) :
    ∃ D : ℕ, c.Moves (fun e => V (φ e) + WidthPlan.f (φ e) + (small (φ e) + 2) ^ D) (a Cell)
      fun e => liftColumns (X e) (WidthPlan.f (φ e)) := by
  obtain ⟨d, hT⟩ := hX
  have hY : (c.extend (a Cell) X).Moves (fun _ => 0) (a Cell) X := cherry (t := a Cell) c X
  have g1 : (c.extend (a Cell) X).Instant b1 φ := Instant.next (Instant.extend (t := a Cell) c X) g
  have hNs : Small (c.extend (a Cell) X).size fun e => (X e).len :=
    ZB g1 fun e => by rw [hlen]; exact NN_Z _
  have hN : (c.extend (a Cell) X).Nick fun e => (X e).len := ⟨Moves.len hY hNs, hNs⟩
  have hf : (c.extend (a Cell) X).Nick fun e => WidthPlan.f (φ e) :=
    ⟨(prmM g1).snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst,
      (g1.covers).mono fun e => (PlanStageEnds.f_le_k _).trans (PlanStageEnds.lt_pow _)⟩
  have hV : Small (c.extend (a Cell) X).size fun e => (X e).len ^ WidthPlan.f (φ e) :=
    (g1.covers).mono fun e => by
      rw [hlen, Cube.PlanPortFacts2.vol_eq]; exact Cube.PlanPortFacts2.V_le _
  have L := PlannerPoC.lift_moves (c.extend (a Cell) X) X (fun e => WidthPlan.f (φ e)) hY hN hf
    (fun e => by rw [hlen]; exact Nat.two_pow_pos _) hbd hV
  refine ⟨d, Bench.caseM (W := fun e => V (φ e) + WidthPlan.f (φ e) + (small (φ e) + 2) ^ d)
    (Moves.weaken hT (Dom.of_le fun e => by dsimp only; omega)) (Moves.weaken L (Dom.of_le fun e => ?_))⟩
  rw [hlen, Cube.PlanPortFacts2.vol_eq]; omega

/-! ## The stage -/

theorem inst101 : b10.Instant b1 fun k => k :=
  Instant.next (Instant.extend (t := TCharged) b9 charged) inst91

abbrev cL : Bench false (During WidthPlan.W) := b10.scan WidthPlan.W

theorem iL : cL.Instant b1 fun d => d.i := Instant.next (Instant.scan b10 WidthPlan.W) inst101

abbrev nm : During WidthPlan.W → ℕ := fun d => WidthPlan.m d.i

abbrev cJ : Bench false (During nm) := cL.scan nm

theorem iJ : cJ.Instant b1 fun e => e.i.i := Instant.next (Instant.scan cL nm) iL

theorem labJ : cJ.Grain (fun e => small e.i.i) fun e => e.i.j :=
  Grain.transfer (S := fun d : During WidthPlan.W => small d.i) (f := During.i)
    (chopG (PlanStageCharged.WG inst101) : cL.Grain (fun d => small d.i) During.j) (Instant.scan cL nm)

theorem jJ : cJ.Grain (fun e => small e.i.i) During.j :=
  chopG (mG iL : cL.Grain (fun d => small d.i) nm)

theorem oJ : cJ.Dry (fun e => small e.i.i) (a w) fun e => ooT e.i.i := ooT_dry iJ

theorem nmL : cL.Nick nm :=
  ⟨(prmM iL).snd.snd.snd.snd.fst, ZB iL fun d => Cube.PlanStageCharged.m_le_Z _⟩

theorem nW : b10.Nick WidthPlan.W :=
  ⟨(prmM inst101).snd.snd.snd.snd.snd.snd.snd.snd.fst,
    (PlanStageCodes.Uq inst101).mono fun k => PlanStageCodes.W_le_U _⟩

theorem one_label : ∃ D : ℕ, cL.Moves
    (fun d => WidthPlan.m d.i + WidthPlan.m d.i * (V d.i + WidthPlan.f d.i + (small d.i + 2) ^ D))
    (p (a (a Cell)) (a (a Cell))) fun d =>
      (Tape.tab (WidthPlan.m d.i) fun j => liftColumns (dstT d.i d.j j) (WidthPlan.f d.i),
       Tape.tab (WidthPlan.m d.i) fun j => liftColumns (srcT d.i d.j j) (WidthPlan.f d.i)) := by
  obtain ⟨D1, h1⟩ := lift_one iJ (fun e => dstT e.i.i e.i.j e.j) (dstT_dry iJ oJ labJ jJ)
    (fun e => dstT_len _ _ _) (fun e => dstT_bounded _ _ _)
  obtain ⟨D2, h2⟩ := lift_one iJ (fun e => srcT e.i.i e.i.j e.j) (srcT_dry iJ oJ labJ jJ)
    (fun e => srcT_len _ _ _) (fun e => srcT_bounded _ _ _)
  have hp : ∀ e : During nm, (small e.i.i + 2) ^ D1 ≤ (small e.i.i + 2) ^ (D1 + D2) ∧
      (small e.i.i + 2) ^ D2 ≤ (small e.i.i + 2) ^ (D1 + D2) :=
    fun e => ⟨Nat.pow_le_pow_right (by omega) (by omega), Nat.pow_le_pow_right (by omega) (by omega)⟩
  have A1 := arrayM (t := a Cell)
    (u := fun d _ => V d.i + WidthPlan.f d.i + (small d.i + 2) ^ (D1 + D2))
    nmL (fun d j => liftColumns (dstT d.i d.j j) (WidthPlan.f d.i))
    (h1.weaken (Dom.of_le fun e => by have := (hp e).1; omega))
  have A2 := arrayM (t := a Cell)
    (u := fun d _ => V d.i + WidthPlan.f d.i + (small d.i + 2) ^ (D1 + D2))
    nmL (fun d j => liftColumns (srcT d.i d.j j) (WidthPlan.f d.i))
    (h2.weaken (Dom.of_le fun e => by have := (hp e).2; omega))
  refine ⟨D1 + D2, (Moves.pair A1 A2).weaken (Dom.of_le fun d => ?_)⟩
  simp only [sum_const, card_range, smul_eq_mul, le_refl]

theorem cost_le (D k : ℕ) :
    WidthPlan.W k + ∑ _l ∈ range (WidthPlan.W k),
      (WidthPlan.m k + WidthPlan.m k * (V k + WidthPlan.f k + (small k + 2) ^ D)) ≤
      nLabel k * V k + WidthPlan.W k * (1 + WidthPlan.m k * (1 + WidthPlan.f k + (small k + 2) ^ D)) := by
  simp only [sum_const, card_range, smul_eq_mul, nLabel]
  have : WidthPlan.W k * (WidthPlan.m k + WidthPlan.m k * (V k + WidthPlan.f k + (small k + 2) ^ D)) ≤
      2 * WidthPlan.m k * WidthPlan.W k * V k +
        WidthPlan.W k * (WidthPlan.m k * (1 + WidthPlan.f k + (small k + 2) ^ D)) := by
    have e : WidthPlan.W k * (WidthPlan.m k + WidthPlan.m k * (V k + WidthPlan.f k + (small k + 2) ^ D)) =
        WidthPlan.m k * WidthPlan.W k * V k +
          WidthPlan.W k * (WidthPlan.m k * (1 + WidthPlan.f k + (small k + 2) ^ D)) := by ring
    rw [e]
    have : WidthPlan.m k * WidthPlan.W k * V k ≤ 2 * WidthPlan.m k * WidthPlan.W k * V k := by
      nlinarith [Nat.zero_le (WidthPlan.m k * WidthPlan.W k * V k)]
    omega
  have e2 : WidthPlan.W k * (1 + WidthPlan.m k * (1 + WidthPlan.f k + (small k + 2) ^ D)) =
      WidthPlan.W k + WidthPlan.W k * (WidthPlan.m k * (1 + WidthPlan.f k + (small k + 2) ^ D)) := by ring
  rw [e2]
  omega

theorem small_G (D : ℕ) :
    Small small fun k => WidthPlan.W k * (1 + WidthPlan.m k * (1 + WidthPlan.f k + (small k + 2) ^ D)) := by
  have hs : Small small fun k => small k + 2 := (Small.self _).add (Small.const _ 2)
  refine ((Small.self small).mul ((Small.const _ 1).add ((Small.self small).mul
    (((Small.const _ 1).add (Small.self small)).add (hs.pow D))))).mono fun k => ?_
  have hW := PlanStageCodes.W_le_small k
  have hm : WidthPlan.m k ≤ small k := (Cube.PlanStageCharged.m_le_Z k).trans
    (PlanStageEnds.pow_smallExp_le k)
  have hf : WidthPlan.f k ≤ small k := (PlanStageEnds.f_le_k k).trans (le_small k)
  exact Nat.mul_le_mul hW (Nat.add_le_add_left (Nat.mul_le_mul hm (by omega)) _)

/-- **C4.** The charged charts per label: `nLabel` tapes of length `V`. -/
theorem stage_labels' : Lin b10 nLabel TLabel labelCharts := by
  obtain ⟨D, h⟩ := one_label
  have hA := arrayM (t := p (a (a Cell)) (a (a Cell)))
    (u := fun k _ => WidthPlan.m k + WidthPlan.m k * (V k + WidthPlan.f k + (small k + 2) ^ D))
    nW (fun k l =>
      (Tape.tab (WidthPlan.m k) fun j => liftColumns (dstT k l j) (WidthPlan.f k),
       Tape.tab (WidthPlan.m k) fun j => liftColumns (srcT k l j) (WidthPlan.f k))) h
  exact Lin.of_moves (hA.congr fun k => (labelCharts_eq k).symm) (cost_le D) (small_G D)

end

end Cube.PlanStageLabels


