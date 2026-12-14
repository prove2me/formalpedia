-- Prove2me | Definitions.hex_16.hex_71.Def_DSubmissionCubePlanStageTreesKit
-- name    : DSubmissionCubePlanStageTreesKit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:37:54.535068+00:00
-- url     : https://prove2.me/theorems/1671ad9b-f214-5a53-8e48-722ed2d8fa3b
-- title:
--   D module Submission.Cube.PlanStageTreesKit
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_02.hex_8d.Def_DSubmissionMultiscalePlanStageTreesKit
import Definitions.hex_9a.hex_0d.Def_DSubmissionCubePlanStageTreesMath
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_13.hex_f9.Def_DSubmissionMultiscalePlanStageTreesMath
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false

/-! # D2 helper: generic `Dry` derivations of the numeric tree tables

Every lemma here works on an arbitrary bench `c` with an `Instant` into `b3` along `π`
(`hc : c.Instant b3 π`), with work measure `fun x => small (π x)`.

Cube port of `Multiscale/PlanStageTreesKit.lean` (credit to its authors). Only the declarations
that read the width plan are copied, with
`Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}` replaced by the cube modules (cube
read-backs of the parameter tuple in `Cube/PlanPortFacts3.lean`); cube names in
`Cube.PlanStageTrees` shadow the multiscale ones. -/

namespace Cube.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty OAI.PowerSaving.Binary
open Finset Filter Bench
open Cube.WidthPlan Cube.PlannerSpec
open Multiscale (Shape)
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol
  TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
open Multiscale.PlanStageTrees
open Multiscale.ChartDigits (wbit wbit_lt)
open Multiscale.PlanCanParams (grain_sub grain_lift sumG)
noncomputable section

/-! ## Size facts -/

theorem small_eventually : ∀ᶠ k in atTop, small k ≤ 2 ^ k := by
  filter_upwards [Cube.PlannerSpec.small_dom 1] with k hk
  have h1 : V k ≤ 2 ^ k := by
    have h := low_le k
    unfold low at h
    unfold V
    exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm]; omega)
  rw [pow_one] at hk; omega

theorem small_pow : Small (fun k : ℕ => 2 ^ k) small := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 small_eventually
  refine ((((Small.const _ 1).mul (Small.self _)).add (Small.const _ (∑ j ∈ range N, small j)))).mono
    fun k => ?_
  rcases Nat.lt_or_ge k N with hk | hk
  · have := single_le_sum (f := small) (fun _ _ => Nat.zero_le _) (mem_range.2 hk); omega
  · have := hN k hk; omega

/-- The exponent bound of every shift: label bits plus positions. -/
def bnd (k : ℕ) : ℕ := labelBits k + (Sh k).L

theorem two_bnd_le (k : ℕ) : 2 ^ bnd k ≤ small k := by
  have : 2 ^ bnd k ≤ 2 ^ smallExp k :=
    Nat.pow_le_pow_right (by norm_num) (by
      have : (Sh k).L = Policy.L k := rfl
      unfold bnd smallExp; omega)
  unfold small; omega

theorem bnd_lt_small (k : ℕ) : bnd k < small k := (Nat.lt_two_pow_self).trans_le (two_bnd_le k)

theorem ma_le_small (k : ℕ) : 2 ^ (m k + Cube.WidthPlan.a k) ≤ small k := by
  have : 2 ^ (m k + Cube.WidthPlan.a k) ≤ 2 ^ smallExp k :=
    Nat.pow_le_pow_right (by norm_num) (by unfold smallExp; omega)
  unfold small; omega

theorem d_le_L (k : ℕ) : (Sh k).d ≤ (Sh k).L := by
  show Policy.d k ≤ Policy.L k
  unfold Policy.d Multiscale.Policy.blocks
  have := Nat.sqrt_le_self (Policy.L k)
  have := Cube.WidthPlan.L_pos k
  exact max_le (by assumption) (by assumption)

theorem sS {F : ℕ → ℕ} (h : ∀ k, F k ≤ small k) : Small small F := (Small.self _).mono h

theorem sSb {F : ℕ → ℕ} (h : ∀ k, F k ≤ bnd k) : Small small F := sS fun k => (h k).trans (bnd_lt_small k).le

/-! ## The generic context -/

section Ctx
variable {κ : Type} {c : Bench false κ} {π : κ → ℕ}

abbrev SM (π : κ → ℕ) : κ → ℕ := fun x => small (π x)

theorem cS (hc : c.Instant b3 π) {F : ℕ → ℕ} (h : Small small F) :
    Small c.size fun x => F (π x) :=
  ((h.trans small_pow).reindex π).trans hc.covers

theorem cSm {F : ℕ → ℕ} (h : Small small F) : Small (SM π) fun x => F (π x) := h.reindex π

theorem rd (hc : c.Instant b3 π) {t : Ty} {v : ℕ → T t} (h : b3.Moves (fun _ => 0) t v) :
    c.Moves (fun _ => 0) t fun x => v (π x) := Moves.transfer h hc

theorem b3par : b3.Moves (fun _ => 0) Multiscale.PlanCanParams.Out params :=
  (Moves.snd (v := fun i => (b3.env i).1.1) (Moves.fst (v := fun i => (b3.env i).1)
    (Moves.fst (v := b3.env) (envNow b3)))).congr fun _ => rfl
theorem b3cod : b3.Moves (fun _ => 0) TCodes codes :=
  (Moves.snd (v := fun i => (b3.env i).1) (Moves.fst (v := b3.env) (envNow b3))).congr fun _ => rfl
theorem b3key : b3.Moves (fun _ => 0) TKeys keyTab :=
  (Moves.snd (v := b3.env) (envNow b3)).congr fun _ => rfl

/-- A scalar read from the environment. -/
theorem gRead (hc : c.Instant b3 π) {F : ℕ → ℕ} (h : b3.Moves (fun _ => 0) w F)
    (hF : Small small F) : c.Grain (SM π) fun x => F (π x) :=
  ⟨(rd hc h).dunes _, cS hc hF⟩

theorem gL (hc : c.Instant b3 π) : c.Grain (SM π) fun x => (Sh (π x)).L :=
  (gRead hc (F := fun k => (params k).1.2.1) (Moves.fst (Moves.snd (Moves.fst b3par)))
    (sSb fun k => by rw [Cube.PlanPortFacts3.params_L]; exact Nat.le_add_left _ _)).congr
    fun x => Cube.PlanPortFacts3.params_L _

theorem gd (hc : c.Instant b3 π) : c.Grain (SM π) fun x => (Sh (π x)).d :=
  (gRead hc (F := fun k => (params k).1.2.2) (Moves.snd (Moves.snd (Moves.fst b3par)))
    (sSb fun k => by rw [Cube.PlanPortFacts3.params_d]; exact (d_le_L k).trans (Nat.le_add_left _ _))).congr
    fun x => Cube.PlanPortFacts3.params_d _

theorem gm (hc : c.Instant b3 π) : c.Grain (SM π) fun x => m (π x) :=
  (gRead hc (F := fun k => (params k).2.2.2.2.1)
    (Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd b3par)))))
    (sS fun k => by
      rw [Cube.PlanPortFacts3.params_m]
      exact ((Nat.le_add_right _ _).trans (Nat.lt_two_pow_self).le).trans (ma_le_small k))).congr
    fun x => Cube.PlanPortFacts3.params_m _

theorem ga (hc : c.Instant b3 π) : c.Grain (SM π) fun x => Cube.WidthPlan.a (π x) :=
  (gRead hc (F := fun k => (params k).2.2.2.2.2.2.2.1)
    (Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd b3par)))))))) (sS fun k => by
      rw [Cube.PlanPortFacts3.params_a]
      exact ((Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le).trans (ma_le_small k))).congr
    fun x => Cube.PlanPortFacts3.params_a _

theorem gLook (hc : c.Instant b3 π) {T : ℕ → Tape ℕ} (hT : b3.Moves (fun _ => 0) (a w) T)
    {p : κ → ℕ} (hp : c.Grain (SM π) p) {G : ℕ → ℕ} (hG : Small small G)
    (hF : ∀ k j, (T k).look j 0 ≤ G k) :
    c.Grain (SM π) fun x => (T (π x)).look (p x) 0 :=
  ⟨Dry.look ((rd hc hT).dunes _) hp.dry, (cS hc hG).mono fun x => hF _ _⟩

theorem dLen {t : Ty} {v : κ → Tape (T t)} (h : c.Dry (SM π) (a t) v)
    (hs : Small c.size fun x => (v x).len) : c.Dry (SM π) w fun x => (v x).len :=
  let ⟨d, h⟩ := h; ⟨d, Can.len h hs⟩

theorem gTwo (hc : c.Instant b3 π) {e : κ → ℕ} (he : c.Grain (SM π) e) (hb : ∀ x, e x ≤ bnd (π x)) :
    c.Grain (SM π) fun x => 2 ^ e x :=
  Grain.twoPow he ((cSm (F := bnd) (sSb fun _ => le_rfl)).mono hb)
    ((cS hc (F := small) (sS fun _ => le_rfl)).mono fun x =>
      (Nat.pow_le_pow_right (by norm_num) (hb x)).trans (two_bnd_le _))

theorem gWbit (hc : c.Instant b3 π) {x b : κ → ℕ} (hx : c.Grain (SM π) x) (hb : c.Grain (SM π) b)
    (hbb : ∀ z, b z ≤ bnd (π z)) : c.Grain (SM π) fun z => wbit (x z) (b z) :=
  (hx.div (gTwo hc hb hbb)).residue (Grain.wc 2)

theorem rr_le_bnd (k p : ℕ) : rr k p ≤ bnd k := (rr_le k p).trans (Nat.le_add_right _ _)
theorem of_le_bnd (k p : ℕ) : of k p ≤ bnd k := (of_le k p).trans (Nat.le_add_right _ _)

theorem gRR (hc : c.Instant b3 π) {p : κ → ℕ} (hp : c.Grain (SM π) p) :
    c.Grain (SM π) fun x => rr (π x) (p x) :=
  gLook hc (T := fun k => (params k).2.1.2.2.2.2)
    (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.fst (Moves.snd b3par)))))) hp
    (sSb fun _ => le_rfl) fun k j => rr_le_bnd k j

theorem bl_le (k p : ℕ) : bl k p ≤ (Sh k).d := by
  unfold bl
  rw [Cube.PlanPortFacts3.params_blk, Tape.look_tab]
  split_ifs
  · unfold Cube.PlannerSpec.blkN
    cases h : (List.range (Policy.d k)).find? fun i => decide (p < Multiscale.Policy.prefixSize (Policy.L k) (Policy.d k) i)
    · rfl
    · exact (List.mem_range.1 (List.mem_of_find?_eq_some h)).le
  · omega

theorem gBL (hc : c.Instant b3 π) {p : κ → ℕ} (hp : c.Grain (SM π) p) :
    c.Grain (SM π) fun x => bl (π x) (p x) :=
  gLook hc (T := fun k => (params k).2.1.2.2.2.1)
    (Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.fst (Moves.snd b3par)))))) hp
    (sSb fun k => (d_le_L k).trans (Nat.le_add_left _ _)) fun k j => bl_le k j

theorem gOF (hc : c.Instant b3 π) {p : κ → ℕ} (hp : c.Grain (SM π) p) :
    c.Grain (SM π) fun x => of (π x) (p x) :=
  gLook hc (T := fun k => (codes k).1.1) (Moves.fst (Moves.fst b3cod)) hp
    (sSb fun _ => le_rfl) fun k j => of_le_bnd k j

theorem gOO (hc : c.Instant b3 π) {p : κ → ℕ} (hp : c.Grain (SM π) p) :
    c.Grain (SM π) fun x => oo (π x) (p x) :=
  gLook hc (T := fun k => (codes k).1.2) (Moves.snd (Moves.fst b3cod)) hp
    (sS fun k => ((Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le).trans (ma_le_small k))
    fun k j => oo_le k j

theorem dBank (hc : c.Instant b3 π) {i s : κ → ℕ} (hi : c.Grain (SM π) i) (hs : c.Grain (SM π) s) :
    c.Dry (SM π) TBank fun x => bank (π x) (i x) (s x) :=
  Dry.look (Dry.look ((rd hc (Moves.snd b3cod)).dunes _) hi.dry) hs.dry

theorem W_small : Small small W := sS fun k => by
  have : W k ≤ 2 ^ smallExp k := Nat.pow_le_pow_right (by norm_num) (by unfold smallExp; omega)
  unfold small; omega

theorem twoL_small : Small small fun k => 2 ^ (Sh k).L := sS fun k => by
  have : 2 ^ (Sh k).L ≤ 2 ^ smallExp k :=
    Nat.pow_le_pow_right (by norm_num) (by unfold smallExp; show (Policy.L k) ≤ _; omega)
  unfold small; omega

theorem gFC (hc : c.Instant b3 π) {i s j : κ → ℕ} (hi : c.Grain (SM π) i) (hs : c.Grain (SM π) s)
    (hj : c.Grain (SM π) j) : c.Grain (SM π) fun x => fc (π x) (i x) (s x) (j x) :=
  ⟨Dry.look (Dry.fst (dBank hc hi hs)) hj.dry, (cS hc W_small).mono fun x => (fc_lt _ _ _ _).le⟩

theorem gFM (hc : c.Instant b3 π) {i s j : κ → ℕ} (hi : c.Grain (SM π) i) (hs : c.Grain (SM π) s)
    (hj : c.Grain (SM π) j) : c.Grain (SM π) fun x => fm (π x) (i x) (s x) (j x) :=
  ⟨Dry.look (Dry.snd (dBank hc hi hs)) hj.dry, (cS hc twoL_small).mono fun x => (fm_lt _ _ _ _).le⟩

theorem bnd_small : Small small bnd := sSb fun _ => le_rfl

theorem L_le_bnd (k : ℕ) : (Sh k).L ≤ bnd k := Nat.le_add_left _ _

theorem H_small : Small small fun k => m k + Cube.WidthPlan.a k :=
  sS fun k => (Nat.lt_two_pow_self).le.trans (ma_le_small k)

theorem inst_scan (hc : c.Instant b3 π) (n : κ → ℕ) : (c.scan n).Instant b3 fun d => π d.i :=
  Instant.next (Instant.scan c n) hc

theorem gDig (hc : c.Instant b3 π) {u p : κ → ℕ} (hu : c.Grain (SM π) u) (hp : c.Grain (SM π) p) :
    c.Grain (SM π) fun x => dig (π x) (u x) (p x) :=
  (hu.div (gTwo hc (gOF hc hp) fun x => of_le_bnd _ _)).residue
    (gTwo hc (gRR hc hp) fun x => rr_le_bnd _ _)

theorem sum_wbit_le (x y r : ℕ) : ∑ b ∈ range r, wbit x b * wbit y b ≤ r := by
  calc ∑ b ∈ range r, wbit x b * wbit y b ≤ ∑ _b ∈ range r, 1 := sum_le_sum fun b _ => by
        have := wbit_lt x b; have := wbit_lt y b
        have : wbit x b * wbit y b ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
        omega
    _ = r := by simp

theorem gDot (hc : c.Instant b3 π) {x y r : κ → ℕ} (hx : c.Grain (SM π) x) (hy : c.Grain (SM π) y)
    (hr : c.Grain (SM π) r) (hrb : ∀ z, r z ≤ bnd (π z)) :
    c.Grain (SM π) fun z => dotN (x z) (y z) (r z) := by
  have hc' := inst_scan hc r
  have hj := chopG hr
  have hjb : ∀ d : During r, d.j ≤ bnd (π d.i) := fun d => d.hj.le.trans (hrb _)
  have hbody := (gWbit hc' (grain_lift hx) hj hjb).mul (gWbit hc' (grain_lift hy) hj hjb)
  have hs := sumG hr ((cSm (π := π) bnd_small).mono hrb) (fun z b => wbit (x z) b * wbit (y z) b)
    hbody.dry ((cS hc bnd_small).mono fun z => (sum_wbit_le _ _ _).trans (hrb z))
  exact hs.residue (Grain.wc 2)

theorem gCol (hc : c.Instant b3 π) {i s j φ p y : κ → ℕ} (hi : c.Grain (SM π) i)
    (hs : c.Grain (SM π) s) (hj : c.Grain (SM π) j) (hφ : c.Grain (SM π) φ)
    (hp : c.Grain (SM π) p) (hy : c.Grain (SM π) y) (hpb : ∀ z, p z ≤ bnd (π z)) :
    c.Grain (SM π) fun z => colN (π z) (i z) (s z) (j z) (φ z) (p z) (y z) :=
  ((gDot hc (gDig hc (gFC hc hi hs hj) hp) hy (gRR hc hp) fun _ => rr_le_bnd _ _).add
    (gWbit hc (gFM hc hi hs hφ) hp hpb)).residue (Grain.wc 2)

/-- Equality test as a word. -/
theorem gEq {x y : κ → ℕ} (hx : c.Grain (SM π) x) (hy : c.Grain (SM π) y) :
    c.Grain (SM π) fun z => if x z = y z then 1 else 0 :=
  (grain_sub (Grain.wc 1) ((Grain.cmp hx hy).add (Grain.cmp hy hx))).congr fun z => by
    rcases lt_trichotomy (x z) (y z) with h | h | h
    · simp [h, h.ne, Nat.lt_asymm h]
    · simp [h]
    · simp [h, h.ne', Nat.lt_asymm h]

theorem eq_word_iff (x y : ℕ) : decide (x = y) = true ↔ (if x = y then 1 else 0) ≠ 0 := by
  split_ifs with h <;> simp [h]

theorem gRed (hc : c.Instant b3 π) {i s j φ u : κ → ℕ} (hi : c.Grain (SM π) i)
    (hs : c.Grain (SM π) s) (hj : c.Grain (SM π) j) (hφ : c.Grain (SM π) φ) (hu : c.Grain (SM π) u) :
    c.Grain (SM π) fun z => redN (π z) (i z) (s z) (j z) (φ z) (u z) := by
  have hn := gL hc
  have hc' := inst_scan hc fun z => (Sh (π z)).L
  have hp := chopG hn
  have hpb : ∀ d : During fun z => (Sh (π z)).L, d.j ≤ bnd (π d.i) :=
    fun d => d.hj.le.trans (L_le_bnd _)
  have h1 := gEq (gBL hc' hp) (grain_lift hi)
  have h2 := gEq (gCol hc' (grain_lift hi) (grain_lift hs) (grain_lift hj) (grain_lift hφ) hp
    (gDig hc' (grain_lift hu) hp) hpb) (Grain.wc 0)
  have h := Multiscale.PlanCanList.count_grain hn ((cSm (π := π) bnd_small).mono fun z => L_le_bnd _)
    (fun z p => decide (bl (π z) p = i z ∧ colN (π z) (i z) (s z) (j z) (φ z) p (dig (π z) (u z) p) = 0))
    _ (h1.mul h2).dry fun d => by
      simp only [decide_eq_true_eq]
      split_ifs with e1 e2 e2 <;> simp [e1, e2]
  exact h

theorem gSize (hc : c.Instant b3 π) {i : κ → ℕ} (hi : c.Grain (SM π) i) :
    c.Grain (SM π) fun z => sizeN (π z) (i z) := by
  have hn := gL hc
  have hc' := inst_scan hc fun z => (Sh (π z)).L
  have hp := chopG hn
  have h1 := gEq (gBL hc' hp) (grain_lift hi)
  exact Multiscale.PlanCanList.count_grain hn ((cSm (π := π) bnd_small).mono fun z => L_le_bnd _)
    (fun z p => decide (bl (π z) p = i z)) _ h1.dry fun d => eq_word_iff _ _

/-- The eligibility word of `okN src`. -/
def okW (src : Bool) (k i s j φ u : ℕ) : ℕ :=
  if redN k i s j φ u = (if src then s else 0) + (sizeN k i - s) / 2 then 1 else 0

theorem okN_iff (src : Bool) (k i s j φ u : ℕ) :
    okN src k i (s, j, φ) u = true ↔ okW src k i s j φ u ≠ 0 := eq_word_iff _ _

theorem gOk (src : Bool) (hc : c.Instant b3 π) {i s j φ u : κ → ℕ} (hi : c.Grain (SM π) i)
    (hs : c.Grain (SM π) s) (hj : c.Grain (SM π) j) (hφ : c.Grain (SM π) φ) (hu : c.Grain (SM π) u) :
    c.Grain (SM π) fun z => okW src (π z) (i z) (s z) (j z) (φ z) (u z) := by
  have hr := gRed hc hi hs hj hφ hu
  have hq := (grain_sub (gSize hc hi) hs).div (Grain.wc 2)
  cases src
  · exact gEq hr ((Grain.wc 0).add hq)
  · exact gEq hr (hs.add hq)

/-! ## Flags -/

theorem posN_le (k x : ℕ) : posN k x ≤ (Sh k).L := by
  unfold posN
  cases h : (List.range (Sh k).L).find? fun p => decide (x < oo k p + (2 ^ rr k p - 1))
  · rfl
  · exact (List.mem_range.1 (List.mem_of_find?_eq_some h)).le

theorem gPos (hc : c.Instant b3 π) {x : κ → ℕ} (hx : c.Grain (SM π) x) :
    c.Grain (SM π) fun z => posN (π z) (x z) := by
  have hn := gL hc
  have hc' := inst_scan hc fun z => (Sh (π z)).L
  have hp := chopG hn
  have hpb : ∀ d : During fun z => (Sh (π z)).L, d.j ≤ bnd (π d.i) :=
    fun d => d.hj.le.trans (L_le_bnd _)
  have hv := Grain.cmp (grain_lift hx) ((gOO hc' hp).add
    (grain_sub (gTwo hc' (gRR hc' hp) fun d => rr_le_bnd _ _) (Grain.wc 1)))
  exact Multiscale.PlanCanList.findD_grain hn ((cSm (π := π) bnd_small).mono fun z => L_le_bnd _)
    (fun z p => decide (x z < oo (π z) p + (2 ^ rr (π z) p - 1))) _ hv.dry fun d => by
      simp only [decide_eq_true_eq]; split_ifs <;> simp_all

/-- `flagN` in branch form. -/
theorem flagN_branch (k want i s j φ u q : ℕ) :
    flagN k want i s j φ u q =
      if (1 - (if q % (m k + Cube.WidthPlan.a k) < m k then 1 else 0)) *
          (1 - (if q % (m k + Cube.WidthPlan.a k) - m k < (Sh k).L - 1 then 1 else 0)) = 0 then 0
      else (if bl k (pN k q) = i then 1 else 0) *
        (if (colN k i s j φ (pN k q) (dig k u (pN k q)) +
          dotN (dig k (fc k i s j) (pN k q)) (xN k q - oo k (pN k q) + 1) (rr k (pN k q))) % 2 = want
          then 1 else 0) := by
  unfold flagN
  by_cases h1 : m k ≤ q % (m k + Cube.WidthPlan.a k) <;>
  by_cases h2 : (Sh k).L - 1 ≤ q % (m k + Cube.WidthPlan.a k) - m k <;>
  simp only [h1, h2, true_and, and_true, not_le, not_lt, ite_true, ite_false, if_neg, if_pos,
    Nat.not_lt.2, not_false_eq_true] <;> split_ifs <;> simp_all <;> omega

theorem gFlag (hc : c.Instant b3 π) (want : ℕ) {i s j φ u q : κ → ℕ} (hi : c.Grain (SM π) i)
    (hs : c.Grain (SM π) s) (hj : c.Grain (SM π) j) (hφ : c.Grain (SM π) φ) (hu : c.Grain (SM π) u)
    (hq : c.Grain (SM π) q) :
    c.Grain (SM π) fun z => flagN (π z) want (i z) (s z) (j z) (φ z) (u z) (q z) := by
  have hH := (gm hc).add (ga hc)
  have hqH := hq.residue hH
  have hm := gm hc
  have hL1 := grain_sub (gL hc) (Grain.wc 1)
  have hcond := (grain_sub (Grain.wc 1) (Grain.cmp hqH hm)).mul
    (grain_sub (Grain.wc 1) (Grain.cmp (grain_sub hqH hm) hL1))
  have hx : c.Grain (SM π) fun z => xN (π z) (q z) := grain_sub (grain_sub hqH hm) hL1
  have hp : c.Grain (SM π) fun z => pN (π z) (q z) := gPos hc hx
  have hpb : ∀ z, pN (π z) (q z) ≤ bnd (π z) := fun z => (posN_le _ _).trans (L_le_bnd _)
  have hcol := gCol hc hi hs hj hφ hp (gDig hc hu hp) hpb
  have hdot := gDot hc (gDig hc (gFC hc hi hs hj) hp) ((grain_sub hx (gOO hc hp)).add (Grain.wc 1))
    (gRR hc hp) fun _ => rr_le_bnd _ _
  have hin := (gEq (gBL hc hp) hi).mul (gEq ((hcol.add hdot).residue (Grain.wc 2)) (Grain.wc want))
  refine ⟨(Dry.branch hcond.dry (Dry.wc 0) hin.dry).congr fun z => (flagN_branch ..).symm,
    (Small.const _ 1).mono fun z => ?_⟩
  unfold flagN; split_ifs <;> omega

theorem gFlags (hc : c.Instant b3 π) (want : ℕ) {i s j φ u : κ → ℕ} (hi : c.Grain (SM π) i)
    (hs : c.Grain (SM π) s) (hj : c.Grain (SM π) j) (hφ : c.Grain (SM π) φ) (hu : c.Grain (SM π) u) :
    c.Dry (SM π) (a w) fun z => Tape.tab (2 * (m (π z) + Cube.WidthPlan.a (π z)))
      (flagN (π z) want (i z) (s z) (j z) (φ z) (u z)) := by
  have hn := (Grain.wc 2).mul ((gm hc).add (ga hc))
  have hc' := inst_scan hc fun z => 2 * (m (π z) + Cube.WidthPlan.a (π z))
  exact arrayG (t := w) hn ((cSm (π := π) ((Small.const _ 2).mul H_small)))
    (fun z q => flagN (π z) want (i z) (s z) (j z) (φ z) (u z) q)
    (gFlag hc' want (grain_lift hi) (grain_lift hs) (grain_lift hj) (grain_lift hφ) (grain_lift hu)
      (chopG hn)).dry

end Ctx

end
end Cube.PlanStageTrees


