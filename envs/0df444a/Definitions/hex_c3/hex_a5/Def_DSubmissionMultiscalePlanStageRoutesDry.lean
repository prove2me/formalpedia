-- Prove2me | Definitions.hex_c3.hex_a5.Def_DSubmissionMultiscalePlanStageRoutesDry
-- name    : DSubmissionMultiscalePlanStageRoutesDry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:07:57.916796+00:00
-- url     : https://prove2.me/theorems/c3a555cf-86f7-5396-bf94-00066f71826e
-- title:
--   D module Submission.Multiscale.PlanStageRoutesDry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_37.hex_b7.Def_DSubmissionMultiscalePlanStageRoutesGen
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_2d.hex_11.Def_DSubmissionMultiscalePlanStageEndsRAM
import Definitions.hex_08.hex_37.Def_DSubmissionMultiscalePlanStageSpectraValue
import Definitions.hex_01.hex_fb.Def_DSubmissionMultiscalePlanStageSpectra
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # B2 helper: `Dry` derivation of one route chart

`KD`: the numeric key data, parameter tables and local word of one route chart, on any bench.
From `KD`: the letter tape of the coset label (`vlTp_dry`), the route contexts of the plain and the
pivot kind, the source and destination column tables (`RSp_dry`, `RDp_dry`) and the lifted charts
(`route_src_moves`, `route_dst_moves`, cost `N^f + f + poly`). -/

namespace Multiscale.PlanStageRoutes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.ChartDigits
open Multiscale.PlanCanParams (grain_sub grain_lift sumG)
open Multiscale.PlanStageEnds (Bd G_eq G_ite G_wbit G_mod2 lk)
open Multiscale.PlanStageSpectra (sN pivN sG pivG)
open Multiscale.PlannerSpec (Cell)
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns bounded)
noncomputable section

variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}

/-! ## Coset letters -/

section Letters
variable {Z : ι → ℕ} (hB : Bd b S Z)
include hB

theorem Bd.zS : Small S Z := hB.lin fun _ => le_rfl

theorem G_cbit {fc fl cn x ell dO rp q : ι → ℕ} (hfc : b.Grain S fc) (hfl : b.Grain S fl)
    (hcn : b.Grain S cn) (hx : b.Grain S x) (hell : b.Grain S ell) (hdO : b.Grain S dO)
    (hrp : b.Grain S rp) (hq : b.Grain S q) (hellZ : ∀ i, ell i ≤ Z i) (hrpZ : ∀ i, rp i ≤ Z i) :
    b.Grain S fun i => cbitN (fc i) (fl i) (cn i) (x i) (ell i) (dO i) (rp i) (q i) := by
  have hpv := pivG Z (Bd.zS hB) hB.w hfc hrp hrpZ
  have hB1 := hB.up rp
  have hj : (b.scan rp).Grain (fun d => S d.i) During.j := chopG hrp
  have hw := G_wbit hB1 (grain_lift hfc) hj fun d => by have := d.hj; have := hrpZ d.i; omega
  have hs := sG (fun d : During rp => Z d.i) (Bd.zS hB1) hB1.w (grain_lift hx) (grain_lift hell)
    (grain_lift hdO) (grain_lift hrp) (grain_lift hpv) hj (fun d => hellZ d.i)
  have hsum := sumG hrp (hB.lin hrpZ)
    (fun i j => wbit (fc i) j * sN (x i) (ell i) (dO i) (rp i) (pivN (fc i) (rp i)) j) (hw.mul hs).dry
    (hB.w.mono fun i => (PlanStageSpectra.sum_bits_le _ _ fun j => by
      have := wbit_lt (fc i) j; have := PlanStageSpectra.sN_le (x i) (ell i) (dO i) (rp i) (pivN (fc i) (rp i)) j
      nlinarith).trans ((hrpZ i).trans Nat.lt_two_pow_self.le))
  have hcor := G_mod2 ((hfl.add hcn).add hsum)
  have hsq := sG Z (Bd.zS hB) hB.w hx hell hdO hrp hpv hq hellZ
  exact (G_ite (grain_sub (Grain.wc 1) (G_eq hq hpv)) hcor hsq).congr fun i => by
    unfold cbitN
    by_cases h : q i = pivN (fc i) (rp i)
    · simp only [if_pos h, Nat.sub_self, ↓reduceIte]
    · simp only [if_neg h, Nat.sub_zero, one_ne_zero, ↓reduceIte]

theorem G_letN {dmb fc fl cn x ell dO rp oP cc : ι → ℕ} (hdmb : b.Grain S dmb) (hfc : b.Grain S fc)
    (hfl : b.Grain S fl) (hcn : b.Grain S cn) (hx : b.Grain S x) (hell : b.Grain S ell)
    (hdO : b.Grain S dO) (hrp : b.Grain S rp) (hoP : b.Grain S oP) (hcc : b.Grain S cc)
    (hellZ : ∀ i, ell i ≤ Z i) (horZ : ∀ i, oP i + rp i ≤ Z i) :
    b.Grain S fun i => letN (dmb i) (fc i) (fl i) (cn i) (x i) (ell i) (dO i) (rp i) (oP i) (cc i) := by
  have hrpZ : ∀ i, rp i ≤ Z i := fun i => by have := horZ i; omega
  have hB1 := hB.up rp
  have hj : (b.scan rp).Grain (fun d => S d.i) During.j := chopG hrp
  have hjZ : ∀ d : During rp, d.j ≤ Z d.i := fun d => by have := d.hj; have := hrpZ d.i; omega
  have hcb := G_cbit hB1 (grain_lift hfc) (grain_lift hfl) (grain_lift hcn) (grain_lift hx)
    (grain_lift hell) (grain_lift hdO) (grain_lift hrp) hj (fun d => hellZ d.i) (fun d => hrpZ d.i)
  have hwb := G_wbit hB1 (grain_lift hcc) ((grain_lift hoP).add hj) fun d => by
    have := d.hj; have := horZ d.i; omega
  have hpow := Grain.twoPow hj (hB1.lin hjZ) (hB1.pw hjZ)
  have hterm := (G_ite (grain_sub (Grain.wc 1) (G_eq (grain_lift hdmb) (Grain.wc 1))) hcb hwb).mul hpow
  refine (sumG hrp (hB.lin hrpZ) (fun i q => (if (1 - if dmb i = 1 then 1 else 0) = 0 then
      cbitN (fc i) (fl i) (cn i) (x i) (ell i) (dO i) (rp i) q else wbit (cc i) (oP i + q)) * 2 ^ q)
    hterm.dry (hB.w.mono fun i => (PlanStageEnds.digits_lt _ (fun q => by
      split_ifs <;> first | exact cbitN_lt _ _ _ _ _ _ _ _ | exact wbit_lt _ _) _).le.trans (Nat.pow_le_pow_right (by norm_num) (hrpZ i)))).congr
    fun i => ?_
  unfold letN
  refine sum_congr rfl fun q _ => ?_
  by_cases h : dmb i = 1
  · simp only [if_pos h, Nat.sub_self, ↓reduceIte]
  · simp only [if_neg h, Nat.sub_zero, one_ne_zero, ↓reduceIte]

omit hB in
theorem letN_le_pow (dmb fc fl cn x ell dO rp oP cc Z : ℕ) (h : rp ≤ Z) :
    letN dmb fc fl cn x ell dO rp oP cc ≤ 2 ^ Z :=
  (letN_lt _ _ _ _ _ _ _ _ _ _).le.trans (Nat.pow_le_pow_right (by norm_num) h)

theorem vlTp_dry {Lv dm cn x ell cc : ι → ℕ} {rT offT ddT fcT flT : ι → Tape ℕ}
    (hL : b.Grain S Lv) (hLZ : ∀ i, Lv i ≤ Z i) (hdm : b.Grain S dm) (hcn : b.Grain S cn)
    (hx : b.Grain S x) (hell : b.Grain S ell) (hcc : b.Grain S cc) (hellZ : ∀ i, ell i ≤ Z i)
    (hr : b.Dry S (a w) rT) (hoff : b.Dry S (a w) offT) (hdd : b.Dry S (a w) ddT)
    (hfc : b.Dry S (a w) fcT) (hfl : b.Dry S (a w) flT)
    (horZ : ∀ i p, lk (offT i) p + lk (rT i) p ≤ Z i) (hddB : ∀ i p, lk (ddT i) p ≤ 2 ^ Z i)
    (hfcB : ∀ i p, lk (fcT i) p ≤ 2 ^ Z i) (hflB : ∀ i p, lk (flT i) p ≤ 2 ^ Z i) :
    b.Dry S (a w) fun i => vlTp (Lv i) (dm i) (cn i) (x i) (ell i) (cc i) (rT i) (offT i) (ddT i) (fcT i) (flT i) := by
  have hs := Instant.scan b Lv
  have hP := chopG (S := S) hL
  have hPZ : ∀ d : During Lv, d.j ≤ Z d.i := fun d => by have := d.hj; have := hLZ d.i; omega
  have lkZ : ∀ {T : ι → Tape ℕ}, (∀ i p, lk (T i) p ≤ Z i) → ∀ i p, lk (T i) p ≤ 2 ^ Z i :=
    fun h i p => (h i p).trans Nat.lt_two_pow_self.le
  have rZ : ∀ i p, lk (rT i) p ≤ Z i := fun i p => by have := horZ i p; omega
  have oZ : ∀ i p, lk (offT i) p ≤ Z i := fun i p => by have := horZ i p; omega
  have g := G_letN (hB.up Lv) (G_wbit (hB.up Lv) (grain_lift hdm) hP hPZ)
    ((ev_look hB hfc hfcB).at hs hP) ((ev_look hB hfl hflB).at hs hP) (grain_lift hcn) (grain_lift hx)
    (grain_lift hell) ((ev_look hB hdd hddB).at hs hP) ((ev_look hB hr (lkZ rZ)).at hs hP)
    ((ev_look hB hoff (lkZ oZ)).at hs hP) (grain_lift hcc) (fun d => hellZ d.i) (fun d => horZ _ _)
  exact Dry.congr (arrayG hL (hB.lin hLZ) _ g.dry) fun _ => rfl

end Letters

/-! ## The key data of one route chart -/

/-- Numeric key data, parameter tables and local word of one route chart. -/
structure KD (b : Bench false ι) (S Z mv av Lv jv x ell dm pt ps hs cc : ι → ℕ)
    (rT offT ooT ppT spT dpT ddT fcT flT : ι → Tape ℕ) : Prop where
  B : Bd b S Z
  gm : b.Grain S mv
  ga : b.Grain S av
  gL : b.Grain S Lv
  gj : b.Grain S jv
  gx : b.Grain S x
  gell : b.Grain S ell
  gdm : b.Grain S dm
  gpt : b.Grain S pt
  gps : b.Grain S ps
  ghs : b.Grain S hs
  gcc : b.Grain S cc
  dr : b.Dry S (a w) rT
  doff : b.Dry S (a w) offT
  doo : b.Dry S (a w) ooT
  dpp : b.Dry S (a w) ppT
  dsp : b.Dry S (a w) spT
  ddp : b.Dry S (a w) dpT
  ddd : b.Dry S (a w) ddT
  dfc : b.Dry S (a w) fcT
  dfl : b.Dry S (a w) flT
  maZ : ∀ i, 2 * (mv i + av i) ≤ Z i
  LZ : ∀ i, Lv i ≤ Z i
  LL : ∀ i, Lv i * Lv i ≤ 2 ^ Z i
  dmL : ∀ i, dm i < 2 ^ Lv i
  ellZ : ∀ i, ell i ≤ Z i
  orZ : ∀ i p, lk (offT i) p + lk (rT i) p ≤ Z i
  ooB : ∀ i p, lk (ooT i) p ≤ 2 ^ Z i
  ppB : ∀ i p, lk (ppT i) p ≤ 2 ^ Z i
  spB : ∀ i p, lk (spT i) p ≤ 2 ^ Z i
  dpB : ∀ i p, lk (dpT i) p ≤ 2 ^ Z i
  ddB : ∀ i p, lk (ddT i) p ≤ 2 ^ Z i
  fcB : ∀ i p, lk (fcT i) p ≤ 2 ^ Z i
  flB : ∀ i p, lk (flT i) p ≤ 2 ^ Z i

section Key
variable {Z mv av Lv jv x ell dm pt ps hs cc : ι → ℕ} {rT offT ooT ppT spT dpT ddT fcT flT : ι → Tape ℕ}
  (K : KD b S Z mv av Lv jv x ell dm pt ps hs cc rT offT ooT ppT spT dpT ddT fcT flT)
include K

theorem KD.rZ (i : ι) (p : ℕ) : lk (rT i) p ≤ Z i := by have := K.orZ i p; omega

theorem KD.er : Ev b S fun i p => lk (rT i) p :=
  ev_look K.B K.dr fun i p => (K.rZ i p).trans Nat.lt_two_pow_self.le

theorem KD.bl : Ev2 b S fun i => colourNat (fun p => lk (rT i) p) (fun p => lk (fcT i) p) (fun p => lk (flT i) p) :=
  ev_colour K.B K.er K.rZ (ev_look K.B K.dfc K.fcB) (ev_look K.B K.dfl K.flB)

theorem KD.vl (cn : ℕ) : Ev b S fun i p =>
    lk (vlTp (Lv i) (dm i) cn (x i) (ell i) (cc i) (rT i) (offT i) (ddT i) (fcT i) (flT i)) p :=
  ev_look K.B (vlTp_dry K.B K.gL K.LZ K.gdm (Grain.wc cn) K.gx K.gell K.gcc K.ellZ K.dr K.doff K.ddd K.dfc
    K.dfl K.orZ K.ddB K.fcB K.flB) fun i p => by
    unfold vlTp lk; rw [Tape.look_tab]; split_ifs
    · exact letN_le_pow _ _ _ _ _ _ _ _ _ _ _ (K.rZ i p)
    · exact Nat.zero_le _

/-- The route context of the plain kind. -/
theorem KD.rcP (cn : ℕ) : RC b S Z mv av Lv (fun _ => 0) jv dm pt (fun _ => 0) (fun i p => lk (rT i) p)
    (fun i p => lk (ooT i) p)
    (fun i p => lk (vlTp (Lv i) (dm i) cn (x i) (ell i) (cc i) (rT i) (offT i) (ddT i) (fcT i) (flT i)) p)
    (fun i p => lk (ppT i) p)
    (fun i => colourNat (fun p => lk (rT i) p) (fun p => lk (fcT i) p) (fun p => lk (flT i) p)) :=
  ⟨K.B, K.gm, K.ga, K.gL, Grain.wc 0, K.gj, K.gdm, K.gpt, Grain.wc 0, K.maZ, K.LZ, K.LL, K.dmL, K.er, K.rZ,
    ev_look K.B K.doo K.ooB, K.vl cn, K.bl, ev_look K.B K.dpp K.ppB⟩

/-- The route context of the pivot kind (order `pos`). -/
theorem KD.rcK (cn : ℕ) {posT : ι → Tape ℕ} (hpos : b.Dry S (a w) posT) (hposB : ∀ i p, lk (posT i) p ≤ 2 ^ Z i) :
    RC b S Z mv av Lv (fun _ => 0) jv dm pt ps (fun i p => lk (rT i) p)
    (fun i p => lk (ooT i) p)
    (fun i p => lk (vlTp (Lv i) (dm i) cn (x i) (ell i) (cc i) (rT i) (offT i) (ddT i) (fcT i) (flT i)) p)
    (fun i p => lk (posT i) p)
    (fun i => colourNat (fun p => lk (rT i) p) (fun p => lk (fcT i) p) (fun p => lk (flT i) p)) :=
  ⟨K.B, K.gm, K.ga, K.gL, Grain.wc 0, K.gj, K.gdm, K.gpt, K.gps, K.maZ, K.LZ, K.LL, K.dmL, K.er, K.rZ,
    ev_look K.B K.doo K.ooB, K.vl cn, K.bl, ev_look K.B hpos hposB⟩

end Key

/-! ## Column tables -/

section Tabs
variable {Z mv av Lv p0 jv dm pt ps : ι → ℕ} {rr oo vl pos : ι → ℕ → ℕ} {bl : ι → ℕ → ℕ → ℕ}
  (H : RC b S Z mv av Lv p0 jv dm pt ps rr oo vl pos bl)
include H

theorem RC.tab {F : ι → ℕ → ℕ × ℕ}
    (hF : ∀ (H' : RC (b.scan fun i => 2 ^ (2 * (mv i + av i))) (fun d => S d.i) (fun d => Z d.i)
        (fun d => mv d.i) (fun d => av d.i) (fun d => Lv d.i) (fun d => p0 d.i) (fun d => jv d.i)
        (fun d => dm d.i) (fun d => pt d.i) (fun d => ps d.i) (fun d => rr d.i) (fun d => oo d.i)
        (fun d => vl d.i) (fun d => pos d.i) (fun d => bl d.i)),
      (b.scan fun i => 2 ^ (2 * (mv i + av i))).Dry (fun d => S d.i) Cell fun d => F d.i d.j) :
    b.Dry S (a Cell) fun i => Tape.tab (2 ^ (2 * (mv i + av i))) (F i) := by
  have hn := (Grain.wc (b := b) (S := S) 2).mul (H.gm.add H.ga)
  have hN := Grain.twoPow hn (H.B.lin H.maZ) (H.B.pw H.maZ)
  exact arrayG (t := Cell) hN (H.B.s.mono fun i => Nat.pow_le_pow_right (by norm_num) (H.maZ i)) F
    (hF (H.up (Instant.scan b _)))

theorem tabSrc_dry : b.Dry S (a Cell) fun i => Tape.tab (2 ^ (2 * (mv i + av i))) fun w =>
    (routeSrcNat (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i)
      (srcKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) (dm i) (pt i) (ps i))
      (srcKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) (dm i) (pt i) (ps i)) w,
     routeSignNat (mv i) (av i) (jv i)
      (srcSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) (dm i) (pt i))
      (srcSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) (dm i) (pt i)) w) :=
  H.tab fun H' => by
    have hw := chopG (S := S) ((Grain.twoPow ((Grain.wc (b := b) (S := S) 2).mul (H.gm.add H.ga))
      (H.B.lin H.maZ) (H.B.pw H.maZ)))
    have hwn : ∀ d : During fun i => 2 ^ (2 * (mv i + av i)), d.j < 2 ^ (2 * (mv d.i + av d.i)) := fun d => d.hj
    exact Dry.pair
      (G_routeSrc H' hw hwn _ _ (ev_srcKap H' (H'.zw hw hwn) fun _ _ => wbit_le _ _)
        (ev_srcKap H' (H'.zw2 hw hwn) fun _ _ => wbit_le _ _)
        (fun _ _ _ _ => kap_le _ _ _ _ _ _ _ _ _ _ _ _) (fun _ _ _ _ => kap_le _ _ _ _ _ _ _ _ _ _ _ _)).dry
      (G_routeSign H' hw hwn _ _ (G_srcSig H' (H'.zw hw hwn) fun _ _ => wbit_le _ _)
        (G_srcSig H' (H'.zw2 hw hwn) fun _ _ => wbit_le _ _)).dry

theorem tabDst_dry : b.Dry S (a Cell) fun i => Tape.tab (2 ^ (2 * (mv i + av i))) fun w =>
    (routeDstNat (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i)
      (dstKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) (dm i) (pt i))
      (dstKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) (dm i) (pt i)) w,
     routeSignNat (mv i) (av i) (jv i)
      (dstSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) (dm i) (pt i))
      (dstSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) (dm i) (pt i)) w) :=
  H.tab fun H' => by
    have hw := chopG (S := S) ((Grain.twoPow ((Grain.wc (b := b) (S := S) 2).mul (H.gm.add H.ga))
      (H.B.lin H.maZ) (H.B.pw H.maZ)))
    have hwn : ∀ d : During fun i => 2 ^ (2 * (mv i + av i)), d.j < 2 ^ (2 * (mv d.i + av d.i)) := fun d => d.hj
    exact Dry.pair
      (G_routeDst H' hw hwn _ _ (ev_dstKap H' (H'.zw hw hwn) fun _ _ => wbit_le _ _)
        (ev_dstKap H' (H'.zw2 hw hwn) fun _ _ => wbit_le _ _)
        (fun _ _ _ _ => kap_le _ _ _ _ _ _ _ _ _ _ _ _) (fun _ _ _ _ => kap_le _ _ _ _ _ _ _ _ _ _ _ _)).dry
      (G_routeSign H' hw hwn _ _ (G_dstSig H' (H'.zw hw hwn) fun _ _ => wbit_le _ _)
        (G_dstSig H' (H'.zw2 hw hwn) fun _ _ => wbit_le _ _)).dry

theorem tabPlainSrc_dry : b.Dry S (a Cell) fun i => Tape.tab (2 ^ (2 * (mv i + av i))) fun w =>
    (routeSrcNat (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i)
      (plainKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) true (ps i))
      (plainKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) true (ps i)) w,
     routeSignNat (mv i) (av i) (jv i)
      (plainSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) true)
      (plainSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) true) w) :=
  H.tab fun H' => by
    have hw := chopG (S := S) ((Grain.twoPow ((Grain.wc (b := b) (S := S) 2).mul (H.gm.add H.ga))
      (H.B.lin H.maZ) (H.B.pw H.maZ)))
    have hwn : ∀ d : During fun i => 2 ^ (2 * (mv i + av i)), d.j < 2 ^ (2 * (mv d.i + av d.i)) := fun d => d.hj
    exact Dry.pair
      (G_routeSrc H' hw hwn _ _ (ev_plainKap H' true (H'.zw hw hwn) fun _ _ => wbit_le _ _)
        (ev_plainKap H' true (H'.zw2 hw hwn) fun _ _ => wbit_le _ _)
        (fun _ _ _ _ => kap_le _ _ _ _ _ _ _ _ _ _ _ _) (fun _ _ _ _ => kap_le _ _ _ _ _ _ _ _ _ _ _ _)).dry
      (G_routeSign H' hw hwn _ _ (G_plainSig H' true (H'.zw hw hwn) fun _ _ => wbit_le _ _)
        (G_plainSig H' true (H'.zw2 hw hwn) fun _ _ => wbit_le _ _)).dry

theorem tabPlainDst_dry : b.Dry S (a Cell) fun i => Tape.tab (2 ^ (2 * (mv i + av i))) fun w =>
    (routeDstNat (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i)
      (plainKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) false (ps i))
      (plainKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) false (ps i)) w,
     routeSignNat (mv i) (av i) (jv i)
      (plainSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) false)
      (plainSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i) false) w) :=
  H.tab fun H' => by
    have hw := chopG (S := S) ((Grain.twoPow ((Grain.wc (b := b) (S := S) 2).mul (H.gm.add H.ga))
      (H.B.lin H.maZ) (H.B.pw H.maZ)))
    have hwn : ∀ d : During fun i => 2 ^ (2 * (mv i + av i)), d.j < 2 ^ (2 * (mv d.i + av d.i)) := fun d => d.hj
    exact Dry.pair
      (G_routeDst H' hw hwn _ _ (ev_plainKap H' false (H'.zw hw hwn) fun _ _ => wbit_le _ _)
        (ev_plainKap H' false (H'.zw2 hw hwn) fun _ _ => wbit_le _ _)
        (fun _ _ _ _ => kap_le _ _ _ _ _ _ _ _ _ _ _ _) (fun _ _ _ _ => kap_le _ _ _ _ _ _ _ _ _ _ _ _)).dry
      (G_routeSign H' hw hwn _ _ (G_plainSig H' false (H'.zw hw hwn) fun _ _ => wbit_le _ _)
        (G_plainSig H' false (H'.zw2 hw hwn) fun _ _ => wbit_le _ _)).dry

end Tabs

/-! ## The route tables of one chart -/

section Key2
variable {Z mv av Lv jv x ell dm pt ps hs cc : ι → ℕ} {rT offT ooT ppT spT dpT ddT fcT flT : ι → Tape ℕ}
  (K : KD b S Z mv av Lv jv x ell dm pt ps hs cc rT offT ooT ppT spT dpT ddT fcT flT)
include K

theorem RSp_dry : b.Dry S (a Cell) fun i => RSp (mv i) (av i) (Lv i) (jv i) (x i) (ell i) (dm i) (pt i)
    (ps i) (hs i) (cc i) (rT i) (offT i) (ooT i) (ppT i) (spT i) (ddT i) (fcT i) (flT i) :=
  Dry.congr (Dry.branch K.ghs.dry (tabPlainSrc_dry (K.rcP 0)) (tabSrc_dry (K.rcK 0 K.dsp K.spB)))
    fun _ => rfl

theorem RDp_dry : b.Dry S (a Cell) fun i => RDp (mv i) (av i) (Lv i) (jv i) (x i) (ell i) (dm i) (pt i)
    (hs i) (cc i) (rT i) (offT i) (ooT i) (ppT i) (dpT i) (ddT i) (fcT i) (flT i) :=
  Dry.congr (Dry.branch K.ghs.dry (tabPlainDst_dry (K.rcP 1)) (tabDst_dry (K.rcK 1 K.ddp K.dpB)))
    fun _ => rfl

end Key2

/-! ## Lifting a table -/

theorem lift_dry {T : ι → Tape (ℕ × ℕ)} {N fv : ι → ℕ} (hT : b.Dry S (a Cell) T)
    (hl : ∀ i, (T i).len = N i) (hNpos : ∀ i, 0 < N i) (hNs : Small b.size N) (hbd : ∀ i, bounded (T i))
    (hf : b.Nick fv) (hV : Small b.size fun i => N i ^ fv i) :
    ∃ D : ℕ, b.Moves (fun i => N i ^ fv i + fv i + (S i + 2) ^ D) (a Cell) fun i => liftColumns (T i) (fv i) := by
  obtain ⟨D, hD⟩ := hT
  have hC : (b.extend (a Cell) T).Moves (fun _ => 0) (a Cell) T := cherry (t := a Cell) b T
  have hNs' : Small (b.extend (a Cell) T).size fun i => (T i).len := hNs.mono fun i => (hl i).le
  have hlift := PlannerPoC.lift_moves (b.extend (a Cell) T) T fv hC ⟨Moves.len hC hNs', hNs'⟩
    (PlanStageEnds.N_ext hf (a Cell) T) (fun i => by rw [hl]; exact hNpos i) hbd
    (hV.mono fun i => by rw [hl])
  refine ⟨D, Bench.caseM (Moves.weaken hD (Dom.of_le fun i => by omega))
    (Moves.weaken hlift (Dom.of_le fun i => by rw [hl]; omega))⟩

section Key3
variable {Z mv av Lv jv x ell dm pt ps hs cc fv : ι → ℕ} {rT offT ooT ppT spT dpT ddT fcT flT : ι → Tape ℕ}
  (K : KD b S Z mv av Lv jv x ell dm pt ps hs cc rT offT ooT ppT spT dpT ddT fcT flT)
  (hf : b.Nick fv) (hV : Small b.size fun i => (2 ^ (2 * (mv i + av i))) ^ fv i)
include K hf hV

omit hf hV in
theorem KD.nS : Small b.size fun i => 2 ^ (2 * (mv i + av i)) := K.B.pw K.maZ

/-- **One source route chart**: `N^f + f + poly`. -/
theorem route_src_moves : ∃ D : ℕ, b.Moves (fun i => (2 ^ (2 * (mv i + av i))) ^ fv i + fv i + (S i + 2) ^ D)
    (a Cell) fun i => liftColumns (RSp (mv i) (av i) (Lv i) (jv i) (x i) (ell i) (dm i) (pt i)
      (ps i) (hs i) (cc i) (rT i) (offT i) (ooT i) (ppT i) (spT i) (ddT i) (fcT i) (flT i)) (fv i) :=
  lift_dry (RSp_dry K) (fun _ => RSp_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun _ => Nat.two_pow_pos _)
    K.nS (fun _ => RSp_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hf hV

/-- **One destination route chart**: `N^f + f + poly`. -/
theorem route_dst_moves : ∃ D : ℕ, b.Moves (fun i => (2 ^ (2 * (mv i + av i))) ^ fv i + fv i + (S i + 2) ^ D)
    (a Cell) fun i => liftColumns (RDp (mv i) (av i) (Lv i) (jv i) (x i) (ell i) (dm i) (pt i)
      (hs i) (cc i) (rT i) (offT i) (ooT i) (ppT i) (dpT i) (ddT i) (fcT i) (flT i)) (fv i) :=
  lift_dry (RDp_dry K) (fun _ => RDp_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun _ => Nat.two_pow_pos _)
    K.nS (fun _ => RDp_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hf hV

end Key3

end
end Multiscale.PlanStageRoutes


