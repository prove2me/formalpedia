-- Prove2me | Definitions.hex_d0.hex_68.Def_DSubmissionMultiscalePlanStageRoutesTab
-- name    : DSubmissionMultiscalePlanStageRoutesTab
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:03:17.489239+00:00
-- url     : https://prove2.me/theorems/d06822fb-6d40-5d45-b2bf-c26c8197967f
-- title:
--   D module Submission.Multiscale.PlanStageRoutesTab
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_65.hex_03.Def_DSubmissionMultiscalePlanStageRoutesEv
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_2d.hex_11.Def_DSubmissionMultiscalePlanStageEndsRAM
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # B2 helper: `Dry` derivations of the route column tables

On any bench carrying the route context `RC` (parameters `m, a, L, p₀, j`, key data `dm, pt, ps`,
evaluable letter widths `rr`, out offsets `oo`, letter codes `vl`, blue bits `bl` and an order
`pos`): the route vectors and signs of the four kinds of halves (`ev_srcKap`, `ev_dstKap`,
`ev_plainKap`, `G_*Sig`), the route column words (`G_routeSrc`, `G_routeDst`, `G_routeSign`) and
the four column tables (`tabSrc_dry`, `tabDst_dry`, `tabPlain_dry`). Also the letter tape of a coset
label (`vlT_dry`). -/

namespace Multiscale.PlanStageRoutes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.ChartDigits
open Multiscale.PlanCanParams (grain_sub grain_lift sumG)
open Multiscale.PlanStageEnds (Bd G_eq G_ite G_wbit G_mod2 lk)
noncomputable section

variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}

/-! ## Bounds of the small tables -/

theorem gSrc_le (dm pt P : ℕ) : gSrc dm pt P ≤ 1 := by unfold gSrc; split_ifs <;> omega
theorem hSrc_le (pt P : ℕ) : hSrc pt P ≤ 1 := by unfold hSrc; split_ifs <;> omega
theorem gDst_le (L dm pt P : ℕ) : gDst L dm pt P ≤ 1 := by
  unfold gDst; split_ifs
  · have := Nat.mod_lt (cardIN L dm) (show 2 > 0 by norm_num); omega
  · exact le_rfl
theorem hDst_le (dm pt P : ℕ) : hDst dm pt P ≤ 1 := by
  unfold hDst; have := Nat.mod_lt ((if P = pt then 1 else 0) + wbit dm P) (show 2 > 0 by norm_num); omega
theorem inTab_le (L : ℕ) (fin pos : ℕ → ℕ) (h : ∀ P, fin P ≤ 1) (k : ℕ) : inTab L fin pos k ≤ 1 := by
  unfold inTab; split_ifs
  · exact h _
  · omega
theorem pkSrc_le (L p0 : ℕ) (rr oo vl : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (k : ℕ) :
    pkSrc L p0 rr oo vl bl k ≤ 1 := by unfold pkSrc; split_ifs <;> omega
theorem pkDst_le (L p0 dm : ℕ) (rr oo vl : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (k : ℕ) :
    pkDst L p0 dm rr oo vl bl k ≤ 1 := by unfold pkDst; split_ifs <;> omega
theorem pkPlainSrc_le (L p0 : ℕ) (rr oo vl : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (k : ℕ) :
    pkPlainSrc L p0 rr oo vl bl k ≤ 1 := by unfold pkPlainSrc; split_ifs <;> omega
theorem pkPlainDst_le (L p0 : ℕ) (rr oo vl : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (k : ℕ) :
    pkPlainDst L p0 rr oo vl bl k ≤ 1 := by unfold pkPlainDst; split_ifs <;> omega

theorem kapK_lt (m a j : ℕ) (pk g h : ℕ → ℕ) (gs : ℕ) (isStar tinv : ℕ → ℕ → ℕ) (z : ℕ → ℕ) (P l : ℕ) :
    kapK m a j pk g h gs isStar tinv z P l < 2 := by
  unfold kapK; split_ifs <;> exact Nat.mod_lt _ (by norm_num)

theorem sigK_lt (m a j : ℕ) (pk g z : ℕ → ℕ) : sigK m a j pk g z < 2 := Nat.mod_lt _ (by norm_num)

theorem encBitK_le (m L p0 j : ℕ) (rr oo zs : ℕ → ℕ) (K : ℕ → ℕ → ℕ) (hz : ∀ c, zs c ≤ 1)
    (hK : ∀ P l, K P l ≤ 1) (c : ℕ) : encBitK m L p0 j rr oo zs K c ≤ 1 := by
  unfold encBitK; split_ifs
  · exact hK _ _
  · exact hz _
  · exact hK _ _

theorem wbit_le (x q : ℕ) : wbit x q ≤ 1 := Nat.lt_succ_iff.1 (wbit_lt x q)

theorem sum_le_card (n : ℕ) (g : ℕ → ℕ) (hg : ∀ k, g k ≤ 1) : ∑ k ∈ range n, g k ≤ n :=
  PlanStageSpectra.sum_bits_le n g hg

/-! ## The route context -/

/-- Everything the route column tables of one half kind read. -/
structure RC (b : Bench false ι) (S Z mv av Lv p0 jv dm pt ps : ι → ℕ) (rr oo vl pos : ι → ℕ → ℕ)
    (bl : ι → ℕ → ℕ → ℕ) : Prop where
  B : Bd b S Z
  gm : b.Grain S mv
  ga : b.Grain S av
  gL : b.Grain S Lv
  gp0 : b.Grain S p0
  gj : b.Grain S jv
  gdm : b.Grain S dm
  gpt : b.Grain S pt
  gps : b.Grain S ps
  maZ : ∀ i, 2 * (mv i + av i) ≤ Z i
  LZ : ∀ i, Lv i ≤ Z i
  LL : ∀ i, Lv i * Lv i ≤ 2 ^ Z i
  dmL : ∀ i, dm i < 2 ^ Lv i
  err : Ev b S rr
  rrZ : ∀ i p, rr i p ≤ Z i
  eoo : Ev b S oo
  evl : Ev b S vl
  ebl : Ev2 b S bl
  epos : Ev b S pos

section Ctx
variable {Z mv av Lv p0 jv dm pt ps : ι → ℕ} {rr oo vl pos : ι → ℕ → ℕ} {bl : ι → ℕ → ℕ → ℕ}
  (H : RC b S Z mv av Lv p0 jv dm pt ps rr oo vl pos bl)
include H

theorem RC.up {κ : Type} {c : Bench false κ} {φ : κ → ι} (hc : c.Instant b φ) :
    RC c (fun d => S (φ d)) (fun d => Z (φ d)) (fun d => mv (φ d)) (fun d => av (φ d))
      (fun d => Lv (φ d)) (fun d => p0 (φ d)) (fun d => jv (φ d)) (fun d => dm (φ d))
      (fun d => pt (φ d)) (fun d => ps (φ d)) (fun d => rr (φ d)) (fun d => oo (φ d))
      (fun d => vl (φ d)) (fun d => pos (φ d)) (fun d => bl (φ d)) :=
  ⟨bd_tr H.B hc, H.gm.transfer hc, H.ga.transfer hc, H.gL.transfer hc, H.gp0.transfer hc,
    H.gj.transfer hc, H.gdm.transfer hc, H.gpt.transfer hc, H.gps.transfer hc, fun _ => H.maZ _,
    fun _ => H.LZ _, fun _ => H.LL _, fun _ => H.dmL _, H.err.up hc, fun _ _ => H.rrZ _ _,
    H.eoo.up hc, H.evl.up hc, H.ebl.up hc, H.epos.up hc⟩

theorem RC.aZ (i : ι) : av i ≤ Z i := by have := H.maZ i; omega
theorem RC.mZ (i : ι) : mv i ≤ Z i := by have := H.maZ i; omega

theorem RC.wb : Ev b S fun i q => wbit (dm i) q := ev_wbit H.B H.gL H.LZ H.gdm H.dmL

theorem RC.card : b.Grain S fun i => cardIN (Lv i) (dm i) := G_cardIN H.B H.gL H.LZ H.gdm

/-! ## Route vectors and signs -/

theorem ev_kap {pk g h : ι → ℕ → ℕ} {gs : ι → ℕ} {isStar tinv : ι → ℕ → ℕ → ℕ} {z : ι → ℕ → ℕ}
    (hpk : Ev b S pk) (hg : Ev b S g) (hh : Ev b S h) (hhb : ∀ i P, h i P ≤ 1) (hgs : b.Grain S gs)
    (hst : Ev2 b S isStar) (htv : Ev2 b S tinv) (hz : Ev b S z) (hzb : ∀ i c, z i c ≤ 1) :
    Ev2 b S fun i => kapK (mv i) (av i) (jv i) (pk i) (g i) (h i) (gs i) (isStar i) (tinv i) (z i) := by
  intro κ c φ hc P l hP hl
  have H' := H.up hc
  have hzj := hz.at hc H'.gj
  -- the star sum
  have hs1 := inst_scan hc fun d => av (φ d)
  have hk := chopG (S := fun d => S (φ d)) H'.ga
  have hterm := ((grain_sub (Grain.wc 1) (hpk.at hs1 hk)).mul
    (hz.at hs1 ((grain_lift H'.gm).add hk))).mul (hh.at hs1 hk)
  have hsum := sumG H'.ga (H'.B.lin H'.aZ)
    (fun d k => (1 - pk (φ d) k) * z (φ d) (mv (φ d) + k) * h (φ d) k) hterm.dry
    (H'.B.w.mono fun d => (sum_le_card _ _ fun k => by
      have := hzb (φ d) (mv (φ d) + k); have := hhb (φ d) k
      have : 1 - pk (φ d) k ≤ 1 := Nat.sub_le _ _
      calc (1 - pk (φ d) k) * z (φ d) (mv (φ d) + k) * h (φ d) k ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := rfl).trans ((H'.aZ d).trans Nat.lt_two_pow_self.le))
  have hstar := G_mod2 ((hzj.mul (hgs.transfer hc)).add hsum)
  -- the other symbols
  have ht := htv.at hc hP hl
  have hother := G_mod2 ((hz.at hc (H'.gm.add ht)).add
    (((grain_sub (Grain.wc 1) (hpk.at hc ht)).mul hzj).mul (hg.at hc ht)))
  have hc1 := hst.at hc hP hl
  exact (G_ite (grain_sub hc1 (Grain.wc 1)) (G_ite (grain_sub (Grain.wc 1) hc1) hstar hother) hother).congr
    fun d => by
    unfold kapK
    by_cases h1 : isStar (φ d) (P d) (l d) = 1
    · simp [h1]
    · by_cases h2 : isStar (φ d) (P d) (l d) = 0
      · simp [h1, h2]
      · have h3 : ¬ isStar (φ d) (P d) (l d) - 1 = 0 := by omega
        simp [h1, h3]

theorem G_sig {pk g : ι → ℕ → ℕ} {z : ι → ℕ → ℕ} (hpk : Ev b S pk) (hpkb : ∀ i k, pk i k ≤ 1)
    (hg : Ev b S g) (hgb : ∀ i k, g i k ≤ 1) (hz : Ev b S z) (hzb : ∀ i c, z i c ≤ 1) :
    b.Grain S fun i => sigK (mv i) (av i) (jv i) (pk i) (g i) (z i) := by
  have hs1 := Instant.scan b av
  have hk := chopG (S := S) H.ga
  have hterm := (((hpk.at hs1 hk).mul (hz.at hs1 ((grain_lift H.gm).add hk))).mul
    (hz.at hs1 (grain_lift H.gj))).mul (hg.at hs1 hk)
  exact G_mod2 (sumG H.ga (H.B.lin H.aZ)
    (fun i k => pk i k * z i (mv i + k) * z i (jv i) * g i k) hterm.dry
    (H.B.w.mono fun i => (sum_le_card _ _ fun k => by
      have := hpkb i k; have := hzb i (mv i + k); have := hzb i (jv i); have := hgb i k
      calc pk i k * z i (mv i + k) * z i (jv i) * g i k ≤ 1 * 1 * 1 * 1 := by gcongr
        _ = 1 := rfl).trans ((H.aZ i).trans Nat.lt_two_pow_self.le)))

/-! ## The four kinds -/

theorem ev_isStarPs : Ev2 b S fun i => isStarN (ps i) (vl i) := ev_isStar H.gps H.evl
theorem ev_tinvC : Ev2 b S fun i => tinvN (Lv i) (rr i) (oo i) (vl i) (pos i) :=
  ev_tinv H.B H.gL H.LZ H.LL H.err H.rrZ H.eoo H.evl H.epos

theorem ev_srcKap {z : ι → ℕ → ℕ} (hz : Ev b S z) (hzb : ∀ i c, z i c ≤ 1) :
    Ev2 b S fun i => srcKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i)
      (dm i) (pt i) (ps i) (z i) :=
  ev_kap H (ev_pkSrc H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo H.evl H.ebl)
    (ev_inTab H.gL (ev_gSrc H.wb H.gpt) H.epos) (ev_inTab H.gL (ev_hSrc H.gpt) H.epos)
    (fun _ _ => inTab_le _ _ _ (hSrc_le _) _) ((ev_gSrc H.wb H.gpt).app H.gps) (ev_isStar H.gps H.evl)
    (ev_tinvC H) hz hzb

theorem G_srcSig {z : ι → ℕ → ℕ} (hz : Ev b S z) (hzb : ∀ i c, z i c ≤ 1) :
    b.Grain S fun i => srcSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i)
      (dm i) (pt i) (z i) :=
  G_sig H (ev_pkSrc H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo H.evl H.ebl) (fun _ _ => pkSrc_le _ _ _ _ _ _ _)
    (ev_inTab H.gL (ev_gSrc H.wb H.gpt) H.epos) (fun _ _ => inTab_le _ _ _ (gSrc_le _ _) _) hz hzb

theorem ev_dstKap {z : ι → ℕ → ℕ} (hz : Ev b S z) (hzb : ∀ i c, z i c ≤ 1) :
    Ev2 b S fun i => dstKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i)
      (dm i) (pt i) (z i) :=
  ev_kap H (ev_pkDst H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo H.evl H.ebl H.card)
    (ev_inTab H.gL (ev_gDst H.gpt H.card) H.epos) (ev_inTab H.gL (ev_hDst H.wb H.gpt) H.epos)
    (fun _ _ => inTab_le _ _ _ (hDst_le _ _) _) ((ev_gDst H.gpt H.card).app H.gpt) (ev_isStar H.gpt H.evl)
    (ev_tinvC H) hz hzb

theorem G_dstSig {z : ι → ℕ → ℕ} (hz : Ev b S z) (hzb : ∀ i c, z i c ≤ 1) :
    b.Grain S fun i => dstSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i)
      (dm i) (pt i) (z i) :=
  G_sig H (ev_pkDst H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo H.evl H.ebl H.card)
    (fun _ _ => pkDst_le _ _ _ _ _ _ _ _)
    (ev_inTab H.gL (ev_gDst H.gpt H.card) H.epos) (fun _ _ => inTab_le _ _ _ (gDst_le _ _ _) _) hz hzb

omit H in
theorem ev_one : Ev b S fun _ _ => 1 := ev_const (Grain.wc 1)

theorem ev_plainKap (isSrc : Bool) {z : ι → ℕ → ℕ} (hz : Ev b S z) (hzb : ∀ i c, z i c ≤ 1) :
    Ev2 b S fun i => plainKap (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i)
      isSrc (ps i) (z i) := by
  cases isSrc
  · exact ev_kap H (ev_pkPlainDst H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo H.evl H.ebl)
      (ev_inTab H.gL (ev_one (b := b) (S := S)) H.epos) (ev_inTab H.gL (ev_one (b := b) (S := S)) H.epos)
      (fun _ _ => inTab_le _ _ _ (fun _ => le_rfl) _) (Grain.wc 1) (ev_isStar H.gps H.evl) (ev_tinvC H) hz hzb
  · exact ev_kap H (ev_pkPlainSrc H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo H.evl H.ebl)
      (ev_inTab H.gL (ev_one (b := b) (S := S)) H.epos) (ev_inTab H.gL (ev_one (b := b) (S := S)) H.epos)
      (fun _ _ => inTab_le _ _ _ (fun _ => le_rfl) _) (Grain.wc 1) (ev_isStar H.gps H.evl) (ev_tinvC H) hz hzb

theorem G_plainSig (isSrc : Bool) {z : ι → ℕ → ℕ} (hz : Ev b S z) (hzb : ∀ i c, z i c ≤ 1) :
    b.Grain S fun i => plainSig (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (vl i) (pos i) (bl i)
      isSrc (z i) := by
  cases isSrc
  · exact G_sig H (ev_pkPlainDst H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo H.evl H.ebl)
      (fun _ _ => pkPlainDst_le _ _ _ _ _ _ _)
      (ev_inTab H.gL (ev_one (b := b) (S := S)) H.epos) (fun _ _ => inTab_le _ _ _ (fun _ => le_rfl) _) hz hzb
  · exact G_sig H (ev_pkPlainSrc H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo H.evl H.ebl)
      (fun _ _ => pkPlainSrc_le _ _ _ _ _ _ _)
      (ev_inTab H.gL (ev_one (b := b) (S := S)) H.epos) (fun _ _ => inTab_le _ _ _ (fun _ => le_rfl) _) hz hzb

/-! ## Column words -/

theorem ev_encBit {zs : ι → ℕ → ℕ} {K : ι → ℕ → ℕ → ℕ} (hzs : Ev b S zs) (hK : Ev2 b S K) :
    Ev b S fun i => encBitK (mv i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (zs i) (K i) := by
  intro κ c φ hc x hx
  have H' := H.up hc
  have hcm := grain_sub hx H'.gm
  have hsp := (ev_symPos H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo).at hc hcm
  have hsl := (ev_symLet H.B H.gL H.LZ H.LL H.gp0 H.err H.rrZ H.eoo).at hc hcm
  have hq := G_ite (grain_sub (Grain.wc 1) (G_eq hx H'.gj)) (hK.at hc H'.gp0 (Grain.wc 0)) (hzs.at hc hx)
  exact (G_ite (grain_sub (Grain.wc 1) (hx.cmp H'.gm)) hq (hK.at hc hsp hsl)).congr fun d => by
    dsimp only [encBitK]
    by_cases h1 : x d < mv (φ d)
    · by_cases h2 : x d = jv (φ d)
      · simp only [if_pos h1, if_pos h2, Nat.sub_self, ↓reduceIte]
      · simp only [if_pos h1, if_neg h2, Nat.sub_zero, one_ne_zero, ↓reduceIte]
    · simp only [if_neg h1, Nat.sub_zero, one_ne_zero, ↓reduceIte]

omit H in
theorem digits_pow_le (n Z : ℕ) (hn : n ≤ Z) (c : ℕ → ℕ) (hc : ∀ q, c q ≤ 1) :
    ∑ q ∈ range n, c q * 2 ^ q ≤ 2 ^ Z :=
  (PlanStageEnds.digits_lt c (fun q => Nat.lt_succ_iff.2 (hc q)) n).le.trans
    (Nat.pow_le_pow_right (by norm_num) hn)

/-- The bits of a column word `w < 2^(2(m+a))`, low and high half. -/
theorem RC.zw {w : ι → ℕ} (hw : b.Grain S w) (hwn : ∀ i, w i < 2 ^ (2 * (mv i + av i))) :
    Ev b S fun i q => wbit (w i) q :=
  ev_wbit H.B ((Grain.wc 2).mul (H.gm.add H.ga)) H.maZ hw hwn

theorem RC.zw2 {w : ι → ℕ} (hw : b.Grain S w) (hwn : ∀ i, w i < 2 ^ (2 * (mv i + av i))) :
    Ev b S fun i q => wbit (w i) (mv i + av i + q) :=
  ev_shift (H.zw hw hwn) (H.gm.add H.ga)

theorem G_routeSrc {w : ι → ℕ} (hw : b.Grain S w) (hwn : ∀ i, w i < 2 ^ (2 * (mv i + av i)))
    (KL KR : ι → (ℕ → ℕ) → ℕ → ℕ → ℕ)
    (hKL : Ev2 b S fun i => KL i (wbit (w i))) (hKR : Ev2 b S fun i => KR i fun q => wbit (w i) (mv i + av i + q))
    (hKLb : ∀ i z P l, KL i z P l ≤ 1) (hKRb : ∀ i z P l, KR i z P l ≤ 1) :
    b.Grain S fun i => routeSrcNat (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (KL i) (KR i) (w i) := by
  have hn := (Grain.wc (b := b) (S := S) 2).mul (H.gm.add H.ga)
  have hs1 := Instant.scan b fun i => 2 * (mv i + av i)
  have H' := H.up hs1
  have hq := chopG (S := S) hn
  have hlo := (ev_encBit H' ((H.zw hw hwn).up hs1) (hKL.up hs1)).app hq
  have hhi := (ev_encBit H' ((H.zw2 hw hwn).up hs1) (hKR.up hs1)).app (grain_sub hq (H'.gm.add H'.ga))
  have hB1 := H.B.up fun i => 2 * (mv i + av i)
  have hqZ : ∀ d : During fun i => 2 * (mv i + av i), d.j ≤ Z d.i := fun d => by
    have := d.hj; have := H.maZ d.i; omega
  have hpow := Grain.twoPow hq (hB1.lin hqZ) (hB1.pw hqZ)
  have hterm := (G_ite (grain_sub (Grain.wc 1) (hq.cmp (H'.gm.add H'.ga))) hlo hhi).mul hpow
  refine (sumG hn (H.B.lin H.maZ) (fun i q => (if (1 - if q < mv i + av i then 1 else 0) = 0 then
      encBitK (mv i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (fun q' => wbit (w i) q') (KL i (wbit (w i))) q
      else encBitK (mv i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (fun q' => wbit (w i) (mv i + av i + q'))
        (KR i fun q' => wbit (w i) (mv i + av i + q')) (q - (mv i + av i))) * 2 ^ q) hterm.dry
    (H.B.w.mono fun i => digits_pow_le _ _ (H.maZ i) _ fun q => ?_)).congr fun i => ?_
  · split_ifs <;> exact encBitK_le _ _ _ _ _ _ _ _ (fun _ => wbit_le _ _)
      (fun _ _ => by first | exact hKLb _ _ _ _ | exact hKRb _ _ _ _) _
  · unfold routeSrcNat
    refine sum_congr rfl fun q _ => ?_
    by_cases h : q < mv i + av i <;> simp [h]

theorem G_routeDst {w : ι → ℕ} (hw : b.Grain S w) (hwn : ∀ i, w i < 2 ^ (2 * (mv i + av i)))
    (KL KR : ι → (ℕ → ℕ) → ℕ → ℕ → ℕ)
    (hKL : Ev2 b S fun i => KL i (wbit (w i))) (hKR : Ev2 b S fun i => KR i fun q => wbit (w i) (mv i + av i + q))
    (hKLb : ∀ i z P l, KL i z P l ≤ 1) (hKRb : ∀ i z P l, KR i z P l ≤ 1) :
    b.Grain S fun i => routeDstNat (mv i) (av i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (KL i) (KR i) (w i) := by
  have hn := (Grain.wc (b := b) (S := S) 2).mul (H.gm.add H.ga)
  have hs1 := Instant.scan b fun i => 2 * (mv i + av i)
  have H' := H.up hs1
  have hq := chopG (S := S) hn
  have hlo := (ev_encBit H' ((H.zw hw hwn).up hs1) (hKR.up hs1)).app hq
  have hhi := (ev_encBit H' ((H.zw2 hw hwn).up hs1) (hKL.up hs1)).app (grain_sub hq (H'.gm.add H'.ga))
  have hB1 := H.B.up fun i => 2 * (mv i + av i)
  have hqZ : ∀ d : During fun i => 2 * (mv i + av i), d.j ≤ Z d.i := fun d => by
    have := d.hj; have := H.maZ d.i; omega
  have hpow := Grain.twoPow hq (hB1.lin hqZ) (hB1.pw hqZ)
  have hterm := (G_ite (grain_sub (Grain.wc 1) (hq.cmp (H'.gm.add H'.ga))) hlo hhi).mul hpow
  refine (sumG hn (H.B.lin H.maZ) (fun i q => (if (1 - if q < mv i + av i then 1 else 0) = 0 then
      encBitK (mv i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (fun q' => wbit (w i) q') (KR i fun q' => wbit (w i) (mv i + av i + q')) q
      else encBitK (mv i) (Lv i) (p0 i) (jv i) (rr i) (oo i) (fun q' => wbit (w i) (mv i + av i + q'))
        (KL i (wbit (w i))) (q - (mv i + av i))) * 2 ^ q) hterm.dry
    (H.B.w.mono fun i => digits_pow_le _ _ (H.maZ i) _ fun q => ?_)).congr fun i => ?_
  · split_ifs <;> exact encBitK_le _ _ _ _ _ _ _ _ (fun _ => wbit_le _ _)
      (fun _ _ => by first | exact hKLb _ _ _ _ | exact hKRb _ _ _ _) _
  · unfold routeDstNat
    refine sum_congr rfl fun q _ => ?_
    by_cases h : q < mv i + av i <;> simp [h]

theorem G_routeSign {w : ι → ℕ} (hw : b.Grain S w) (hwn : ∀ i, w i < 2 ^ (2 * (mv i + av i)))
    (gL gR : ι → (ℕ → ℕ) → ℕ)
    (hgL : b.Grain S fun i => gL i (wbit (w i))) (hgR : b.Grain S fun i => gR i fun q => wbit (w i) (mv i + av i + q)) :
    b.Grain S fun i => routeSignNat (mv i) (av i) (jv i) (gL i) (gR i) (w i) :=
  G_mod2 ((hgL.add hgR).add (((H.zw hw hwn).app H.gj).mul ((H.zw2 hw hwn).app H.gj)))

end Ctx

end
end Multiscale.PlanStageRoutes


