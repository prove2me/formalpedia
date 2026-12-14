-- Prove2me | Definitions.hex_65.hex_03.Def_DSubmissionMultiscalePlanStageRoutesEv
-- name    : DSubmissionMultiscalePlanStageRoutesEv
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:01:11.674666+00:00
-- url     : https://prove2.me/theorems/6503c637-50bf-5512-80c1-c8c652e4bb46
-- title:
--   D module Submission.Multiscale.PlanStageRoutesEv
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_2a.hex_e7.Def_DSubmissionMultiscalePlanStageRoutesMath
import Definitions.hex_2d.hex_11.Def_DSubmissionMultiscalePlanStageEndsRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # B2 helper: evaluable word functions

The route column tables evaluate small functions (`vl`, `bl`, picks, anchor bits, the inverse of
`τ`, the bits `z` of a column word) at computed arguments, inside nested sums. `Ev b S g` says that
the word function `g i : ℕ → ℕ` can be applied to any `Grain` argument on any bench that reads
`b` (`Instant`); `Ev2` is the two-argument version. Every formula of `ChartDigits` used by the route
tables is shown evaluable here (`ev_*`): word bits at any position (`ev_wbit`, via a bit tape),
`xorN`, `colourNat`, `outPos`, `symPos`, `symLet`, `outBlue`, the four pick tables, the anchor and
functional bits of the four kinds, `inTab`, `isStarN`, `posInv` and `tinvN`. -/

namespace Multiscale.PlanStageRoutes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.ChartDigits
open Multiscale.PlanCanParams (grain_sub grain_lift sumG)
open Multiscale.PlanStageEnds (Bd G_eq G_ite G_wbit G_mod2 lk)
noncomputable section

variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}

/-! ## Evaluable functions -/

/-- `g` can be evaluated at any grain argument on any bench reading `b`. -/
def Ev (b : Bench false ι) (S : ι → ℕ) (g : ι → ℕ → ℕ) : Prop :=
  ∀ (κ : Type) (c : Bench false κ) (φ : κ → ι), c.Instant b φ → ∀ x : κ → ℕ,
    c.Grain (fun d => S (φ d)) x → c.Grain (fun d => S (φ d)) fun d => g (φ d) (x d)

/-- Two-argument version. -/
def Ev2 (b : Bench false ι) (S : ι → ℕ) (g : ι → ℕ → ℕ → ℕ) : Prop :=
  ∀ (κ : Type) (c : Bench false κ) (φ : κ → ι), c.Instant b φ → ∀ x y : κ → ℕ,
    c.Grain (fun d => S (φ d)) x → c.Grain (fun d => S (φ d)) y →
      c.Grain (fun d => S (φ d)) fun d => g (φ d) (x d) (y d)

theorem inst_refl (b : Bench false ι) : b.Instant b id := ⟨envNow b, Small.self _⟩

theorem inst_scan {κ : Type} {c : Bench false κ} {φ : κ → ι} (h : c.Instant b φ) (n : κ → ℕ) :
    (c.scan n).Instant b fun d => φ d.i :=
  Instant.next (Instant.scan c n) h

theorem bd_tr {Z : ι → ℕ} (hB : Bd b S Z) {κ : Type} {c : Bench false κ} {φ : κ → ι}
    (h : c.Instant b φ) : Bd c (fun d => S (φ d)) fun d => Z (φ d) :=
  ⟨hB.s.reindex φ, (hB.w.reindex φ).trans h.covers⟩

theorem Ev.app {g : ι → ℕ → ℕ} (h : Ev b S g) {x : ι → ℕ} (hx : b.Grain S x) :
    b.Grain S fun i => g i (x i) := h ι b id (inst_refl b) x hx

theorem Ev2.app {g : ι → ℕ → ℕ → ℕ} (h : Ev2 b S g) {x y : ι → ℕ} (hx : b.Grain S x)
    (hy : b.Grain S y) : b.Grain S fun i => g i (x i) (y i) := h ι b id (inst_refl b) x y hx hy

theorem Ev.up {g : ι → ℕ → ℕ} (h : Ev b S g) {κ : Type} {c : Bench false κ} {φ : κ → ι}
    (hc : c.Instant b φ) : Ev c (fun d => S (φ d)) fun d => g (φ d) :=
  fun κ' c' φ' h' x hx => h κ' c' (fun d => φ (φ' d)) (Instant.next h' hc) x hx

theorem Ev2.up {g : ι → ℕ → ℕ → ℕ} (h : Ev2 b S g) {κ : Type} {c : Bench false κ} {φ : κ → ι}
    (hc : c.Instant b φ) : Ev2 c (fun d => S (φ d)) fun d => g (φ d) :=
  fun κ' c' φ' h' x y hx hy => h κ' c' (fun d => φ (φ' d)) (Instant.next h' hc) x y hx hy

theorem Ev.at {g : ι → ℕ → ℕ} (h : Ev b S g) {κ : Type} {c : Bench false κ} {φ : κ → ι}
    (hc : c.Instant b φ) {x : κ → ℕ} (hx : c.Grain (fun d => S (φ d)) x) :
    c.Grain (fun d => S (φ d)) fun d => g (φ d) (x d) := h κ c φ hc x hx

theorem Ev2.at {g : ι → ℕ → ℕ → ℕ} (h : Ev2 b S g) {κ : Type} {c : Bench false κ} {φ : κ → ι}
    (hc : c.Instant b φ) {x y : κ → ℕ} (hx : c.Grain (fun d => S (φ d)) x)
    (hy : c.Grain (fun d => S (φ d)) y) :
    c.Grain (fun d => S (φ d)) fun d => g (φ d) (x d) (y d) := h κ c φ hc x y hx hy

theorem Ev.congr {g g' : ι → ℕ → ℕ} (h : Ev b S g) (e : ∀ i x, g i x = g' i x) : Ev b S g' :=
  fun κ c φ hc x hx => (h κ c φ hc x hx).congr fun _ => e _ _

theorem Ev2.congr {g g' : ι → ℕ → ℕ → ℕ} (h : Ev2 b S g) (e : ∀ i x y, g i x y = g' i x y) :
    Ev2 b S g' :=
  fun κ c φ hc x y hx hy => (h κ c φ hc x y hx hy).congr fun _ => e _ _ _

/-- A constant function. -/
theorem ev_const {v : ι → ℕ} (hv : b.Grain S v) : Ev b S fun i _ => v i :=
  fun _ _ _ hc _ _ => hv.transfer hc

/-- Shift of the argument. -/
theorem ev_shift {g : ι → ℕ → ℕ} (h : Ev b S g) {o : ι → ℕ} (ho : b.Grain S o) :
    Ev b S fun i x => g i (o i + x) :=
  fun κ c φ hc x hx => h κ c φ hc _ ((ho.transfer hc).add hx)

/-- Entries of a tape. -/
theorem ev_look {Z : ι → ℕ} (hB : Bd b S Z) {T : ι → Tape ℕ} (hT : b.Dry S (a w) T)
    (hle : ∀ i p, lk (T i) p ≤ 2 ^ Z i) : Ev b S fun i p => lk (T i) p :=
  fun _ _ _ hc _ hx => ⟨Dry.look (Dry.transfer hT hc) hx.dry, (bd_tr hB hc).w.mono fun d => hle _ _⟩

/-! ## Word bits at any position -/

theorem wbit_ge (x n q : ℕ) (hx : x < 2 ^ n) (hq : n ≤ q) : wbit x q = 0 :=
  PlanStageEnds.wbit_of_lt x q (hx.trans_le (Nat.pow_le_pow_right (by norm_num) hq))

/-- The bit tape of a word below `2^n`. -/
def bitT (n x : ℕ) : Tape ℕ := Tape.tab n fun q => wbit x q

theorem bitT_lk (n x q : ℕ) (hx : x < 2 ^ n) : lk (bitT n x) q = wbit x q := by
  unfold lk bitT
  rw [Tape.look_tab]
  split_ifs with h
  · rfl
  · exact (wbit_ge x n q hx (by omega)).symm

section Bits
variable {Z : ι → ℕ} (hB : Bd b S Z)
include hB

theorem bitT_dry {n x : ι → ℕ} (hn : b.Grain S n) (hnZ : ∀ i, n i ≤ Z i) (hx : b.Grain S x) :
    b.Dry S (a w) fun i => bitT (n i) (x i) :=
  Dry.congr (arrayG hn (hB.lin hnZ) (fun i q => wbit (x i) q)
    (G_wbit (hB.up n) (grain_lift hx) (chopG hn) fun d => by have := d.hj; have := hnZ d.i; omega).dry)
    fun _ => rfl

/-- **Bits of a word below `2^n` at any position.** -/
theorem ev_wbit {n x : ι → ℕ} (hn : b.Grain S n) (hnZ : ∀ i, n i ≤ Z i) (hx : b.Grain S x)
    (hxn : ∀ i, x i < 2 ^ n i) : Ev b S fun i q => wbit (x i) q :=
  (ev_look hB (bitT_dry hB hn hnZ hx) fun i q => by
    rw [bitT_lk _ _ _ (hxn i)]; exact (Nat.lt_succ_iff.1 (wbit_lt _ _)).trans Nat.one_le_two_pow).congr
    fun i q => bitT_lk _ _ _ (hxn i)

/-! ## Bit sums -/

omit hB in
theorem xor_lt (r x y : ℕ) : xorN r x y < 2 ^ r :=
  PlanStageEnds.digits_lt _ (fun _ => Nat.mod_lt _ (by norm_num)) r

/-- `xorN r x y` for `r ≤ Z`. -/
theorem G_xor {r x y : ι → ℕ} (hr : b.Grain S r) (hrZ : ∀ i, r i ≤ Z i) (hx : b.Grain S x)
    (hy : b.Grain S y) : b.Grain S fun i => xorN (r i) (x i) (y i) := by
  have hB1 := hB.up r
  have hj := chopG (S := S) hr
  have hjZ : ∀ d : During r, d.j ≤ Z d.i := fun d => by have := d.hj; have := hrZ d.i; omega
  have hbit := G_mod2 ((G_wbit hB1 (grain_lift hx) hj hjZ).add (G_wbit hB1 (grain_lift hy) hj hjZ))
  have hpow := Grain.twoPow hj (hB1.lin hjZ) (hB1.pw hjZ)
  exact sumG hr (hB.lin hrZ) (fun i q => ((wbit (x i) q + wbit (y i) q) % 2) * 2 ^ q) (hbit.mul hpow).dry
    (hB.w.mono fun i => (xor_lt _ _ _).le.trans (Nat.pow_le_pow_right (by norm_num) (hrZ i)))

/-- `colourNat rr fc fl P l`, with letter widths `rr ≤ Z`. -/
theorem ev_colour {rr fc fl : ι → ℕ → ℕ} (hrr : Ev b S rr) (hrrZ : ∀ i p, rr i p ≤ Z i)
    (hfc : Ev b S fc) (hfl : Ev b S fl) :
    Ev2 b S fun i => colourNat (rr i) (fc i) (fl i) := by
  intro κ c φ hc P l hP hl
  have hBc := bd_tr hB hc
  have hr := hrr.at hc hP
  have hrZ : ∀ d, rr (φ d) (P d) ≤ Z (φ d) := fun d => hrrZ _ _
  have hB1 := hBc.up fun d => rr (φ d) (P d)
  have hj := chopG (S := fun d => S (φ d)) hr
  have hjZ : ∀ d : During (fun d => rr (φ d) (P d)), d.j ≤ Z (φ d.i) := fun d => by
    have := d.hj; have := hrZ d.i; omega
  have hbit := (G_wbit hB1 (grain_lift (hfc.at hc hP)) hj hjZ).mul (G_wbit hB1 (grain_lift hl) hj hjZ)
  have hs := sumG hr (hBc.lin hrZ) (fun d q => wbit (fc (φ d) (P d)) q * wbit (l d) q) hbit.dry
    (hBc.w.mono fun d => (PlanStageSpectra.sum_bits_le _ _ fun q => by
      have := wbit_lt (fc (φ d) (P d)) q; have := wbit_lt (l d) q; nlinarith).trans
      ((hrZ d).trans Nat.lt_two_pow_self.le))
  exact G_mod2 (hs.add (hfl.at hc hP))

/-! ## Symbols of the axes -/

/-- `outPos L rr oo i'`. -/
theorem ev_outPos {Lv : ι → ℕ} (hL : b.Grain S Lv) (hLZ : ∀ i, Lv i ≤ Z i)
    (hLL : ∀ i, Lv i * Lv i ≤ 2 ^ Z i) {rr oo : ι → ℕ → ℕ} (hrr : Ev b S rr)
    (hrrZ : ∀ i p, rr i p ≤ Z i) (hoo : Ev b S oo) :
    Ev b S fun i => outPos (Lv i) (rr i) (oo i) := by
  intro κ c φ hc x hx
  have hBc := bd_tr hB hc
  have hLc := hL.transfer hc
  have hB1 := hBc.up fun d => Lv (φ d)
  have hp := chopG (S := fun d => S (φ d)) hLc
  have hs1 := inst_scan hc fun d => Lv (φ d)
  have hr := hrr.at hs1 hp
  have hrZ : ∀ d : During (fun d => Lv (φ d)), rr (φ d.i) d.j ≤ Z (φ d.i) := fun d => hrrZ _ _
  have ho := hoo.at hs1 hp
  have hpw := Grain.twoPow hr (hB1.lin hrZ) (hB1.pw hrZ)
  have hx1 := grain_lift (n := fun d => Lv (φ d)) hx
  have hcond := (grain_sub (Grain.wc 1) (hx1.cmp ho)).mul (hx1.cmp (ho.add (grain_sub hpw (Grain.wc 1))))
  have hterm := hcond.mul hp
  refine (sumG hLc (hBc.lin fun d => hLZ _)
    (fun d p => (1 - (if x d < oo (φ d) p then 1 else 0)) *
      (if x d < oo (φ d) p + (2 ^ rr (φ d) p - 1) then 1 else 0) * p) hterm.dry
    (hBc.w.mono fun d => ?_)).congr fun d => ?_
  · calc ∑ p ∈ range (Lv (φ d)), (1 - (if x d < oo (φ d) p then 1 else 0)) *
          (if x d < oo (φ d) p + (2 ^ rr (φ d) p - 1) then 1 else 0) * p
        ≤ ∑ _p ∈ range (Lv (φ d)), Lv (φ d) := sum_le_sum fun p hp' => by
          have := mem_range.1 hp'
          split_ifs <;> simp <;> omega
      _ = Lv (φ d) * Lv (φ d) := by simp
      _ ≤ 2 ^ Z (φ d) := hLL _
  · unfold outPos
    refine sum_congr rfl fun p _ => ?_
    by_cases h1 : x d < oo (φ d) p <;> by_cases h2 : x d < oo (φ d) p + (2 ^ rr (φ d) p - 1) <;>
      simp [h1, h2] <;> omega

omit hB in
theorem G_posK {p0 i : ι → ℕ} (hp0 : b.Grain S p0) (hi : b.Grain S i) :
    b.Grain S fun d => posK (p0 d) (i d) :=
  (G_ite (grain_sub (Grain.wc 1) (hi.cmp hp0)) hi (hi.add (Grain.wc 1))).congr fun d => by
    unfold posK; split_ifs <;> simp_all

/-- `symPos L p0 rr oo`. -/
theorem ev_symPos {Lv p0 : ι → ℕ} (hL : b.Grain S Lv) (hLZ : ∀ i, Lv i ≤ Z i)
    (hLL : ∀ i, Lv i * Lv i ≤ 2 ^ Z i) (hp0 : b.Grain S p0) {rr oo : ι → ℕ → ℕ} (hrr : Ev b S rr)
    (hrrZ : ∀ i p, rr i p ≤ Z i) (hoo : Ev b S oo) :
    Ev b S fun i => symPos (Lv i) (p0 i) (rr i) (oo i) := by
  intro κ c φ hc x hx
  have hLc := hL.transfer hc
  have hL1 := grain_sub hLc (Grain.wc 1)
  have hout := (ev_outPos hB hL hLZ hLL hrr hrrZ hoo).at hc (grain_sub hx hL1)
  exact (G_ite (grain_sub (Grain.wc 1) (hx.cmp hL1)) (G_posK (hp0.transfer hc) hx) hout).congr fun d => by
    unfold symPos; split_ifs <;> simp_all

/-- `symLet L p0 rr oo`. -/
theorem ev_symLet {Lv p0 : ι → ℕ} (hL : b.Grain S Lv) (hLZ : ∀ i, Lv i ≤ Z i)
    (hLL : ∀ i, Lv i * Lv i ≤ 2 ^ Z i) (hp0 : b.Grain S p0) {rr oo : ι → ℕ → ℕ} (hrr : Ev b S rr)
    (hrrZ : ∀ i p, rr i p ≤ Z i) (hoo : Ev b S oo) :
    Ev b S fun i => symLet (Lv i) (p0 i) (rr i) (oo i) := by
  intro κ c φ hc x hx
  have hLc := hL.transfer hc
  have hL1 := grain_sub hLc (Grain.wc 1)
  have hsp := (ev_symPos hB hL hLZ hLL hp0 hrr hrrZ hoo).at hc hx
  have hval := (grain_sub (grain_sub hx hL1) (hoo.at hc hsp)).add (Grain.wc 1)
  exact (G_ite (grain_sub (Grain.wc 1) (hx.cmp hL1)) (Grain.wc 0) hval).congr fun d => by
    unfold symLet; split_ifs <;> simp_all

/-! ## Picks -/

section Picks
variable {Lv p0 : ι → ℕ} (hL : b.Grain S Lv) (hLZ : ∀ i, Lv i ≤ Z i)
  (hLL : ∀ i, Lv i * Lv i ≤ 2 ^ Z i) (hp0 : b.Grain S p0) {rr oo vl : ι → ℕ → ℕ} {bl : ι → ℕ → ℕ → ℕ}
  (hrr : Ev b S rr) (hrrZ : ∀ i p, rr i p ≤ Z i) (hoo : Ev b S oo) (hvl : Ev b S vl) (hbl : Ev2 b S bl)
include hL hLZ hLL hp0 hrr hrrZ hoo hvl hbl

/-- `outBlue L p0 rr oo vl bl`. -/
theorem ev_outBlue : Ev b S fun i => outBlue (Lv i) (p0 i) (rr i) (oo i) (vl i) (bl i) := by
  intro κ c φ hc x hx
  have hsp := (ev_symPos hB hL hLZ hLL hp0 hrr hrrZ hoo).at hc hx
  have hsl := (ev_symLet hB hL hLZ hLL hp0 hrr hrrZ hoo).at hc hx
  have hr := hrr.at hc hsp
  have hxo := G_xor (bd_tr hB hc) hr (fun d => hrrZ _ _) (hvl.at hc hsp) hsl
  exact hbl.at hc hsp hxo

theorem ev_pkSrc : Ev b S fun i => pkSrc (Lv i) (p0 i) (rr i) (oo i) (vl i) (bl i) := by
  intro κ c φ hc x hx
  have hob := (ev_outBlue hB hL hLZ hLL hp0 hrr hrrZ hoo hvl hbl).at hc hx
  have hL1 := grain_sub (hL.transfer hc) (Grain.wc 1)
  have hin := (grain_sub (Grain.wc 1) (hx.cmp hL1)).mul (G_eq hob (Grain.wc 1))
  exact (G_ite hx (Grain.wc 1) hin).congr fun d => by
    unfold pkSrc
    by_cases h0 : x d = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : x d < Lv (φ d) - 1 <;>
        by_cases h2 : outBlue (Lv (φ d)) (p0 (φ d)) (rr (φ d)) (oo (φ d)) (vl (φ d)) (bl (φ d)) (x d) = 1 <;>
        simp [h1, h2] <;> omega

theorem ev_pkPlainSrc : Ev b S fun i => pkPlainSrc (Lv i) (p0 i) (rr i) (oo i) (vl i) (bl i) := by
  intro κ c φ hc x hx
  have hob := (ev_outBlue hB hL hLZ hLL hp0 hrr hrrZ hoo hvl hbl).at hc hx
  have hL1 := grain_sub (hL.transfer hc) (Grain.wc 1)
  exact ((grain_sub (Grain.wc 1) (hx.cmp hL1)).mul (G_eq hob (Grain.wc 1))).congr fun d => by
    unfold pkPlainSrc
    by_cases h1 : x d < Lv (φ d) - 1 <;>
      by_cases h2 : outBlue (Lv (φ d)) (p0 (φ d)) (rr (φ d)) (oo (φ d)) (vl (φ d)) (bl (φ d)) (x d) = 1 <;>
      simp [h1, h2] <;> omega

theorem ev_pkPlainDst : Ev b S fun i => pkPlainDst (Lv i) (p0 i) (rr i) (oo i) (vl i) (bl i) := by
  intro κ c φ hc x hx
  have hob := (ev_outBlue hB hL hLZ hLL hp0 hrr hrrZ hoo hvl hbl).at hc hx
  have hL1 := grain_sub (hL.transfer hc) (Grain.wc 1)
  exact ((grain_sub (Grain.wc 1) (hx.cmp hL1)).mul (grain_sub (Grain.wc 1) (G_eq hob (Grain.wc 1)))).congr
    fun d => by
    unfold pkPlainDst
    by_cases h1 : x d < Lv (φ d) - 1 <;>
      by_cases h2 : outBlue (Lv (φ d)) (p0 (φ d)) (rr (φ d)) (oo (φ d)) (vl (φ d)) (bl (φ d)) (x d) = 1 <;>
      simp [h1, h2] <;> omega

theorem ev_pkDst {dm : ι → ℕ} (hcard : b.Grain S fun i => cardIN (Lv i) (dm i)) :
    Ev b S fun i => pkDst (Lv i) (p0 i) (dm i) (rr i) (oo i) (vl i) (bl i) := by
  intro κ c φ hc x hx
  have hpd := (ev_pkPlainDst hB hL hLZ hLL hp0 hrr hrrZ hoo hvl hbl).at hc hx
  have hc1 := grain_sub (hcard.transfer hc) (Grain.wc 1)
  exact (G_ite (grain_sub (Grain.wc 1) (hx.cmp hc1)) (Grain.wc 1) hpd).congr fun d => by
    unfold pkDst pkPlainDst
    by_cases h1 : x d < cardIN (Lv (φ d)) (dm (φ d)) - 1
    · simp [h1]
    · simp [h1]

end Picks

/-! ## Anchor and functional bits -/

theorem G_cardIN {Lv dm : ι → ℕ} (hL : b.Grain S Lv) (hLZ : ∀ i, Lv i ≤ Z i) (hdm : b.Grain S dm) :
    b.Grain S fun i => cardIN (Lv i) (dm i) := by
  have hq := chopG (S := S) hL
  have hw := G_wbit (hB.up Lv) (grain_lift hdm) hq fun d => by have := d.hj; have := hLZ d.i; omega
  exact (sumG hL (hB.lin hLZ) (fun i q => 1 - wbit (dm i) q) (grain_sub (Grain.wc 1) hw).dry
    (hB.w.mono fun i => (PlanStageSpectra.sum_bits_le _ _ fun q => Nat.sub_le _ _).trans
      ((hLZ i).trans Nat.lt_two_pow_self.le))).congr fun i => by
    unfold cardIN
    refine sum_congr rfl fun q _ => ?_
    have := wbit_lt (dm i) q
    by_cases h : wbit (dm i) q = 0
    · simp [h]
    · simp [h]; omega

section Fins
variable {dm pt : ι → ℕ} (hwb : Ev b S fun i q => wbit (dm i) q) (hpt : b.Grain S pt)
include hwb hpt

omit hB in
theorem ev_gSrc : Ev b S fun i => gSrc (dm i) (pt i) := by
  intro κ c φ hc x hx
  exact (G_ite (hwb.at hc hx) (G_eq hx (hpt.transfer hc)) (Grain.wc 1)).congr
    fun d => by
    dsimp only [gSrc]
    generalize wbit (dm (φ d)) (x d) = A
    generalize x d = X
    split_ifs <;> omega

omit hB in
omit hwb in
theorem ev_hSrc : Ev b S fun i => hSrc (pt i) := by
  intro κ c φ hc x hx
  exact (grain_sub (Grain.wc 1) (G_eq hx (hpt.transfer hc))).congr fun d => by
    dsimp only [hSrc]
    generalize x d = X
    split_ifs <;> omega

omit hB in
theorem ev_hDst : Ev b S fun i => hDst (dm i) (pt i) := by
  intro κ c φ hc x hx
  exact (G_mod2 ((G_eq hx (hpt.transfer hc)).add (hwb.at hc hx))).congr fun d => rfl

omit hB hwb in
theorem ev_gDst {Lv : ι → ℕ} (hcard : b.Grain S fun i => cardIN (Lv i) (dm i)) :
    Ev b S fun i => gDst (Lv i) (dm i) (pt i) := by
  intro κ c φ hc x hx
  exact (G_ite (grain_sub (Grain.wc 1) (G_eq hx (hpt.transfer hc))) (G_mod2 (hcard.transfer hc))
    (Grain.wc 1)).congr fun d => by
    unfold gDst
    by_cases h : x d = pt (φ d) <;> simp [h]

end Fins

omit hB in
theorem ev_inTab {Lv : ι → ℕ} (hL : b.Grain S Lv) {fin pos : ι → ℕ → ℕ} (hfin : Ev b S fin)
    (hpos : Ev b S pos) : Ev b S fun i => inTab (Lv i) (fin i) (pos i) := by
  intro κ c φ hc x hx
  have hL1 := grain_sub (hL.transfer hc) (Grain.wc 1)
  exact (G_ite (grain_sub (Grain.wc 1) (hx.cmp hL1)) (hfin.at hc (hpos.at hc hx)) (Grain.wc 0)).congr
    fun d => by unfold inTab; split_ifs <;> simp_all

/-! ## The star and the inverse of `τ` -/

omit hB in
theorem ev_isStar {ps : ι → ℕ} (hps : b.Grain S ps) {vl : ι → ℕ → ℕ} (hvl : Ev b S vl) :
    Ev2 b S fun i => isStarN (ps i) (vl i) := by
  intro κ c φ hc P l hP hl
  exact ((G_eq hP (hps.transfer hc)).mul (G_eq hl (hvl.at hc hP))).congr fun d => by
    unfold isStarN
    by_cases h1 : P d = ps (φ d) <;> by_cases h2 : l d = vl (φ d) (P d) <;> simp [h1, h2]

theorem ev_posInv {Lv : ι → ℕ} (hL : b.Grain S Lv) (hLZ : ∀ i, Lv i ≤ Z i)
    (hLL : ∀ i, Lv i * Lv i ≤ 2 ^ Z i) {pos : ι → ℕ → ℕ} (hpos : Ev b S pos) :
    Ev b S fun i => posInv (Lv i) (pos i) := by
  intro κ c φ hc x hx
  have hBc := bd_tr hB hc
  have hL1 := grain_sub (hL.transfer hc) (Grain.wc 1)
  have hq := chopG (S := fun d => S (φ d)) hL1
  have hs1 := inst_scan hc fun d => Lv (φ d) - 1
  have hterm := (G_eq (hpos.at hs1 hq) (grain_lift hx)).mul hq
  refine (sumG hL1 (hBc.lin fun d => (Nat.sub_le _ _).trans (hLZ _))
    (fun d k => (if pos (φ d) k = x d then 1 else 0) * k) hterm.dry (hBc.w.mono fun d => ?_)).congr
    fun d => ?_
  · calc ∑ k ∈ range (Lv (φ d) - 1), (if pos (φ d) k = x d then 1 else 0) * k
        ≤ ∑ _k ∈ range (Lv (φ d) - 1), Lv (φ d) := sum_le_sum fun k hk => by
          have := mem_range.1 hk; split_ifs <;> simp <;> omega
      _ ≤ Lv (φ d) * Lv (φ d) := by
          simp only [sum_const, card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ 2 ^ Z (φ d) := hLL _
  · unfold posInv
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp

theorem ev_tinv {Lv : ι → ℕ} (hL : b.Grain S Lv) (hLZ : ∀ i, Lv i ≤ Z i)
    (hLL : ∀ i, Lv i * Lv i ≤ 2 ^ Z i) {rr oo vl pos : ι → ℕ → ℕ} (hrr : Ev b S rr)
    (hrrZ : ∀ i p, rr i p ≤ Z i) (hoo : Ev b S oo) (hvl : Ev b S vl) (hpos : Ev b S pos) :
    Ev2 b S fun i => tinvN (Lv i) (rr i) (oo i) (vl i) (pos i) := by
  intro κ c φ hc P l hP hl
  have hv := hvl.at hc hP
  have hpi := (ev_posInv hB hL hLZ hLL hpos).at hc hP
  have hxo := G_xor (bd_tr hB hc) (hrr.at hc hP) (fun d => hrrZ _ _) hl hv
  have hout := (grain_sub (hL.transfer hc) (Grain.wc 1)).add ((hoo.at hc hP).add (grain_sub hxo (Grain.wc 1)))
  exact (G_ite (grain_sub (Grain.wc 1) (G_eq hl hv)) hpi hout).congr fun d => by
    unfold tinvN
    by_cases h : l d = vl (φ d) (P d) <;> simp [h]

end Bits

end
end Multiscale.PlanStageRoutes


