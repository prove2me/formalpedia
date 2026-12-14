-- Prove2me | Definitions.hex_2d.hex_11.Def_DSubmissionMultiscalePlanStageEndsRAM
-- name    : DSubmissionMultiscalePlanStageEndsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:50:40.076942+00:00
-- url     : https://prove2.me/theorems/2d11173a-73d9-531e-a66e-8fe875595c15
-- title:
--   D module Submission.Multiscale.PlanStageEndsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_c4.hex_e5.Def_DSubmissionMultiscalePlannerPoC
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # B1 helper: `Dry` derivations of the endpoint column tables

Generic `Grain`/`Dry` derivations, on any bench, of the numeric objects of
`PlanStageEndsMath`: the endpoint column table `endTab` from two matrix tapes
(`endTab_dry`), the inside matrices `srcM`/`dstM` as matrix tapes (`matTab_dry`,
`srcM_grain`, `dstM_grain`), and `key_moves`: the two side tapes of one key (`nl` copies of
the lifted source and destination tables, each lifted once by `PlannerPoC.lift_moves` and
shared, `shared_moves`) cost `V + f + nl + poly`. All other costs are polynomial in the small
measure; every word is below `2^Z` for a bound `Z` with `2^Z` small (`Bd`). -/

namespace Multiscale.PlanStageEnds
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.ChartDigits
open Multiscale.PlanCanParams (grain_sub sumG)
open Multiscale.PlannerSpec (Cell)
noncomputable section

variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}

/-! ## Generic helpers -/

/-- The word bound: `2^Z` is small for both measures. -/
structure Bd (b : Bench false ι) (S Z : ι → ℕ) : Prop where
  s : Small S fun i => 2 ^ Z i
  w : Small b.size fun i => 2 ^ Z i

theorem Bd.sm {Z : ι → ℕ} (h : Bd b S Z) {x : ι → ℕ} (hx : ∀ i, x i ≤ 2 ^ Z i) : Small S x :=
  h.s.mono hx
theorem Bd.wm {Z : ι → ℕ} (h : Bd b S Z) {x : ι → ℕ} (hx : ∀ i, x i ≤ 2 ^ Z i) : Small b.size x :=
  h.w.mono hx
theorem Bd.pw {Z : ι → ℕ} (h : Bd b S Z) {x : ι → ℕ} (hx : ∀ i, x i ≤ Z i) :
    Small b.size fun i => 2 ^ x i :=
  h.w.mono fun i => Nat.pow_le_pow_right (by norm_num) (hx i)
theorem Bd.lin {Z : ι → ℕ} (h : Bd b S Z) {x : ι → ℕ} (hx : ∀ i, x i ≤ Z i) : Small S x :=
  h.s.mono fun i => (hx i).trans Nat.lt_two_pow_self.le

theorem Bd.up {Z : ι → ℕ} (h : Bd b S Z) (n : ι → ℕ) :
    Bd (b.scan n) (fun d => S d.i) (fun d => Z d.i) :=
  ⟨h.s.reindex During.i, h.w.reindex During.i⟩

theorem Bd.ext {Z : ι → ℕ} (h : Bd b S Z) (t : Ty) (x : ι → T t) : Bd (b.extend t x) S Z :=
  ⟨h.s, h.w⟩

theorem G_up {x : ι → ℕ} (h : b.Grain S x) (n : ι → ℕ) :
    (b.scan n).Grain (fun d => S d.i) fun d => x d.i :=
  Grain.transfer h (Instant.scan b n)

theorem M_up {t : Ty} {x : ι → T t} (h : b.Moves (fun _ => 0) t x) (n : ι → ℕ) :
    (b.scan n).Moves (fun _ => 0) t fun d => x d.i :=
  Moves.transfer h (Instant.scan b n)

theorem G_eq {x y : ι → ℕ} (hx : b.Grain S x) (hy : b.Grain S y) :
    b.Grain S fun i => if x i = y i then 1 else 0 :=
  (grain_sub (Grain.wc 1) ((hx.cmp hy).add (hy.cmp hx))).congr fun i => by
    split_ifs <;> omega

theorem G_ite {c x y : ι → ℕ} (hc : b.Grain S c) (hx : b.Grain S x) (hy : b.Grain S y) :
    b.Grain S fun i => if c i = 0 then x i else y i :=
  ⟨Dry.branch hc.dry hx.dry hy.dry, (hx.small.add hy.small).mono fun i => by split_ifs <;> omega⟩

theorem G_wbit {Z : ι → ℕ} (hB : Bd b S Z) {x y : ι → ℕ} (hx : b.Grain S x) (hy : b.Grain S y)
    (hyZ : ∀ i, y i ≤ Z i) : b.Grain S fun i => wbit (x i) (y i) :=
  (hx.div (Grain.twoPow hy (hB.lin hyZ) (hB.pw hyZ))).residue (Grain.wc 2)

theorem G_mod2 {x : ι → ℕ} (hx : b.Grain S x) : b.Grain S fun i => x i % 2 := hx.residue (Grain.wc 2)

theorem G_look {Z : ι → ℕ} (hB : Bd b S Z) {X : ι → Tape ℕ} (hX : b.Moves (fun _ => 0) (a w) X)
    {r : ι → ℕ} (hr : b.Grain S r) (hb : ∀ i, (X i).look (r i) 0 ≤ 2 ^ Z i) :
    b.Grain S fun i => (X i).look (r i) 0 :=
  ⟨Dry.look (hX.dunes S) hr.dry, hB.wm hb⟩

/-- Entry `(r, q)` of a matrix tape. -/
def lkM (X : Tape (Tape ℕ)) (r q : ℕ) : ℕ := (X.look r (Ty.blank (a w))).look q 0

theorem G_lkM {X : ι → Tape (Tape ℕ)} (hX : b.Moves (fun _ => 0) (a (a w)) X)
    {r q : ι → ℕ} (hr : b.Grain S r) (hq : b.Grain S q) (hb : ∀ i, lkM (X i) (r i) (q i) ≤ 1) :
    b.Grain S fun i => lkM (X i) (r i) (q i) :=
  ⟨Dry.look (Dry.look (hX.dunes S) hr.dry) hq.dry, (Small.const _ 1).mono hb⟩

/-- Sums over `j < n` of a summand derivable on the scan bench. -/
theorem G_sum {Z : ι → ℕ} (hB : Bd b S Z) {n : ι → ℕ} (hn : b.Grain S n) (hnZ : ∀ i, n i ≤ Z i)
    (g : ι → ℕ → ℕ) (hg : (b.scan n).Grain (fun d => S d.i) fun d => g d.i d.j)
    (hs : ∀ i, ∑ j ∈ range (n i), g i j ≤ 2 ^ Z i) :
    b.Grain S fun i => ∑ j ∈ range (n i), g i j :=
  sumG hn (hB.lin hnZ) g hg.dry (hB.wm hs)

/-! ## The endpoint column table -/

section EndTab
variable {Z : ι → ℕ} (hB : Bd b S Z) {mv Lv : ι → ℕ} (hm : b.Grain S mv) (hL : b.Grain S Lv)
  {X : ι → Tape (Tape ℕ)} (hX : b.Moves (fun _ => 0) (a (a w)) X) (hXb : ∀ i r q, lkM (X i) r q ≤ 1)
include hB hm hL hX hXb

theorem halfBit_grain {wv o c : ι → ℕ} (hw : b.Grain S wv) (ho : b.Grain S o) (hc : b.Grain S c)
    (hoc : ∀ i, o i + c i ≤ Z i) (hom : ∀ i, o i + mv i + (Lv i - 1) ≤ Z i) :
    b.Grain S fun i => halfBit (mv i) (Lv i) (lkM (X i)) (wv i) (o i) (c i) := by
  have hL1 := grain_sub hL (Grain.wc 1)
  have hB1 := hB.up fun i => Lv i - 1
  have j := chopG hL1
  have hidx := ((G_up ho _).add (G_up hm _)).add j
  have hbit := G_wbit hB1 (G_up hw _) hidx fun d => by
    have := hom d.i; have := d.hj; omega
  have hent := G_lkM (M_up hX _) (grain_sub (G_up hc _) (G_up hm _)) j (fun d => hXb _ _ _)
  have hsum := G_sum hB hL1 (fun i => by have := hom i; omega)
    (fun i k => lkM (X i) (c i - mv i) k * wbit (wv i) (o i + mv i + k)) (hent.mul hbit) fun i => by
      have h1 : ∑ k ∈ range (Lv i - 1), lkM (X i) (c i - mv i) k * wbit (wv i) (o i + mv i + k) ≤
          ∑ k ∈ range (Lv i - 1), 1 :=
        sum_le_sum fun k _ => by
          have := hXb i (c i - mv i) k; have := wbit_lt (wv i) (o i + mv i + k)
          nlinarith
      have h2 : Lv i - 1 ≤ 2 ^ Z i := by have := hom i; have := Nat.lt_two_pow_self (n := Z i); omega
      simp only [sum_const, card_range, smul_eq_mul, mul_one] at h1
      omega
  have hw1 := G_wbit hB hw (ho.add hc) hoc
  have hin := G_ite ((hc.cmp (hm.add hL1))) hw1 (G_mod2 hsum)
  exact (G_ite (hc.cmp hm) hin hw1).congr fun i => by
    unfold halfBit
    by_cases h1 : c i < mv i
    · simp [h1]
    · by_cases h2 : c i < mv i + (Lv i - 1) <;> simp [h1, h2]

end EndTab

theorem halfBit_lt (m L : ℕ) (M : ℕ → ℕ → ℕ) (w o c : ℕ) : halfBit m L M w o c < 2 := by
  unfold halfBit
  split_ifs
  · exact wbit_lt _ _
  · exact Nat.mod_lt _ (by norm_num)
  · exact wbit_lt _ _

theorem endNat_lt (m a L : ℕ) (ML MR : ℕ → ℕ → ℕ) (w : ℕ) : endNat m a L ML MR w < 2 ^ (2 * (m + a)) :=
  digits_lt _ (fun bb => by split_ifs <;> exact halfBit_lt _ _ _ _ _ _) _

section EndTab2
variable {Z : ι → ℕ} (hB : Bd b S Z) {mv av Lv : ι → ℕ} (hm : b.Grain S mv) (ha : b.Grain S av)
  (hL : b.Grain S Lv) (hLa : ∀ i, Lv i ≤ av i + 1) (hZ : ∀ i, 2 * (mv i + av i) ≤ Z i)
  {XL XR : ι → Tape (Tape ℕ)} (hXL : b.Moves (fun _ => 0) (a (a w)) XL)
  (hXR : b.Moves (fun _ => 0) (a (a w)) XR)
  (hXLb : ∀ i r q, lkM (XL i) r q ≤ 1) (hXRb : ∀ i r q, lkM (XR i) r q ≤ 1)
include hB hm ha hL hLa hZ hXL hXR hXLb hXRb

/-- **The endpoint column table** from its two matrix tapes. -/
theorem endTab_dry :
    b.Dry S (a Cell) fun i => endTab (mv i) (av i) (Lv i) (lkM (XL i)) (lkM (XR i)) := by
  have hH := hm.add ha
  have h2H := (Grain.wc (b := b) (S := S) 2).mul hH
  have hN := Grain.twoPow h2H (hB.lin hZ) (hB.pw hZ)
  have hNS : Small S fun i => 2 ^ (2 * (mv i + av i)) :=
    hB.s.mono fun i => Nat.pow_le_pow_right (by norm_num) (hZ i)
  have hB1 := hB.up fun i => 2 ^ (2 * (mv i + av i))
  have hw := chopG hN
  -- the column sum on the scan over the column bits
  have hB2 := hB1.up fun d => 2 * (mv d.i + av d.i)
  have h2H1 := G_up h2H fun i => 2 ^ (2 * (mv i + av i))
  have hbb := chopG h2H1
  have hw2 := G_up hw fun d => 2 * (mv d.i + av d.i)
  have hm2 := G_up (G_up hm (fun i => 2 ^ (2 * (mv i + av i)))) (fun d => 2 * (mv d.i + av d.i))
  have ha2 := G_up (G_up ha (fun i => 2 ^ (2 * (mv i + av i)))) (fun d => 2 * (mv d.i + av d.i))
  have hL2 := G_up (G_up hL (fun i => 2 ^ (2 * (mv i + av i)))) (fun d => 2 * (mv d.i + av d.i))
  have hXL2 := M_up (M_up hXL (fun i => 2 ^ (2 * (mv i + av i)))) (fun d => 2 * (mv d.i + av d.i))
  have hXR2 := M_up (M_up hXR (fun i => 2 ^ (2 * (mv i + av i)))) (fun d => 2 * (mv d.i + av d.i))
  have hlo := halfBit_grain hB2 hm2 hL2 hXL2 (fun d => hXLb _) hw2 (Grain.wc 0) hbb
    (fun d => by have := d.hj; have := hZ d.i.i; omega)
    (fun d => by have := hLa d.i.i; have := hZ d.i.i; omega)
  have hhi := halfBit_grain hB2 hm2 hL2 hXR2 (fun d => hXRb _) hw2 (hm2.add ha2)
    (grain_sub hbb (hm2.add ha2))
    (fun d => by have := d.hj; have := hZ d.i.i; omega)
    (fun d => by have := hLa d.i.i; have := hZ d.i.i; omega)
  have hpow := Grain.twoPow hbb (hB2.lin fun d => by have := d.hj; have := hZ d.i.i; omega)
    (hB2.pw fun d => by have := d.hj; have := hZ d.i.i; omega)
  have hterm := (G_ite (grain_sub (Grain.wc 1) (hbb.cmp (hm2.add ha2))) hlo hhi).mul hpow
  have hsum := G_sum hB1 h2H1 (fun d => hZ d.i)
    (fun d bb => (if bb < mv d.i + av d.i then halfBit (mv d.i) (Lv d.i) (lkM (XL d.i)) d.j 0 bb
      else halfBit (mv d.i) (Lv d.i) (lkM (XR d.i)) d.j (mv d.i + av d.i) (bb - (mv d.i + av d.i)))
        * 2 ^ bb)
    (hterm.congr fun d => by
      by_cases h : d.j < mv d.i.i + av d.i.i
      · simp [h]
      · simp [h])
    (fun d => (endNat_lt _ _ _ _ _ _).le.trans (Nat.pow_le_pow_right (by norm_num) (hZ d.i)))
  exact (arrayG hN hNS (fun i w => (endNat (mv i) (av i) (Lv i) (lkM (XL i)) (lkM (XR i)) w, 0))
    (hsum.dry.pair (Dry.wc 0))).congr fun i => rfl

end EndTab2

/-! ## Matrix tapes -/

/-- A square matrix as a tape of rows. -/
def matTab (n : ℕ) (M : ℕ → ℕ → ℕ) : Tape (Tape ℕ) := Tape.tab n fun r => Tape.tab n fun c => M r c

theorem lkM_mat (n : ℕ) (M : ℕ → ℕ → ℕ) (r c : ℕ) :
    lkM (matTab n M) r c = if r < n ∧ c < n then M r c else 0 := by
  unfold lkM matTab
  by_cases hr : r < n
  · rw [Tape.look_tab, if_pos hr, Tape.look_tab]
    by_cases hc : c < n <;> simp [hr, hc]
  · rw [Tape.look_tab, if_neg hr]
    simp only [hr, false_and, ↓reduceIte]
    rfl

theorem lkM_mat_le (n : ℕ) (M : ℕ → ℕ → ℕ) (hM : ∀ r c, M r c ≤ 1) (r c : ℕ) :
    lkM (matTab n M) r c ≤ 1 := by
  rw [lkM_mat]; split_ifs
  · exact hM r c
  · omega

theorem G_up2 {x : ι → ℕ} (h : b.Grain S x) (n1 : ι → ℕ) (n2 : During n1 → ℕ) :
    ((b.scan n1).scan n2).Grain (fun d => S d.i.i) fun d => x d.i.i :=
  G_up (G_up h n1) n2

theorem M_up2 {t : Ty} {x : ι → T t} (h : b.Moves (fun _ => 0) t x) (n1 : ι → ℕ) (n2 : During n1 → ℕ) :
    ((b.scan n1).scan n2).Moves (fun _ => 0) t fun d => x d.i.i :=
  M_up (M_up h n1) n2

theorem matTab_dry {Z : ι → ℕ} (hB : Bd b S Z) {n : ι → ℕ} (hn : b.Grain S n) (hnZ : ∀ i, n i ≤ Z i)
    (M : ι → ℕ → ℕ → ℕ)
    (hM : ((b.scan n).scan fun d => n d.i).Grain (fun d => S d.i.i) fun d => M d.i.i d.i.j d.j) :
    b.Dry S (a (a w)) fun i => matTab (n i) (M i) := by
  have hn1 := G_up hn n
  have inner := arrayG (t := w) hn1 ((hB.up n).lin fun d => hnZ d.i)
    (fun (d : During n) (c : ℕ) => M d.i d.j c) hM.dry
  exact (arrayG (t := a w) hn (hB.lin hnZ) (fun i r => Tape.tab (n i) fun c => M i r c) inner).congr
    fun i => rfl

/-! ## Matrix entries -/

theorem frow_grain (isDual : Bool) {pv k : ι → ℕ} (hp : b.Grain S pv) (hk : b.Grain S k) :
    b.Grain S fun i => frow 0 isDual (pv i) (k i) := by
  have e1 := G_eq (hk.add (Grain.wc 1)) hp
  cases isDual
  · exact (G_mod2 (e1.add (G_eq hp (Grain.wc 0)))).congr fun i => by simp [frow, posK]
  · exact (G_mod2 (e1.add (Grain.wc 1))).congr fun i => by simp [frow, posK]

theorem frow_le (isDual : Bool) (p k : ℕ) : frow 0 isDual p k ≤ 1 := by
  have : frow 0 isDual p k < 2 := Nat.mod_lt _ (by norm_num)
  omega

theorem srcM_le (dm pt hs : ℕ) (sp pp : ℕ → ℕ) (isDual : Bool) (r k : ℕ) :
    srcM dm pt hs sp pp isDual r k ≤ 1 := by
  unfold srcM srcMat plainMat
  split_ifs
  · exact frow_le _ _ _
  · have : (frow 0 isDual (sp r) k + frow 0 isDual pt k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  · exact frow_le _ _ _

theorem dstM_le (L dm pt hs : ℕ) (dp pp : ℕ → ℕ) (isDual : Bool) (r k : ℕ) :
    dstM L dm pt hs dp pp isDual r k ≤ 1 := by
  unfold dstM dstMat plainMat
  split_ifs
  · exact frow_le _ _ _
  · have : (∑ q ∈ range L, if wbit dm q = 0 then frow 0 isDual q k else 0) % 2 < 2 :=
      Nat.mod_lt _ (by norm_num)
    omega
  · exact frow_le _ _ _

section Entries
variable {Z : ι → ℕ} (hB : Bd b S Z) {dm pt hs r k : ι → ℕ} {pp : ι → ℕ → ℕ}
  (hdm : b.Grain S dm) (hpt : b.Grain S pt) (hhs : b.Grain S hs) (hk : b.Grain S k)
  (hpp : b.Grain S fun i => pp i (r i))
include hB hdm hpt hhs hk hpp

theorem srcM_grain (isDual : Bool) {sp : ι → ℕ → ℕ} (hsp : b.Grain S fun i => sp i (r i))
    (hspZ : ∀ i, sp i (r i) ≤ Z i) :
    b.Grain S fun i => srcM (dm i) (pt i) (hs i) (sp i) (pp i) isDual (r i) (k i) := by
  have hwb := G_wbit hB hdm hsp hspZ
  have hc := (grain_sub (Grain.wc 1) hwb).mul (grain_sub (Grain.wc 1) (G_eq hsp hpt))
  have hf1 := frow_grain isDual hsp hk
  have hf2 := frow_grain isDual hpt hk
  have hsrc := G_ite hc hf1 (G_mod2 (hf1.add hf2))
  exact (G_ite hhs (frow_grain isDual hpp hk) hsrc).congr fun i => by
    unfold srcM srcMat plainMat
    have := wbit_lt (dm i) (sp i (r i))
    by_cases h0 : hs i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : wbit (dm i) (sp i (r i)) = 0 <;> by_cases h2 : sp i (r i) = pt i <;>
        simp [h1, h2] <;> omega

theorem dstM_grain (isDual : Bool) {Lv : ι → ℕ} (hL : b.Grain S Lv) (hLZ : ∀ i, Lv i ≤ Z i)
    {dp : ι → ℕ → ℕ} (hdp : b.Grain S fun i => dp i (r i)) :
    b.Grain S fun i => dstM (Lv i) (dm i) (pt i) (hs i) (dp i) (pp i) isDual (r i) (k i) := by
  have hB1 := hB.up Lv
  have hq := chopG hL
  have hterm := (grain_sub (Grain.wc 1) (G_wbit hB1 (G_up hdm Lv) hq fun d => by
    have := d.hj; have := hLZ d.i; omega)).mul (frow_grain isDual hq (G_up hk Lv))
  have hsum := G_sum hB hL hLZ (fun i q => (1 - wbit (dm i) q) * frow 0 isDual q (k i)) hterm fun i => by
    have h1 : ∑ q ∈ range (Lv i), (1 - wbit (dm i) q) * frow 0 isDual q (k i) ≤ ∑ q ∈ range (Lv i), 1 :=
      sum_le_sum fun q _ => by
        have := frow_le isDual q (k i)
        have : 1 - wbit (dm i) q ≤ 1 := Nat.sub_le _ _
        nlinarith
    have h2 := hLZ i; have h3 : Z i < 2 ^ Z i := Nat.lt_two_pow_self
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h1
    omega
  have hdst := G_ite (grain_sub (Grain.wc 1) (G_eq hdp hpt)) (G_mod2 hsum) (frow_grain isDual hdp hk)
  exact (G_ite hhs (frow_grain isDual hpp hk) hdst).congr fun i => by
    unfold dstM dstMat plainMat
    by_cases h0 : hs i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have e : (∑ q ∈ range (Lv i), (1 - wbit (dm i) q) * frow 0 isDual q (k i)) =
          ∑ q ∈ range (Lv i), if wbit (dm i) q = 0 then frow 0 isDual q (k i) else 0 :=
        sum_congr rfl fun q _ => by
          have := wbit_lt (dm i) q
          by_cases h : wbit (dm i) q = 0
          · simp [h]
          · have : wbit (dm i) q = 1 := by omega
            simp [this]
      by_cases h2 : dp i (r i) = pt i <;> simp [h2, e]

end Entries


/-! ## Charts of one side of one key -/

open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns bounded)

/-- **One side of one key.** On a bench where the column table `T` (length `N ≥ 1`, bounded)
and the fold count `f` are free, the tape of `nl` copies of the chart `liftColumns T f` costs
`N^f + f + nl`: the chart is lifted once, bound, and every entry references it. -/
theorem shared_moves {N nl fv : ι → ℕ} {T : ι → Tape (ℕ × ℕ)}
    (hT : b.Moves (fun _ => 0) (a Cell) T) (hl : ∀ i, (T i).len = N i) (hNpos : ∀ i, 0 < N i)
    (hNs : Small b.size N) (hbd : ∀ i, bounded (T i))
    (hnl : b.Nick nl) (hf : b.Nick fv) (hV : Small b.size fun i => N i ^ fv i) :
    b.Moves (fun i => N i ^ fv i + fv i + nl i) (a (a Cell))
      fun i => Tape.tab (nl i) fun _ => liftColumns (T i) (fv i) := by
  have hNs' : Small b.size fun i => (T i).len := hNs.mono fun i => (hl i).le
  have hlift := PlannerPoC.lift_moves b T fv hT ⟨Moves.len hT hNs', hNs'⟩ hf
    (fun i => by rw [hl]; exact hNpos i) hbd (hV.mono fun i => by rw [hl])
  have h1 : b.Moves (fun i => N i ^ fv i + fv i + nl i) (a Cell) fun i => liftColumns (T i) (fv i) :=
    Moves.weaken hlift (Dom.of_le fun i => by rw [hl]; omega)
  let c := b.extend (a Cell) fun i => liftColumns (T i) (fv i)
  have hC : c.Moves (fun _ => 0) (a Cell) fun i => liftColumns (T i) (fv i) := cherry b _
  have hnl' : c.Nick nl := Nick.transfer hnl (Instant.extend b _)
  have h2 := arrayNow (t := a Cell) hnl' (fun i _ => liftColumns (T i) (fv i))
    (Moves.transfer hC (Instant.scan c nl))
  exact Bench.caseM h1 (Moves.weaken h2 (Dom.of_le fun i => by omega))

/-! ## Column tables: congruence, length, boundedness -/

theorem halfBit_congr (m L : ℕ) {M M' : ℕ → ℕ → ℕ} (h : ∀ r < L - 1, ∀ q < L - 1, M r q = M' r q)
    (w o c : ℕ) : halfBit m L M w o c = halfBit m L M' w o c := by
  unfold halfBit
  split_ifs with h1 h2
  · rfl
  · congr 1
    exact sum_congr rfl fun q hq => by rw [h (c - m) (by omega) q (mem_range.1 hq)]
  · rfl

theorem endTab_congr (m a L : ℕ) {ML ML' MR MR' : ℕ → ℕ → ℕ}
    (hl : ∀ r < L - 1, ∀ q < L - 1, ML r q = ML' r q) (hr : ∀ r < L - 1, ∀ q < L - 1, MR r q = MR' r q) :
    endTab m a L ML MR = endTab m a L ML' MR' := by
  unfold endTab endNat
  congr 1; funext w; congr 1
  refine sum_congr rfl fun bb _ => ?_
  rw [halfBit_congr m L hl, halfBit_congr m L hr]

theorem endTab_mat (m a L : ℕ) (ML MR : ℕ → ℕ → ℕ) :
    endTab m a L (lkM (matTab (L - 1) ML)) (lkM (matTab (L - 1) MR)) = endTab m a L ML MR :=
  endTab_congr m a L (fun r hr q hq => by rw [lkM_mat, if_pos ⟨hr, hq⟩])
    (fun r hr q hq => by rw [lkM_mat, if_pos ⟨hr, hq⟩])

theorem endTab_len (m a L : ℕ) (ML MR : ℕ → ℕ → ℕ) : (endTab m a L ML MR).len = 2 ^ (2 * (m + a)) := rfl

theorem endTab_bounded (m a L : ℕ) (ML MR : ℕ → ℕ → ℕ) : bounded (endTab m a L ML MR) := by
  intro i hi
  rw [endTab_len] at hi
  simp only [endTab, Tape.look_tab, if_pos hi]
  exact ⟨endNat_lt _ _ _ _ _ _, by norm_num⟩

/-! ## One key -/

theorem G_ext {x : ι → ℕ} (h : b.Grain S x) (t : Ty) (y : ι → T t) : (b.extend t y).Grain S x :=
  Grain.transfer h (Instant.extend b y)
theorem N_ext {x : ι → ℕ} (h : b.Nick x) (t : Ty) (y : ι → T t) : (b.extend t y).Nick x :=
  Nick.transfer h (Instant.extend b y)

abbrev TM : Ty := p (p (a (a w)) (a (a w))) (p (a (a w)) (a (a w)))

/-- **The endpoint charts of one key.** From the numeric key data (all free) and the local
label count `nl` (`Dry`), the pair of tapes of `nl` source and `nl` destination charts costs
`V + f + nl + poly`, with `V = N^f`, `N = 2^(2(m+a))`. -/
theorem key_moves {Z : ι → ℕ} (hB : Bd b S Z) {Lv mv av fv dm pt hs nl : ι → ℕ}
    {sp dp pp : ι → Tape ℕ}
    (hL : b.Nick Lv) (hm : b.Nick mv) (ha : b.Nick av) (hf : b.Nick fv) (hdm : b.Nick dm)
    (hpt : b.Nick pt) (hhs : b.Nick hs) (hnl : b.Grain S nl)
    (hsp : b.Moves (fun _ => 0) (a w) sp) (hdp : b.Moves (fun _ => 0) (a w) dp)
    (hpp : b.Moves (fun _ => 0) (a w) pp)
    (hLZ : ∀ i, Lv i ≤ Z i) (hLa : ∀ i, Lv i ≤ av i + 1) (hHZ : ∀ i, 2 * (mv i + av i) ≤ Z i)
    (hspb : ∀ i r, lk (sp i) r ≤ Z i) (hdpb : ∀ i r, lk (dp i) r ≤ Z i) (hppb : ∀ i r, lk (pp i) r ≤ Z i)
    (hV : Small b.size fun i => (2 ^ (2 * (mv i + av i))) ^ fv i) :
    ∃ D : ℕ, b.Moves (fun i => (2 ^ (2 * (mv i + av i))) ^ fv i + fv i + nl i + (S i + 2) ^ D)
      (p (a (a Cell)) (a (a Cell))) fun i =>
      (Tape.tab (nl i) fun _ => liftColumns (endTab (mv i) (av i) (Lv i)
          (srcM (dm i) (pt i) (hs i) (lk (sp i)) (lk (pp i)) false)
          (srcM (dm i) (pt i) (hs i) (lk (sp i)) (lk (pp i)) true)) (fv i),
       Tape.tab (nl i) fun _ => liftColumns (endTab (mv i) (av i) (Lv i)
          (dstM (Lv i) (dm i) (pt i) (hs i) (lk (dp i)) (lk (pp i)) false)
          (dstM (Lv i) (dm i) (pt i) (hs i) (lk (dp i)) (lk (pp i)) true)) (fv i)) := by
  -- matrices
  have gL := hL.grain S
  have gm := hm.grain S
  have ga := ha.grain S
  have gdm := hdm.grain S
  have gpt := hpt.grain S
  have ghs := hhs.grain S
  let n : ι → ℕ := fun i => Lv i - 1
  let n2 : During n → ℕ := fun d => n d.i
  have gn : b.Grain S n := grain_sub gL (Grain.wc 1)
  have hnZ : ∀ i, n i ≤ Z i := fun i => by have := hLZ i; simp only [n]; omega
  have hB2 := (hB.up n).up n2
  have gr : ((b.scan n).scan n2).Grain (fun d => S d.i.i) fun d => d.i.j := G_up (chopG gn) n2
  have gk : ((b.scan n).scan n2).Grain (fun d => S d.i.i) fun d => d.j := chopG (G_up gn n)
  have look2 : ∀ {X : ι → Tape ℕ}, b.Moves (fun _ => 0) (a w) X → (∀ i r, lk (X i) r ≤ Z i) →
      ((b.scan n).scan n2).Grain (fun d => S d.i.i) fun d => lk (X d.i.i) d.i.j := fun hX hXb =>
    G_look hB2 (M_up2 hX n n2) gr fun d => (hXb d.i.i d.i.j).trans Nat.lt_two_pow_self.le
  have gpp := look2 hpp hppb
  have mS : ∀ isDual, b.Dry S (a (a w)) fun i =>
      matTab (n i) (srcM (dm i) (pt i) (hs i) (lk (sp i)) (lk (pp i)) isDual) := fun isDual =>
    matTab_dry hB gn hnZ (fun i => srcM (dm i) (pt i) (hs i) (lk (sp i)) (lk (pp i)) isDual)
      (srcM_grain (r := fun d => d.i.j) (pp := fun d => lk (pp d.i.i)) hB2 (G_up2 gdm n n2)
        (G_up2 gpt n n2) (G_up2 ghs n n2) gk gpp isDual (sp := fun d => lk (sp d.i.i))
        (look2 hsp hspb) fun d => hspb _ _)
  have mD : ∀ isDual, b.Dry S (a (a w)) fun i =>
      matTab (n i) (dstM (Lv i) (dm i) (pt i) (hs i) (lk (dp i)) (lk (pp i)) isDual) := fun isDual =>
    matTab_dry hB gn hnZ (fun i => dstM (Lv i) (dm i) (pt i) (hs i) (lk (dp i)) (lk (pp i)) isDual)
      (dstM_grain (r := fun d => d.i.j) (pp := fun d => lk (pp d.i.i)) hB2 (G_up2 gdm n n2)
        (G_up2 gpt n n2) (G_up2 ghs n n2) gk gpp isDual (G_up2 gL n n2) (fun d => hLZ _)
        (dp := fun d => lk (dp d.i.i)) (look2 hdp hdpb))
  obtain ⟨d1, hM⟩ := Dry.pair (Dry.pair (mS false) (mS true)) (Dry.pair (mD false) (mD true))
  -- tables
  let mats := fun i => ((matTab (n i) (srcM (dm i) (pt i) (hs i) (lk (sp i)) (lk (pp i)) false),
      matTab (n i) (srcM (dm i) (pt i) (hs i) (lk (sp i)) (lk (pp i)) true)),
    (matTab (n i) (dstM (Lv i) (dm i) (pt i) (hs i) (lk (dp i)) (lk (pp i)) false),
      matTab (n i) (dstM (Lv i) (dm i) (pt i) (hs i) (lk (dp i)) (lk (pp i)) true)))
  let c1 := b.extend TM mats
  have hX : c1.Moves (fun _ => 0) TM mats := cherry (t := TM) b mats
  have hB1 : Bd c1 S Z := hB.ext TM mats
  have tS := endTab_dry hB1 (G_ext gm _ _) (G_ext ga _ _) (G_ext gL _ _) hLa hHZ
    (Moves.fst (Moves.fst hX)) (Moves.snd (Moves.fst hX))
    (fun _ _ _ => lkM_mat_le _ _ (srcM_le _ _ _ _ _ _) _ _) (fun _ _ _ => lkM_mat_le _ _ (srcM_le _ _ _ _ _ _) _ _)
  have tD := endTab_dry hB1 (G_ext gm _ _) (G_ext ga _ _) (G_ext gL _ _) hLa hHZ
    (Moves.fst (Moves.snd hX)) (Moves.snd (Moves.snd hX))
    (fun _ _ _ => lkM_mat_le _ _ (dstM_le _ _ _ _ _ _ _) _ _) (fun _ _ _ => lkM_mat_le _ _ (dstM_le _ _ _ _ _ _ _) _ _)
  obtain ⟨d2, hT⟩ := Dry.pair (Dry.pair tS tD) (G_ext hnl TM mats).dry
  let TS := fun i => endTab (mv i) (av i) (Lv i)
    (srcM (dm i) (pt i) (hs i) (lk (sp i)) (lk (pp i)) false) (srcM (dm i) (pt i) (hs i) (lk (sp i)) (lk (pp i)) true)
  let TD := fun i => endTab (mv i) (av i) (Lv i)
    (dstM (Lv i) (dm i) (pt i) (hs i) (lk (dp i)) (lk (pp i)) false)
    (dstM (Lv i) (dm i) (pt i) (hs i) (lk (dp i)) (lk (pp i)) true)
  have hT' : c1.Moves (fun i => (S i + 2) ^ d2) (p (p (a Cell) (a Cell)) w) fun i => ((TS i, TD i), nl i) :=
    Moves.congr hT fun i => by simp only [TS, TD, mats, n, endTab_mat]
  let c2 := c1.extend (p (p (a Cell) (a Cell)) w) fun i => ((TS i, TD i), nl i)
  have hY : c2.Moves (fun _ => 0) (p (p (a Cell) (a Cell)) w) fun i => ((TS i, TD i), nl i) :=
    cherry (t := p (p (a Cell) (a Cell)) w) c1 _
  have hnl2 : c2.Nick nl := ⟨Moves.snd hY, hnl.small⟩
  have hf2 : c2.Nick fv := N_ext (N_ext hf _ _) _ _
  have hNs : Small c2.size fun i => 2 ^ (2 * (mv i + av i)) :=
    hB.w.mono fun i => Nat.pow_le_pow_right (by norm_num) (hHZ i)
  have hV2 : Small c2.size fun i => (2 ^ (2 * (mv i + av i))) ^ fv i := hV
  have sS := shared_moves (Moves.fst (Moves.fst hY)) (fun i => endTab_len _ _ _ _ _) (fun _ => Nat.two_pow_pos _)
    hNs (fun _ => endTab_bounded _ _ _ _ _) hnl2 hf2 hV2
  have sD := shared_moves (Moves.snd (Moves.fst hY)) (fun i => endTab_len _ _ _ _ _) (fun _ => Nat.two_pow_pos _)
    hNs (fun _ => endTab_bounded _ _ _ _ _) hnl2 hf2 hV2
  refine ⟨d1 + d2, ?_⟩
  have hp : ∀ i, (S i + 2) ^ d1 ≤ (S i + 2) ^ (d1 + d2) ∧ (S i + 2) ^ d2 ≤ (S i + 2) ^ (d1 + d2) :=
    fun i => ⟨Nat.pow_le_pow_right (by omega) (by omega), Nat.pow_le_pow_right (by omega) (by omega)⟩
  let Wt : ι → ℕ := fun i => (2 ^ (2 * (mv i + av i))) ^ fv i + fv i + nl i + (S i + 2) ^ (d1 + d2)
  have step2 : c1.Moves Wt (p (a (a Cell)) (a (a Cell))) fun i =>
      (Tape.tab (nl i) fun _ => liftColumns (TS i) (fv i), Tape.tab (nl i) fun _ => liftColumns (TD i) (fv i)) :=
    Bench.caseM (W := Wt) (Moves.weaken hT' (Dom.of_le fun i => by have := (hp i).2; simp only [Wt]; omega))
      (Moves.weaken (Moves.pair sS sD) (Dom.of_le fun i => by simp only [Wt]; omega))
  exact Bench.caseM (W := Wt) (Moves.weaken hM (Dom.of_le fun i => by have := (hp i).1; simp only [Wt]; omega)) step2

end
end Multiscale.PlanStageEnds


