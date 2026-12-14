-- Prove2me | Definitions.hex_29.hex_4f.Def_DSubmissionCubePlanStageLabelsKit
-- name    : DSubmissionCubePlanStageLabelsKit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:22:18.028013+00:00
-- url     : https://prove2.me/theorems/294fa013-095c-5438-aa1a-0cf11d2d3189
-- title:
--   D module Submission.Cube.PlanStageLabelsKit
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_fe.hex_b8.Def_DSubmissionCubePlanStageLabelsMath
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

/-! # Stage C4 (charged charts per label), the column tables as `Dry` derivations

On any bench `q` above `b1` (measure `small`), with the out-offset table `ooT` derivable,
the charged column words `chargedDstNat`, `chargedSrcNat`, `chirpNat` of label code `lab` and
query `j` are `Grain`s (bit by bit: `frmNat`, `encBit`, `symPos`, `symLet`, `outPos`, `xorN`),
and the tables `dstT` (a `tab`) and `srcT` (a `sow`, `sowG`) are `Dry`. Every bit position is
clamped below `2(m+a)` (`wbXG`: a column word has `2(m+a)` bits), every other word is below
`2^smallExp`.

Cube port of `Multiscale/PlanStageLabelsKit.lean` (credit to its authors). The generic `Multiscale.PlanStageEnds` row words (`G_eq`, `G_ite`, `G_mod2`, `frow_grain`) are imported unchanged. -/

namespace Cube.PlanStageLabels
open Multiscale
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Cube.PlannerSpec (b1 small smallExp Sh)
open Multiscale.PlannerSpec (finTab)
open Multiscale.ChartDigits
open Cube.PlanStageCodes (U Uq UqS scanI prmM rL dig bitN eqN eqN_eq eqN_le bitN_le)
open Cube.PlanStageCharged (Lk LG LS upG ZB ZS mG aG)
open Multiscale.PlanStageEnds (G_eq G_ite G_mod2 frow_grain)
open Multiscale.PlanCanParams (grain_sub grain_min sumG)

noncomputable section

/-! ## Scatter tables in the `Dry` layer -/

section Sow
variable {ι : Type} {b : Bench false ι} {S : ι → ℕ} {t : Ty}

theorem sowP {mm : Bool} {B S : ι → ℕ} {s : Ty} {x : ι → T s} {n : ι → ℕ} {v : ι → ℕ → ℕ × T t}
    (h : PolyCan mm B S s w x n)
    (hs : PolyCan mm (fun d : During n => B d.i) (fun d => S d.i) (p s w) (p w t)
      (fun d => (x d.i, d.j)) (fun d => v d.i d.j))
    (hc : Small B n) (hd : Small S n) :
    PolyCan mm B S s (a t) x (fun i => Tape.sow (n i) (n i) t.blank (v i)) := by
  obtain ⟨d, h⟩ := h
  obtain ⟨k, hs⟩ := hs
  exact PolyCan.of_can (Can.sow (uB := fun i _ => (S i + 2) ^ k) h h hs hc hc)
    (((((Small.poly S d).add (Small.poly S d)).add hd).add hd).add
      ((hd.mul (Small.poly S k)).mono fun _ => by simp))

theorem sowG {n : ι → ℕ} (h : b.Grain S n) (k : Small S n) (v : ι → ℕ → ℕ × T t)
    (g : (b.scan n).Dry (fun i => S i.i) (p w t) fun i => v i.i i.j) :
    b.Dry S (a t) fun i => Tape.sow (n i) (n i) t.blank (v i) :=
  sowP h.dry g h.small k

end Sow

/-! ## Bounds -/

abbrev H2 (k : ℕ) : ℕ := 2 * (WidthPlan.m k + WidthPlan.a k)

theorem H2_le (k : ℕ) : H2 k ≤ smallExp k := PlanStageEnds.ma_le k
theorem L_le (k : ℕ) : Lk k ≤ smallExp k := PlanStageEnds.L_le k
theorem rL_le (k p : ℕ) : rL k p ≤ smallExp k :=
  (PlanStageCodes.rL_le k p).trans (PlanStageEnds.lb_le k)
theorem pZ (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem oo_le (k p : ℕ) : oo k p ≤ WidthPlan.a k := by
  unfold oo ooT
  by_cases h : p < (Sh k).L
  · have e : (finTab (Sh k).L (Sh k).outOffset).look p 0 = (Sh k).outOffset ⟨p, h⟩ := by
      simp [finTab, Tape.look_tab, h]
    rw [e]
    have := (Sh k).outOffset_add_le_total ⟨p, h⟩
    show _ ≤ (Sh k).outTotal + ((Sh k).L - 1)
    omega
  · have e : (finTab (Sh k).L (Sh k).outOffset).look p 0 = 0 := by
      simp [finTab, Tape.look_tab, h]
    rw [e]; exact Nat.zero_le _

theorem oo_Z (k p : ℕ) : oo k p ≤ 2 ^ smallExp k :=
  (oo_le k p).trans ((show WidthPlan.a k ≤ smallExp k by have := PlanStageEnds.ma_le k; omega).trans (pZ _))

theorem LL_Z (k : ℕ) : Lk k * Lk k ≤ 2 ^ smallExp k := by
  have h1 : Lk k * Lk k ≤ 2 ^ Lk k * 2 ^ Lk k := Nat.mul_le_mul (pZ _) (pZ _)
  have h2 : 2 ^ Lk k * 2 ^ Lk k ≤ 2 ^ smallExp k := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold smallExp Lk; omega)
  omega

theorem P_le (k x : ℕ) (hx : x ≤ H2 k) : x + 1 + Lk k * Lk k ≤ 2 ^ smallExp k := by
  have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
  have h3 : Lk k + 1 ≤ 2 ^ Lk k := Nat.lt_two_pow_self
  have h4 : (Lk k + 1) * (Lk k + 1) ≤ 2 ^ Lk k * 2 ^ Lk k := Nat.mul_le_mul h3 h3
  have h5 : (x + 1) * ((Lk k + 1) * (Lk k + 1)) ≤ 2 ^ x * (2 ^ Lk k * 2 ^ Lk k) := Nat.mul_le_mul h1 h4
  have h6 : 2 ^ x * (2 ^ Lk k * 2 ^ Lk k) ≤ 2 ^ smallExp k := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by unfold smallExp Lk at *; unfold H2 at hx; omega)
  nlinarith

theorem dig_lt (k c p : ℕ) : dig k c p < 2 ^ rL k p := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem dig_Z (k c p : ℕ) : dig k c p ≤ 2 ^ smallExp k :=
  (dig_lt k c p).le.trans (Nat.pow_le_pow_right (by norm_num) (rL_le k p))

theorem wbit_min (x y Z : ℕ) (hx : x < 2 ^ Z) : wbit x (min y Z) = wbit x y := by
  rcases le_total y Z with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    unfold wbit
    rw [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by norm_num) h))]

theorem xorN_lt (r x y : ℕ) : xorN r x y < 2 ^ r :=
  PlanStageEnds.digits_lt _ (fun b => Nat.mod_lt _ (by norm_num)) _

theorem outPos_le (L : ℕ) (rr oo : ℕ → ℕ) (i : ℕ) : outPos L rr oo i ≤ L * L := by
  unfold outPos
  calc _ ≤ ∑ _p ∈ range L, L := sum_le_sum fun p hp => by
        have := mem_range.1 hp; split_ifs <;> omega
    _ = L * L := by simp

/-! ## Words on any bench above `b1` -/

section Kit
variable {κ : Type} {q : Bench false κ} {φ : κ → ℕ}

local notation "Gr" x => q.Grain (fun e => small (φ e)) x

theorem H2G (g : q.Instant b1 φ) : Gr fun e => H2 (φ e) := (Grain.wc 2).mul ((mG g).add (aG g))

/-- A bit at a bounded position. -/
theorem wbG (g : q.Instant b1 φ) {x y : κ → ℕ} (hx : Gr x) (hy : Gr y)
    (hyZ : ∀ e, y e ≤ smallExp (φ e)) : Gr fun e => wbit (x e) (y e) :=
  (hx.div (Grain.twoPow hy (ZS fun e => (hyZ e).trans (pZ _))
    (ZB g fun e => Nat.pow_le_pow_right (by norm_num) (hyZ e)))).residue (Grain.wc 2)

/-- A bit of a column word at any position. -/
theorem wbXG (g : q.Instant b1 φ) {x y : κ → ℕ} (hx : Gr x) (hxl : ∀ e, x e < 2 ^ H2 (φ e))
    (hy : Gr y) : Gr fun e => wbit (x e) (y e) :=
  (wbG g hx (grain_min hy (H2G g)) fun e => (min_le_right _ _).trans (H2_le _)).congr
    fun e => wbit_min _ _ _ (hxl e)

theorem ooG (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    {pv : κ → ℕ} (hp : Gr pv) : Gr fun e => oo (φ e) (pv e) :=
  ⟨Dry.look hO hp.dry, ZB g fun e => oo_Z _ _⟩

theorem rLG (g : q.Instant b1 φ) {pv : κ → ℕ} (hp : Gr pv) : Gr fun e => rL (φ e) (pv e) :=
  PlanStageCodes.rG g hp

theorem digG' (g : q.Instant b1 φ) {c pv : κ → ℕ} (hc : Gr c) (hp : Gr pv)
    (hpZ : ∀ e, pv e ≤ 2 ^ smallExp (φ e)) : Gr fun e => dig (φ e) (c e) (pv e) :=
  PlanStageCodes.digG g hc hp (ZS hpZ)

theorem xorG (g : q.Instant b1 φ) {r x y : κ → ℕ} (hr : Gr r) (hrZ : ∀ e, r e ≤ smallExp (φ e))
    (hx : Gr x) (hy : Gr y) : Gr fun e => xorN (r e) (x e) (y e) := by
  have g' := scanI g r
  have hj := chopG hr
  have hjZ : ∀ d : During r, d.j ≤ smallExp (φ d.i) := fun d => d.hj.le.trans (hrZ d.i)
  have t := ((wbG g' (upG hx) hj hjZ).add (wbG g' (upG hy) hj hjZ)).residue (Grain.wc 2)
  have tp := Grain.twoPow hj (ZS fun d => (hjZ d).trans (pZ _))
    (ZB g' fun d => Nat.pow_le_pow_right (by norm_num) (hjZ d))
  exact sumG hr (ZS fun e => (hrZ e).trans (pZ _))
    (fun e b => ((wbit (x e) b + wbit (y e) b) % 2) * 2 ^ b) (t.mul tp).dry
    (ZB g fun e => (xorN_lt _ _ _).le.trans (Nat.pow_le_pow_right (by norm_num) (hrZ e)))

theorem outPos_term (o i r pv : ℕ) :
    (if 1 - (1 - (if i < o then 1 else 0)) * (if i < o + (2 ^ r - 1) then 1 else 0) = 0 then pv else 0) =
      if o ≤ i ∧ i < o + (2 ^ r - 1) then pv else 0 := by
  by_cases h1 : i < o <;> by_cases h2 : i < o + (2 ^ r - 1) <;> simp [h1, h2]

/-- One summand of `outPos`, on the scan bench over `p < L`. -/
theorem outTermG (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    {iv : κ → ℕ} (hi : Gr iv) :
    (q.scan fun e => Lk (φ e)).Dry (fun d => small (φ d.i)) w fun d =>
      if oo (φ d.i) d.j ≤ iv d.i ∧ iv d.i < oo (φ d.i) d.j + (2 ^ rL (φ d.i) d.j - 1) then d.j else 0 := by
  have g' : (q.scan fun e => Lk (φ e)).Instant b1 fun d => φ d.i := scanI g _
  have hp : (q.scan fun e => Lk (φ e)).Grain (fun d => small (φ d.i)) During.j := chopG (LG g)
  have hO' : (q.scan fun e => Lk (φ e)).Dry (fun d => small (φ d.i)) (a w) fun d => ooT (φ d.i) :=
    Dry.transfer (S := fun e => small (φ e)) (f := During.i) hO (Instant.scan q fun e => Lk (φ e))
  have ho := ooG g' hO' hp
  have hr := rLG g' hp
  have tp : (q.scan fun e => Lk (φ e)).Grain (fun d => small (φ d.i)) fun d => 2 ^ rL (φ d.i) d.j :=
    Grain.twoPow hr (ZS fun d => (rL_le _ _).trans (pZ _))
      (ZB g' fun d => Nat.pow_le_pow_right (by norm_num) (rL_le _ _))
  have hi' : (q.scan fun e => Lk (φ e)).Grain (fun d => small (φ d.i)) fun d => iv d.i :=
    Grain.transfer (S := fun e => small (φ e)) (f := During.i) hi (Instant.scan q fun e => Lk (φ e))
  have c1 := hi'.cmp ho
  have c2 := hi'.cmp (ho.add (grain_sub tp (Grain.wc 1)))
  have t := G_ite (grain_sub (Grain.wc 1) ((grain_sub (Grain.wc 1) c1).mul c2)) hp (Grain.wc 0)
  exact (t.congr fun d => outPos_term _ _ _ _).dry

theorem outPosG (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    {iv : κ → ℕ} (hi : Gr iv) : Gr fun e => outPos (Lk (φ e)) (rL (φ e)) (oo (φ e)) (iv e) :=
  sumG (LG g) LS (fun e p => if oo (φ e) p ≤ iv e ∧ iv e < oo (φ e) p + (2 ^ rL (φ e) p - 1) then p else 0)
    (outTermG g hO hi) (ZB g fun e => (outPos_le _ _ _ _).trans (LL_Z _))

theorem symPos_val (L i : ℕ) (rr oo : ℕ → ℕ) :
    symPos L 0 rr oo i = if 1 - (if i < L - 1 then 1 else 0) = 0 then i + 1 else outPos L rr oo (i - (L - 1)) := by
  unfold symPos posK
  by_cases h : i < L - 1 <;> simp [h]

theorem symPos_le (L i : ℕ) (rr oo : ℕ → ℕ) : symPos L 0 rr oo i ≤ i + 1 + L * L := by
  have := outPos_le L rr oo (i - (L - 1))
  unfold symPos posK
  split_ifs <;> omega

theorem symPosG (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    {iv : κ → ℕ} (hi : Gr iv) : Gr fun e => symPos (Lk (φ e)) 0 (rL (φ e)) (oo (φ e)) (iv e) := by
  have L1 := grain_sub (LG g) (Grain.wc 1)
  exact (G_ite (grain_sub (Grain.wc 1) (hi.cmp L1)) (hi.add (Grain.wc 1))
    (outPosG g hO (grain_sub hi L1))).congr fun e => (symPos_val _ _ _ _).symm

theorem symLetG (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    {iv : κ → ℕ} (hi : Gr iv) : Gr fun e => symLet (Lk (φ e)) 0 (rL (φ e)) (oo (φ e)) (iv e) := by
  have L1 := grain_sub (LG g) (Grain.wc 1)
  exact (G_ite (grain_sub (Grain.wc 1) (hi.cmp L1)) (Grain.wc 0)
    (grain_sub (grain_sub hi L1) (ooG g hO (symPosG g hO hi)) |>.add (Grain.wc 1))).congr fun e => by
      unfold symLet
      by_cases h : iv e < Lk (φ e) - 1 <;> simp [h]

/-- The frame bit `frmNat` at the symbol `(P, l)`, half bits `wbit x (o + ·)`. -/
theorem frmG (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    (isDual : Bool) {lab bv x o P l : κ → ℕ} (hlab : Gr lab) (hb : Gr bv) (hx : Gr x)
    (hxl : ∀ e, x e < 2 ^ H2 (φ e)) (ho : Gr o) (hP : Gr P) (hPZ : ∀ e, P e ≤ 2 ^ smallExp (φ e))
    (hl : Gr l) :
    Gr fun e => frmNat (WidthPlan.m (φ e)) (Lk (φ e)) 0 isDual (rL (φ e)) (oo (φ e)) (dig (φ e) (lab e))
      (bv e) (fun c => wbit (x e) (o e + c)) (P e) (l e) := by
  have hv := digG' g hlab hP hPZ
  have e1 := G_eq hv hl
  -- the inside sum
  have L1 := grain_sub (LG g) (Grain.wc 1)
  have g' := scanI g fun e => Lk (φ e) - 1
  have hk := chopG L1
  have fr := frow_grain (b := q.scan fun e => Lk (φ e) - 1) isDual (upG hP) hk
  have zb := wbXG g' (upG hx) (fun d => hxl d.i) ((upG ho).add ((upG (mG g)).add hk))
  have hsum := sumG L1 ((LS (f := φ)).mono fun e => Nat.sub_le _ _)
    (fun e k => frow 0 isDual (P e) k * wbit (x e) (o e + (WidthPlan.m (φ e) + k))) (fr.mul zb).dry
    (ZB g fun e => by
      have h1 : ∑ k ∈ range (Lk (φ e) - 1), frow 0 isDual (P e) k * wbit (x e) (o e + (WidthPlan.m (φ e) + k)) ≤
          ∑ _k ∈ range (Lk (φ e) - 1), 1 := sum_le_sum fun k _ => by
        have : frow 0 isDual (P e) k ≤ 1 := PlanStageEnds.frow_le _ _ _
        have := wbit_lt (x e) (o e + (WidthPlan.m (φ e) + k))
        nlinarith
      simp only [sum_const, card_range, smul_eq_mul, mul_one] at h1
      have := L_le (φ e); have := pZ (smallExp (φ e)); omega)
  -- the out coordinate
  have hxr := xorG g (rLG g hP) (fun e => rL_le _ _) hl hv
  have idx := (mG g).add (L1.add ((ooG g hO hP).add (grain_sub hxr (Grain.wc 1))))
  have zo := wbXG g hx hxl (ho.add idx)
  have e2 := G_eq hl hv
  have br := G_ite (grain_sub (Grain.wc 1) e2) hsum zo
  exact (G_mod2 ((hb.mul e1).add br)).congr fun e => by
    unfold frmNat
    by_cases h : l e = dig (φ e) (lab e) (P e)
    · simp [h]
    · simp [h, Ne.symm h]

theorem ite01 {α : Type} (P : Prop) [Decidable P] (x y : α) :
    (if (1 - if P then 1 else 0) = 0 then x else y) = if P then x else y := by
  by_cases h : P <;> simp [h]

/-- The half bit `encBit`, half bits `wbit x (os + ·)` and `wbit x (of + ·)`. -/
theorem encG (g : q.Instant b1 φ) (hO : q.Dry (fun e => small (φ e)) (a w) fun e => ooT (φ e))
    (isDual : Bool) {lab x os of j c : κ → ℕ} (hlab : Gr lab) (hx : Gr x)
    (hxl : ∀ e, x e < 2 ^ H2 (φ e)) (hos : Gr os) (hof : Gr of) (hj : Gr j) (hc : Gr c)
    (hcZ : ∀ e, c e ≤ H2 (φ e)) :
    Gr fun e => encBit (WidthPlan.m (φ e)) (Lk (φ e)) 0 (j e) isDual (rL (φ e)) (oo (φ e))
      (dig (φ e) (lab e)) (fun c => wbit (x e) (os e + c)) (fun c => wbit (x e) (of e + c)) (c e) := by
  have hm := mG g
  have zfj := wbXG g hx hxl (hof.add hj)
  have f0 := frmG g hO isDual hlab zfj hx hxl hof (Grain.wc 0) (fun e => Nat.zero_le _) (Grain.wc 0)
  have zs := wbXG g hx hxl (hos.add hc)
  have hcZ' : ∀ e, c e ≤ smallExp (φ e) := fun e => (hcZ e).trans (H2_le _)
  have cm := grain_sub hc hm
  have sp := symPosG g hO cm
  have f1 := frmG g hO isDual hlab zfj hx hxl hof sp (fun e => by
      have := symPos_le (Lk (φ e)) (c e - WidthPlan.m (φ e)) (rL (φ e)) (oo (φ e))
      have := P_le (φ e) (c e - WidthPlan.m (φ e)) ((Nat.sub_le _ _).trans (hcZ e))
      omega) (symLetG g hO cm)
  have inner := G_ite (grain_sub (Grain.wc 1) (G_eq hc hj)) f0 zs
  exact (G_ite (grain_sub (Grain.wc 1) (hc.cmp hm)) inner f1).congr fun e => by
    unfold encBit
    simp only [ite01]

end Kit

end

end Cube.PlanStageLabels


