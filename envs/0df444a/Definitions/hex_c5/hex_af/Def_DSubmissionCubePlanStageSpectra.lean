-- Prove2me | Definitions.hex_c5.hex_af.Def_DSubmissionCubePlanStageSpectra
-- name    : DSubmissionCubePlanStageSpectra
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:09:08.470241+00:00
-- url     : https://prove2.me/theorems/c5afec5b-58d9-50dc-941d-857638aa43dc
-- title:
--   D module Submission.Cube.PlanStageSpectra
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_d0.hex_94.Def_DSubmissionCubePlanStageSpectraBounds
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_08.hex_37.Def_DSubmissionMultiscalePlanStageSpectraValue
import Definitions.hex_8a.hex_21.Def_DSubmissionMultiscalePlanStageSpectraBits
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false

/-! # Stage 9 of the planner: Walsh spectra of the free masks (work item C2)

`stage_spectra : b8.Dry small TSpec spectra`, the statement of `Cube.PlannerSpec.stage_spectra`.

The derivation (helpers `PlanStageSpectraBits`, `…Kernel`, `…Value`, `…Grain`, `…Bounds`):
* `P(D) = 2^{-(L-1)} · Ŵ[idx D]`, where `Ŵ` is the Walsh transform of the indicator of the
  chosen sets on `2^L` points (`P_eq`); the indicator is a word formula (`chosenW`) and `Ŵ` is
  the butterfly `AdaptiveSignedRoutingRAM.Butterfly.direct` (`direct_ok`);
* per key `e < nK`: the mask tape on `2^ell` local words is `-P(D)` on the kernel and `0`
  elsewhere, the kernel being decided by the word sums `supBad`, `blkBad` over the parameter
  tables, the key encoding and the bank (`kernel_iff`, coset coordinates); its butterfly is the
  Walsh spectrum of `maskOf` (`spectrum_eq`), scaled by the numeral `(2^ell)⁻¹`.
Every value is recomputed where it is used (`Dry` composes freely); all loop counts and words
are bounded by `2^(2·labelBits) ≤ small`.

Cube port of `Multiscale/PlanStageSpectra.lean` (credit to its authors). The generic stages
(`butterflyG`, `invPowG`, `negD`, `maskG`, `outG`) are copied verbatim; the width-`k` part reads
the cube plan (`Cube.PlannerSpec`, cube `b8`) and the cube read-backs
`Cube.PlanStageParams.rN_eq`, `blkN_eq`. -/

namespace Cube.PlanStageSpectra
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open Bench Cube.WidthPlan Cube.PlannerSpec Multiscale.PlanStageSpectra
open Multiscale (Shape)
open Multiscale.PlannerSpec (finTab maskCode can_of_prog TCodes TKeys TTrees TVol TEnds TRoutes TSpec KeyEnc)
open Multiscale.PlanCanParams (grain_lift grain_sub)
open AdaptiveDFT AdaptiveDFT.AdaptiveSignedRoutingRAM
noncomputable section

/-! ## Generic stages -/

section Generic
variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}

/-- The butterfly `direct` with stride `1`: `iterLayers 1 v n`. -/
theorem butterflyG {v : ι → Tape ℂ} {n : ι → ℕ} (hv : b.Dry S (a sc) v) (hn : b.Grain S n)
    (hlS : Small S fun i => (v i).len) (hnS : Small S n)
    (hlB : Small b.size fun i => (v i).len) (hpB : Small b.size fun i => 2 ^ n i) :
    b.Dry S (a sc) fun i => Butterfly.iterLayers 1 (v i) (n i) := by
  have hin : b.Dry S (Butterfly.DirectInput .scalar) fun i => (n i, (1, v i)) :=
    Dry.pair hn.dry (Dry.pair (Dry.wc 1) hv)
  have hg := can_of_prog (s := Butterfly.DirectInput .scalar) (t := a sc) b.size
    (fun i => (n i, (1, v i))) (fun i => Butterfly.iterLayers 1 (v i) (n i))
    (fun i => (v i).len * n i + (v i).len + n i) (fun i => (v i).len + 2 ^ n i + n i + 4)
    Butterfly.direct 96
    (((hlB.add hpB).add (hpB.add (Small.const _ 4))).mono fun i => by
      have : n i < 2 ^ n i := Nat.lt_two_pow_self; omega)
    fun i => (Butterfly.direct_ok .scalar 1 (v i) (n i)).mono (le_of_eq (by ring)) (by rw [one_mul])
  exact PolyCan.pipe hin (PolyCan.of_can hg (((hlS.mul hnS).add hlS).add hnS))

/-- The complex numeral `(2^n)⁻¹`. -/
theorem invPowG {n : ι → ℕ} (hn : b.Grain S n) (hnS : Small S n) (hpS : Small S fun i => 2 ^ n i)
    (hpB : Small b.size fun i => 2 ^ n i) : b.Dry S sc fun i => ((2 : ℂ) ^ n i)⁻¹ := by
  have h := numeralG (Grain.twoPow hn hnS hpB) hpS
  exact Dry.congr (PolyCan.inv h fun i => by simp) fun i => by push_cast; rfl

theorem negD {x : ι → ℂ} (h : b.Dry S sc x) : b.Dry S sc fun i => -x i :=
  Dry.congr (PolyCan.sub (PolyCan.zero (cl := .scalar)) h) fun i => zero_sub _

/-- The mask tape of a key: `coef` where the kernel word sums vanish. -/
theorem maskG (Λ : ι → ℕ) (hΛS : Small S Λ) (hΛB : Small b.size fun i => 2 ^ Λ i)
    {L d dm ell : ι → ℕ} {rT oT bT kT dT : ι → Tape ℕ}
    {bankT : ι → Tape (Tape (Tape ℕ × Tape ℕ))} {stT : ι → Tape (ℕ × ℕ × ℕ)} {coef : ι → ℂ}
    (hT : Tables (b := b) (S := S) Λ L rT oT bT kT) (hdT : b.Dry S (a w) dT)
    (hdle : ∀ i p, (dT i).look p 0 ≤ Λ i) (hdm : b.Grain S dm) (hell : b.Grain S ell)
    (hellΛ : ∀ i, ell i ≤ Λ i) (hd : b.Grain S d) (hdS : Small S d)
    (hbank : b.Dry S (a (a (p (a w) (a w)))) bankT) (hst : b.Dry S (a (p w (p w w))) stT)
    (Φ : ι → ℕ) (hΦS : Small S Φ) (hΦB : Small b.size Φ)
    (hFlen : ∀ i blk, (Fsel (bankT i) (stT i) blk).len ≤ Φ i)
    (hFc : ∀ i blk j, (Fsel (bankT i) (stT i) blk).look j 0 < 2 ^ Λ i)
    (hcoef : b.Dry S sc coef) (hpS : Small S fun i => 2 ^ ell i) :
    b.Dry S (a sc) fun i => maskTape (L i) (d i) (dm i) (ell i) (fun p => (rT i).look p 0)
      (fun p => (oT i).look p 0) (fun p => (bT i).look p 0) (fun p => (dT i).look p 0)
      (fun p => (kT i).look p 0) (fsel (stT i)) (Fsel (bankT i) (stT i)) (coef i) := by
  have hpB : Small b.size fun i => 2 ^ ell i :=
    hΛB.mono fun i => Nat.pow_le_pow_right (by norm_num) (hellΛ i)
  have hn := Grain.twoPow hell (hΛS.mono hellΛ) hpB
  have hl := lift_Λ Λ hΛS hΛB (fun i => 2 ^ ell i)
  have hj : (b.scan fun i => 2 ^ ell i).Grain (fun e => S e.i) During.j := chopG hn
  have hT' := hT.lift fun i => 2 ^ ell i
  have hsup := supBadG (fun e : During (fun i => 2 ^ ell i) => Λ e.i) hl.1 hl.2 hT'
    (Dry.transfer hdT (Instant.scan b _)) (fun e p => hdle e.i p) (grain_lift hdm) (grain_lift hell)
    (fun e => hellΛ e.i) hj
  have hblk := blkBadG (fun e : During (fun i => 2 ^ ell i) => Λ e.i) hl.1 hl.2 hT'
    (Dry.transfer hdT (Instant.scan b _)) (fun e p => hdle e.i p) (grain_lift hdm) (grain_lift hell)
    (fun e => hellΛ e.i) hj (grain_lift hd) (hdS.reindex _) (Dry.transfer hbank (Instant.scan b _))
    (Dry.transfer hst (Instant.scan b _)) (fun e => Φ e.i) (hΦS.reindex _) (hΦB.reindex _)
    (fun e blk => hFlen e.i blk) (fun e blk j => hFc e.i blk j)
  exact arrayG hn hpS (fun i x =>
      if supBad (L i) (dm i) (ell i) x (fun p => (rT i).look p 0) (fun p => (dT i).look p 0)
          (fun p => (kT i).look p 0) +
        blkBad (L i) (d i) (dm i) (ell i) x (fun p => (rT i).look p 0) (fun p => (oT i).look p 0)
          (fun p => (bT i).look p 0) (fun p => (dT i).look p 0) (fun p => (kT i).look p 0)
          (fsel (stT i)) (Fsel (bankT i) (stT i)) = 0 then coef i else 0)
    (Dry.branch (hsup.add hblk).dry (Dry.transfer hcoef (Instant.scan b _))
      (PolyCan.zero (cl := .scalar)))

/-- The scaled spectrum `[H[l] · (2^ell)⁻¹ | l < 2^ell]`. -/
theorem outG {H : ι → Tape ℂ} {ell : ι → ℕ} (hH : b.Dry S (a sc) H) (hell : b.Grain S ell)
    (hellS : Small S ell) (hpS : Small S fun i => 2 ^ ell i) (hpB : Small b.size fun i => 2 ^ ell i) :
    b.Dry S (a sc) fun i => Tape.tab (2 ^ ell i) fun l => (H i).look l 0 * ((2 : ℂ) ^ ell i)⁻¹ := by
  have hn := Grain.twoPow hell hellS hpB
  have hj : (b.scan fun i => 2 ^ ell i).Grain (fun e => S e.i) During.j := chopG hn
  have hinv := invPowG (b := b.scan fun i => 2 ^ ell i) (grain_lift hell) (hellS.reindex _)
    (hpS.reindex _) (hpB.reindex _)
  have hlk := Dry.look (Dry.transfer hH (Instant.scan b _)) hj.dry
  exact arrayG hn hpS (fun i l => (H i).look l 0 * ((2 : ℂ) ^ ell i)⁻¹)
    (Dry.congr (Dry.mul hinv hlk) fun e => mul_comm _ _)

end Generic

/-! ## The width-`k` tables and their read-backs -/

def rTk (k : ℕ) : Tape ℕ := Tape.tab (Sh k).L (Cube.PlannerSpec.rN k)
def bTk (k : ℕ) : Tape ℕ := Tape.tab (Sh k).L (Cube.PlannerSpec.blkN k)
def oTk (k : ℕ) : Tape ℕ := finTab (Sh k).L (Sh k).off

def stK (k e : ℕ) : Tape (ℕ × ℕ × ℕ) := Multiscale.PlanCanList.ofList (0, 0, 0) ((Sh k).keyStates (key k e))
def dTK (k e : ℕ) : Tape ℕ := finTab (Sh k).L ((Sh k).dOff (key k e))
def kTK (k e : ℕ) : Tape ℕ :=
  finTab (Sh k).L fun p => (Binary.bits ((Sh k).r p)).loc (((Bk k).keyColouring (key k e)).form p)

/-- The Walsh transform of the chosen-set indicator. -/
def CSk (k : ℕ) : Tape ℂ := chosenSpec (Sh k).L 0 fun p => (rTk k).look p 0

def coefK (k e : ℕ) : ℂ :=
  -(((2 : ℂ) ^ ((Sh k).L - 1))⁻¹ * (CSk k).look (idxN (Sh k).L (maskCode (key k e).D)) 0)

def maskK (k e : ℕ) : Tape ℂ :=
  maskTape (Sh k).L (Sh k).d (maskCode (key k e).D) ((Sh k).ell (key k e)) (fun p => (rTk k).look p 0)
    (fun p => (oTk k).look p 0) (fun p => (bTk k).look p 0) (fun p => (dTK k e).look p 0)
    (fun p => (kTK k e).look p 0) (fsel (stK k e)) (Fsel (codes k).2 (stK k e)) (coefK k e)

def outK (k e : ℕ) : Tape ℂ :=
  Tape.tab (2 ^ (Sh k).ell (key k e)) fun l =>
    (Butterfly.iterLayers 1 (maskK k e) ((Sh k).ell (key k e))).look l 0 *
      ((2 : ℂ) ^ (Sh k).ell (key k e))⁻¹

theorem finTab_look' (n : ℕ) (g : Fin n → ℕ) (p : ℕ) (h : p < n) : (finTab n g).look p 0 = g ⟨p, h⟩ := by
  simp [finTab, Tape.look_tab, h]

theorem finTab_ge' (n : ℕ) (g : Fin n → ℕ) (p : ℕ) (h : ¬ p < n) : (finTab n g).look p 0 = 0 := by
  simp [finTab, Tape.look_tab, h]

theorem finTab_le (n : ℕ) (g : Fin n → ℕ) (B : ℕ) (hg : ∀ q, g q ≤ B) (p : ℕ) :
    (finTab n g).look p 0 ≤ B := by
  by_cases h : p < n
  · rw [finTab_look' n g p h]; exact hg _
  · rw [finTab_ge' n g p h]; exact Nat.zero_le _

theorem rTk_look (k p : ℕ) (h : p < (Sh k).L) : (rTk k).look p 0 = (Sh k).r ⟨p, h⟩ := by
  simp only [rTk, Tape.look_tab, h, ↓reduceIte]; exact Cube.PlanStageParams.rN_eq k ⟨p, h⟩

theorem rTk_ge (k p : ℕ) (h : ¬ p < (Sh k).L) : (rTk k).look p 0 = 0 := by
  simp [rTk, Tape.look_tab, h]

theorem bTk_look (k p : ℕ) (h : p < (Sh k).L) : (bTk k).look p 0 = (Sh k).blk ⟨p, h⟩ := by
  simp only [bTk, Tape.look_tab, h, ↓reduceIte]; exact Cube.PlanStageParams.blkN_eq k ⟨p, h⟩

theorem hor_k (k p : ℕ) : (oTk k).look p 0 + (rTk k).look p 0 ≤ lb k := by
  by_cases h : p < (Sh k).L
  · rw [oTk, finTab_look' _ _ _ h, rTk_look k p h]; exact off_add_le _ _
  · rw [oTk, finTab_ge' _ _ _ h, rTk_ge k p h]; exact Nat.zero_le _

theorem rT_le (k p : ℕ) : (rTk k).look p 0 ≤ lb k := (Nat.le_add_left _ _).trans (hor_k k p)

theorem kT_le (k e p : ℕ) : (kTK k e).look p 0 ≤ 2 ^ lb k :=
  finTab_le _ _ _ (fun q => ((loc_lt _ _).le.trans
    (Nat.pow_le_pow_right (by norm_num) (r_le_lb _ q)))) p

theorem dT_le (k e p : ℕ) : (dTK k e).look p 0 ≤ lb k :=
  finTab_le _ _ _ (fun q => (dOff_le_ell _ _ q).trans (ell_le_lb _ _)) p

theorem coefK_eq (k e : ℕ) :
    coefK k e = -((Multiscale.ChargedMask.P (Sh k).r (Sh k).p₀ (key k e).D : ℚ) : ℂ) := by
  rw [P_eq (Sh k) (fun p => (rTk k).look p 0) (rTk_look k)]; rfl

theorem ell_eq (k e : ℕ) : ell k e = (Sh k).ell (key k e) := rfl

theorem out_entry (k e l : ℕ) (hl : l < 2 ^ (Sh k).ell (key k e)) :
    (Butterfly.iterLayers 1 (maskK k e) ((Sh k).ell (key k e))).look l 0 =
      AdaptiveLinearCover.walsh ((Sh k).maskOf (Bk k) (key k e)) (Shape.unpackLocal ((Sh k).ell (key k e)) l) := by
  have hsp := spectrum_eq (Bk k) (key k e) (fun p => (rTk k).look p 0) (fun p => (oTk k).look p 0)
    (fun p => (bTk k).look p 0) (fun p => (dTK k e).look p 0) (fsel (stK k e))
    (Fsel (codes k).2 (stK k e)) (rTk_look k) (fun p h => finTab_look' _ _ p h) (bTk_look k)
    (fun p h => finTab_look' _ _ p h) (fun i hi => Fsel_eq k (key k e) i hi)
    (fun i hi => fsel_eq k (key k e) i hi) (fun p => (kTK k e).look p 0)
    (fun p h => finTab_look' _ _ p h) l hl
  have hm : maskK k e = maskTape (Sh k).L (Sh k).d (maskCode (key k e).D) ((Sh k).ell (key k e))
      (fun p => (rTk k).look p 0) (fun p => (oTk k).look p 0) (fun p => (bTk k).look p 0)
      (fun p => (dTK k e).look p 0) (fun p => (kTK k e).look p 0) (fsel (stK k e))
      (Fsel (codes k).2 (stK k e)) (-((Multiscale.ChargedMask.P (Sh k).r (Sh k).p₀ (key k e).D : ℚ) : ℂ)) := by
    unfold maskK; rw [coefK_eq]
  rw [hm]; exact hsp

/-- The spectra table, entry by entry. -/
theorem spectra_eq (k : ℕ) : spectra k = Tape.tab (nK k) (outK k) := by
  unfold spectra
  refine Multiscale.PlanCanList.tab_congr fun e _ => ?_
  unfold outK
  refine Multiscale.PlanCanList.tab_congr fun l hl => ?_
  rw [div_eq_mul_inv]
  exact congrArg (· * ((2 : ℂ) ^ ell k e)⁻¹) (out_entry k e l hl).symm

/-! ## Bounds in both measures -/

theorem hΛS8 : Small small lb :=
  (small_both lb 1 fun k => by have := lb_lt k; have := pow_lb_le k; omega).1

theorem hΛB8 : Small (fun k : ℕ => 2 ^ k) fun k => 2 ^ lb k :=
  (powlb 1).mono fun k => by rw [one_mul]

theorem hpowS8 : Small small fun k => 2 ^ lb k :=
  (small_both _ 1 fun k => by have := pow_lb_le k; omega).1

theorem bothL : Small small (fun k => (Sh k).L) ∧ Small (fun k : ℕ => 2 ^ k) fun k => (Sh k).L :=
  small_both _ 1 fun k => by have := L_le_lb k; have := lb_lt k; have := pow_lb_le k; omega

theorem bothD : Small small (fun k => (Sh k).d) ∧ Small (fun k : ℕ => 2 ^ k) fun k => (Sh k).d :=
  small_both _ 1 fun k => by have := d_le_lb k; have := lb_lt k; have := pow_lb_le k; omega

theorem bothK : Small small nK ∧ Small (fun k : ℕ => 2 ^ k) nK :=
  small_both _ 1 fun k => by have := nK_le k; omega

theorem bothΦ : Small small Φ ∧ Small (fun k : ℕ => 2 ^ k) Φ :=
  small_both _ 2 fun k => by have := Φ_le k; omega

theorem bothPL : Small small (fun k => 2 ^ (Sh k).L) ∧ Small (fun k : ℕ => 2 ^ k) fun k => 2 ^ (Sh k).L :=
  small_both _ 1 fun k => by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (L_le_lb k); have := pow_lb_le k; omega

/-! ## Reads on `b8` -/

theorem hPar : b8.Moves (fun _ => 0) Multiscale.PlanCanParams.Out params :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst
    (envNow b8))))))))

theorem hCodes : b8.Moves (fun _ => 0) TCodes codes :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b8)))))))

theorem inst83 : b8.Instant b3 fun k => k :=
  Instant.next (Instant.extend (t := TRoutes) b7 freeRoutes)
    (Instant.next (Instant.extend (t := TEnds) b6 freeEnds)
      (Instant.next (Instant.extend (t := TVol) b5 vtapes)
        (Instant.next (Instant.extend (t := TRanks) b4 ranks) (Instant.extend (t := TTrees) b3 trees))))

theorem hKeys : b8.Moves (fun _ => 0) TKeys keyTab :=
  Moves.transfer (cherry (t := TKeys) b2 keyTab) inst83

theorem keys_len (k : ℕ) : (keyTab k).1.len = nK k := rfl

theorem gL : b8.Grain small fun k => (Sh k).L :=
  (⟨Moves.fst (Moves.snd (Moves.fst hPar)), bothL.2⟩ : b8.Nick fun k => (Sh k).L).grain small

theorem gD : b8.Grain small fun k => (Sh k).d :=
  (⟨Moves.snd (Moves.snd (Moves.fst hPar)), bothD.2⟩ : b8.Nick fun k => (Sh k).d).grain small

theorem gK : b8.Grain small nK :=
  (Nick.congr (⟨Moves.len (Moves.fst hKeys) (bothK.2.mono fun k => le_of_eq (keys_len k)),
    bothK.2.mono fun k => le_of_eq (keys_len k)⟩ : b8.Nick fun k => (keyTab k).1.len) keys_len).grain small

theorem rT_dry : b8.Dry small (a w) rTk :=
  Moves.dunes (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.fst (Moves.snd hPar)))))) small

theorem bT_dry : b8.Dry small (a w) bTk :=
  Moves.dunes (Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.fst (Moves.snd hPar)))))) small

theorem oT_dry : b8.Dry small (a w) oTk := Moves.dunes (Moves.fst (Moves.fst hCodes)) small

theorem bank_dry : b8.Dry small (a (a (p (a w) (a w)))) fun k => (codes k).2 :=
  Moves.dunes (Moves.snd hCodes) small

/-- The chosen-set indicator. -/
theorem CT_dry : b8.Dry small (a sc) fun k => chosenTape (Sh k).L 0 fun p => (rTk k).look p 0 := by
  have hn := Grain.twoPow gL bothL.1 bothPL.2
  have hl := lift_Λ (b := b8) lb hΛS8 hΛB8 (fun k => 2 ^ (Sh k).L)
  have hw := chosenWG (fun e : During (fun k => 2 ^ (Sh k).L) => lb e.i) hl.1 hl.2 (grain_lift gL)
    (fun e => L_le_lb e.i) (Dry.transfer rT_dry (Instant.scan b8 _)) (fun e p => rT_le e.i p)
    (chopG hn) (Grain.wc 0)
  have body : (b8.scan fun k => 2 ^ (Sh k).L).Dry (fun e => small e.i) sc fun e =>
      if chosenW (Sh e.i).L 0 e.j (fun p => (rTk e.i).look p 0) = 0 then (0 : ℂ) else 1 :=
    Dry.branch hw.dry (PolyCan.zero (cl := .scalar)) Dry.one
  exact arrayG (t := sc) hn bothPL.1
    (fun k x => if chosenW (Sh k).L 0 x (fun p => (rTk k).look p 0) = 0 then (0 : ℂ) else 1) body

theorem CS_dry : b8.Dry small (a sc) CSk :=
  butterflyG CT_dry gL (bothPL.1.mono fun k => by rw [chosenTape_len, mul_one]) bothL.1
    (bothPL.2.mono fun k => by rw [chosenTape_len, mul_one]) bothPL.2

/-! ## One key: the scan over `e < nK` -/

abbrev Q : Bench false (During nK) := b8.scan nK
abbrev SQ : During nK → ℕ := fun d => small d.i

theorem toQ {t : Ty} {x : ℕ → T t} (h : b8.Dry small t x) : Q.Dry SQ t fun d => x d.i :=
  Dry.transfer (f := During.i) h (Instant.scan b8 nK)

theorem enc_dm (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).1.1 = maskCode σ.D := rfl
theorem enc_ell (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).1.2.2 = (Sh k).ell σ := rfl
theorem enc_st (k : ℕ) (σ : (Sh k).Key) :
    (keyEnc k σ).2.1 = Multiscale.PlanCanList.ofList (0, 0, 0) ((Sh k).keyStates σ) := rfl
theorem enc_dT (k : ℕ) (σ : (Sh k).Key) :
    (keyEnc k σ).2.2.2.1.2.2 = finTab (Sh k).L ((Sh k).dOff σ) := rfl
theorem enc_kT (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).2.2.2.2.1 =
    finTab (Sh k).L fun p => (Binary.bits ((Sh k).r p)).loc (((Bk k).keyColouring σ).form p) := rfl

theorem hΛSQ : Small SQ fun d : During nK => lb d.i := hΛS8.reindex _
theorem hΛBQ : Small Q.size fun d : During nK => 2 ^ lb d.i := hΛB8.reindex _

theorem encQ : Q.Dry SQ KeyEnc fun d => keyEnc d.i (key d.i d.j) :=
  Dry.congr (Dry.look (toQ (Moves.dunes (Moves.fst hKeys) small)) (chopG gK).dry)
    fun d => key_enc d.i d.j d.hj

theorem dmQ : Q.Grain SQ fun d => maskCode (key d.i d.j).D :=
  ⟨Dry.congr (Dry.fst (Dry.fst encQ)) fun d => enc_dm d.i (key d.i d.j), hΛBQ.mono fun d => (maskCode_lt' _).le.trans
    (Nat.pow_le_pow_right (by norm_num) (L_le_lb d.i))⟩

theorem ellQ : Q.Grain SQ fun d => (Sh d.i).ell (key d.i d.j) :=
  ⟨Dry.congr (Dry.snd (Dry.snd (Dry.fst encQ))) fun d => enc_ell d.i (key d.i d.j),
    hΛBQ.mono fun d => (ell_le_lb _ _).trans (lb_lt d.i).le⟩

theorem ell_leQ (d : During nK) : (Sh d.i).ell (key d.i d.j) ≤ lb d.i := ell_le_lb _ _

theorem ellSQ : Small SQ fun d => (Sh d.i).ell (key d.i d.j) := hΛSQ.mono ell_leQ

theorem powSQ : Small SQ fun d => 2 ^ (Sh d.i).ell (key d.i d.j) :=
  (hpowS8.reindex During.i).mono fun d => Nat.pow_le_pow_right (by norm_num) (ell_leQ d)

theorem powBQ : Small Q.size fun d => 2 ^ (Sh d.i).ell (key d.i d.j) :=
  hΛBQ.mono fun d => Nat.pow_le_pow_right (by norm_num) (ell_leQ d)

theorem stQ : Q.Dry SQ (a (p w (p w w))) fun d => stK d.i d.j :=
  Dry.congr (Dry.fst (Dry.snd encQ)) fun d => enc_st d.i (key d.i d.j)

theorem dTQ : Q.Dry SQ (a w) fun d => dTK d.i d.j :=
  Dry.congr (Dry.snd (Dry.snd (Dry.fst (Dry.snd (Dry.snd (Dry.snd encQ))))))
    fun d => enc_dT d.i (key d.i d.j)

theorem kTQ : Q.Dry SQ (a w) fun d => kTK d.i d.j :=
  Dry.congr (Dry.fst (Dry.snd (Dry.snd (Dry.snd (Dry.snd encQ))))) fun d => enc_kT d.i (key d.i d.j)

theorem tabQ : Tables (b := Q) (S := SQ) (fun d => lb d.i) (fun d => (Sh d.i).L) (fun d => rTk d.i)
    (fun d => oTk d.i) (fun d => bTk d.i) (fun d => kTK d.i d.j) :=
  ⟨grain_lift gL, fun d => L_le_lb d.i, toQ rT_dry, toQ oT_dry, toQ bT_dry,
    fun d p => hor_k d.i p, kTQ, fun d p => kT_le d.i d.j p⟩

theorem coefQ : Q.Dry SQ sc fun d => coefK d.i d.j := by
  have hL1 : Q.Grain SQ fun d => (Sh d.i).L - 1 := grain_sub (grain_lift gL) (Grain.wc 1)
  have hinv := invPowG hL1 ((bothL.1.reindex During.i).mono fun d => Nat.sub_le _ _)
    ((bothPL.1.reindex During.i).mono fun d => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    ((bothPL.2.reindex During.i).mono fun d => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hidx := idxG (fun d : During nK => lb d.i) hΛSQ hΛBQ (grain_lift gL) (fun d => L_le_lb d.i) dmQ
  have hlk := Dry.look (toQ CS_dry) hidx.dry
  exact negD (Dry.mul hinv hlk)

theorem maskQ : Q.Dry SQ (a sc) fun d => maskK d.i d.j :=
  maskG (fun d : During nK => lb d.i) hΛSQ hΛBQ tabQ dTQ (fun d p => dT_le d.i d.j p) dmQ ellQ
    ell_leQ (grain_lift gD) (bothD.1.reindex _) (toQ bank_dry) stQ
    (fun d => Φ d.i) (bothΦ.1.reindex _) (bothΦ.2.reindex _) (fun d blk => Fsel_len d.i _ blk)
    (fun d blk j => Fsel_code d.i _ blk j) coefQ powSQ

theorem HQ : Q.Dry SQ (a sc) fun d =>
    Butterfly.iterLayers 1 (maskK d.i d.j) ((Sh d.i).ell (key d.i d.j)) :=
  butterflyG maskQ ellQ powSQ ellSQ powBQ powBQ

theorem outQ : Q.Dry SQ (a sc) fun d => outK d.i d.j := outG HQ ellQ ellSQ powSQ powBQ

/-- **Stage 9 (spectra)**, `Cube.PlannerSpec.stage_spectra`. -/
theorem stage_spectra : b8.Dry small TSpec spectra :=
  Dry.congr (arrayG gK bothK.1 outK outQ) fun k => (spectra_eq k).symm

end
end Cube.PlanStageSpectra


