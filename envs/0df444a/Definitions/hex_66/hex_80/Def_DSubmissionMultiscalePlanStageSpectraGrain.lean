-- Prove2me | Definitions.hex_66.hex_80.Def_DSubmissionMultiscalePlanStageSpectraGrain
-- name    : DSubmissionMultiscalePlanStageSpectraGrain
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:29:41.032433+00:00
-- url     : https://prove2.me/theorems/66809138-4da2-5d28-8b9f-2339da6faaa6
-- title:
--   D module Submission.Multiscale.PlanStageSpectraGrain
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_08.hex_37.Def_DSubmissionMultiscalePlanStageSpectraValue
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false

/-! # `Dry`-layer derivations of the spectra formulas (work item C2, helper)

Generic derivations, on any bench, of the word formulas of `PlanStageSpectraKernel` and
`PlanStageSpectraValue` (`nzN`, `dotN`, `supBad`, `sepBad`, `hitN`, `blkBad`, `omN`,
`chosenW`, `idxN`) and of small complex numerals (`numeralG`). The tables `r, off, blk, dOff`,
the key states and the bank are read from tapes. A bound `Λ` (with `Small S Λ` and
`Small size 2^Λ`) dominates every bit position; `Φ` dominates the bank lengths. -/

namespace Multiscale.PlanStageSpectra
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open Bench
open Multiscale.ChartDigits (wbit wbit_lt)
open Multiscale.PlanCanParams (grain_lift grain_sub sumG)
open Multiscale.PlanCanList (findD_grain)
noncomputable section

variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}

theorem sum_bits_le (n : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 1) : ∑ j ∈ range n, f j ≤ n := by
  calc ∑ j ∈ range n, f j ≤ ∑ _j ∈ range n, 1 := sum_le_sum fun j _ => hf j
    _ = n := by simp

theorem ltW_le (x y : ℕ) : ltW x y ≤ 1 := by unfold ltW; split <;> omega

/-! ## Primitive words -/

theorem ltG {x y : ι → ℕ} (hx : b.Dry S w x) (hy : b.Dry S w y) :
    b.Grain S fun i => ltW (x i) (y i) :=
  ⟨PolyCan.wlt hx hy, (Small.const _ 1).mono fun i => ltW_le _ _⟩

theorem eqG {x y : ι → ℕ} (hx : b.Dry S w x) (hy : b.Dry S w y) :
    b.Grain S fun i => if x i = y i then 1 else 0 :=
  ((grain_sub (Grain.wc 1) (ltG hx hy)).mul (grain_sub (Grain.wc 1) (ltG hy hx))).congr fun i => by
    unfold ltW; split_ifs <;> omega

theorem wbitG (Λ : ι → ℕ) (hΛS : Small S Λ) (hΛB : Small b.size fun i => 2 ^ Λ i)
    {u j : ι → ℕ} (hu : b.Grain S u) (hj : b.Grain S j) (hjΛ : ∀ i, j i ≤ Λ i) :
    b.Grain S fun i => wbit (u i) (j i) := by
  have hp : b.Grain S fun i => 2 ^ j i :=
    Grain.twoPow hj (hΛS.mono hjΛ) (hΛB.mono fun i => Nat.pow_le_pow_right (by norm_num) (hjΛ i))
  exact (hu.div hp).residue (Grain.wc 2)

theorem lookG {T : ι → Tape ℕ} {n : ι → ℕ} (hT : b.Dry S (a w) T) (hn : b.Dry S w n) (B : ι → ℕ)
    (hB : Small b.size B) (hle : ∀ i p, (T i).look p 0 ≤ B i) :
    b.Grain S fun i => (T i).look (n i) 0 :=
  ⟨Dry.look hT hn, hB.mono fun i => hle i _⟩

/-- Small complex numerals by a counting loop. -/
theorem numeralG {n : ι → ℕ} (hn : b.Grain S n) (hnS : Small S n) :
    b.Dry S sc fun i => ((n i : ℕ) : ℂ) := by
  let x : ι → ℕ → T sc := fun _ j => ((j : ℕ) : ℂ)
  have tok := Dry.token (t := sc) b n S x
  exact cycleG hn hnS x (Dry.congr (PolyCan.zero (cl := .scalar)) fun _ => by simp [x])
    (Dry.congr (PolyCan.add tok PolyCan.one) fun d => by simp [x])

/-! ## Position tables -/

/-- Hypotheses on the global position tables. -/
structure Tables (Λ : ι → ℕ) (L : ι → ℕ) (rT oT bT kT : ι → Tape ℕ) : Prop where
  hL : b.Grain S L
  hLΛ : ∀ i, L i ≤ Λ i
  hr : b.Dry S (a w) rT
  ho : b.Dry S (a w) oT
  hb : b.Dry S (a w) bT
  hor : ∀ i p, (oT i).look p 0 + (rT i).look p 0 ≤ Λ i
  hk : b.Dry S (a w) kT
  hkle : ∀ i p, (kT i).look p 0 ≤ 2 ^ Λ i

theorem Tables.lift {Λ : ι → ℕ} {L : ι → ℕ} {rT oT bT kT : ι → Tape ℕ}
    (h : Tables (b := b) (S := S) Λ L rT oT bT kT) (n : ι → ℕ) :
    Tables (b := b.scan n) (S := fun d => S d.i) (fun d => Λ d.i) (fun d => L d.i) (fun d => rT d.i)
      (fun d => oT d.i) (fun d => bT d.i) (fun d => kT d.i) :=
  ⟨grain_lift h.hL, fun d => h.hLΛ d.i, Dry.transfer h.hr (Instant.scan b n),
    Dry.transfer h.ho (Instant.scan b n), Dry.transfer h.hb (Instant.scan b n), fun d => h.hor d.i,
    Dry.transfer h.hk (Instant.scan b n), fun d => h.hkle d.i⟩

theorem Tables.r_le {Λ : ι → ℕ} {L : ι → ℕ} {rT oT bT kT : ι → Tape ℕ} (h : Tables (b := b) (S := S) Λ L rT oT bT kT)
    (i : ι) (p : ℕ) : (rT i).look p 0 ≤ Λ i := (Nat.le_add_left _ _).trans (h.hor i p)

theorem Tables.o_le {Λ : ι → ℕ} {L : ι → ℕ} {rT oT bT kT : ι → Tape ℕ} (h : Tables (b := b) (S := S) Λ L rT oT bT kT)
    (i : ι) (p : ℕ) : (oT i).look p 0 ≤ Λ i := (Nat.le_add_right _ _).trans (h.hor i p)

/-! ## Bounds of the letter formulas -/

theorem gN_le (x ell dO rp k : ℕ) : gN x ell dO rp k ≤ 1 := by
  unfold gN lbitN; have := wbit_lt x (ell - 1 - (dO + k)); split_ifs <;> omega

theorem sN_le (x ell dO rp j i : ℕ) : sN x ell dO rp j i ≤ 1 := by
  unfold sN; have := gN_le x ell dO rp i; have := gN_le x ell dO rp (i - 1); split_ifs <;> omega

theorem corN_le (fc x ell dO rp : ℕ) : corN fc x ell dO rp ≤ 1 := by
  unfold corN; have := Nat.mod_lt (1 + ∑ i ∈ range rp, wbit fc i * sN x ell dO rp (pivN fc rp) i)
    (show 2 > 0 by norm_num); omega

theorem dbitN_le (fc x ell dO rp i : ℕ) : dbitN fc x ell dO rp i ≤ 1 := by
  unfold dbitN; split_ifs
  · exact corN_le _ _ _ _ _
  · exact sN_le _ _ _ _ _ _

theorem pivN_eq (fc rp : ℕ) : pivN fc rp =
    ((List.range rp).find? fun i => wbit fc i == 1).getD rp *
      ltW (((List.range rp).find? fun i => wbit fc i == 1).getD rp) rp := by
  unfold pivN ltW
  cases h : (List.range rp).find? (fun i => wbit fc i == 1) with
  | none => simp
  | some k => have := List.mem_range.1 (List.mem_of_find?_eq_some h); simp [this]

/-! ## Bit sums -/

section Bits
variable (Λ : ι → ℕ) (hΛS : Small S Λ) (hΛB : Small b.size fun i => 2 ^ Λ i)
include hΛS hΛB

theorem smallB_Λ : Small b.size Λ := hΛB.mono fun _ => (Nat.lt_two_pow_self).le

theorem lift_Λ (n : ι → ℕ) :
    Small (fun d : During n => S d.i) (fun d => Λ d.i) ∧
      Small (b.scan n).size (fun d => 2 ^ Λ d.i) :=
  ⟨hΛS.reindex _, hΛB.reindex _⟩

theorem lbitG {x ell dO k : ι → ℕ} (hx : b.Grain S x) (hell : b.Grain S ell) (hdO : b.Grain S dO)
    (hk : b.Grain S k) (hellΛ : ∀ i, ell i ≤ Λ i) :
    b.Grain S fun i => lbitN (x i) (ell i) (dO i) (k i) :=
  wbitG Λ hΛS hΛB hx (grain_sub (grain_sub hell (Grain.wc 1)) (hdO.add hk))
    (fun i => by have := hellΛ i; omega)

theorem gG {x ell dO rp k : ι → ℕ} (hx : b.Grain S x) (hell : b.Grain S ell) (hdO : b.Grain S dO)
    (hrp : b.Grain S rp) (hk : b.Grain S k) (hellΛ : ∀ i, ell i ≤ Λ i) :
    b.Grain S fun i => gN (x i) (ell i) (dO i) (rp i) (k i) :=
  ((ltG hk.dry (grain_sub hrp (Grain.wc 1)).dry).mul
    (lbitG Λ hΛS hΛB hx hell hdO hk hellΛ)).congr fun i => by
    unfold gN ltW; split_ifs <;> simp

theorem sG {x ell dO rp j k : ι → ℕ} (hx : b.Grain S x) (hell : b.Grain S ell) (hdO : b.Grain S dO)
    (hrp : b.Grain S rp) (hj : b.Grain S j) (hk : b.Grain S k) (hellΛ : ∀ i, ell i ≤ Λ i) :
    b.Grain S fun i => sN (x i) (ell i) (dO i) (rp i) (j i) (k i) :=
  ((grain_sub (Grain.wc 1) (eqG hk.dry hj.dry)).mul
    (((ltG hk.dry hj.dry).mul (gG Λ hΛS hΛB hx hell hdO hrp hk hellΛ)).add
      ((grain_sub (Grain.wc 1) (ltG hk.dry hj.dry)).mul
        (gG Λ hΛS hΛB hx hell hdO hrp (grain_sub hk (Grain.wc 1)) hellΛ)))).congr fun i => by
    unfold sN ltW; split_ifs <;> simp <;> omega

theorem pivG {fc rp : ι → ℕ} (hfc : b.Grain S fc) (hrp : b.Grain S rp) (hrpΛ : ∀ i, rp i ≤ Λ i) :
    b.Grain S fun i => pivN (fc i) (rp i) := by
  have hl := lift_Λ Λ hΛS hΛB rp
  have hw := wbitG (fun d : During rp => Λ d.i) hl.1 hl.2 (grain_lift (n := rp) hfc) (chopG hrp)
    (fun d => by have := d.hj; have := hrpΛ d.i; omega)
  have hq := findD_grain hrp (hΛS.mono hrpΛ) (fun i j => wbit (fc i) j == 1) _ hw.dry fun d => by
    have := wbit_lt (fc d.i) d.j
    simp only [beq_iff_eq]
    constructor <;> intro h <;> omega
  exact (hq.mul (ltG hq.dry hrp.dry)).congr fun i => (pivN_eq _ _).symm

theorem corG {fc x ell dO rp : ι → ℕ} (hfc : b.Grain S fc) (hx : b.Grain S x)
    (hell : b.Grain S ell) (hdO : b.Grain S dO) (hrp : b.Grain S rp)
    (hellΛ : ∀ i, ell i ≤ Λ i) (hrpΛ : ∀ i, rp i ≤ Λ i) :
    b.Grain S fun i => corN (fc i) (x i) (ell i) (dO i) (rp i) := by
  have hl := lift_Λ Λ hΛS hΛB rp
  have hpv := pivG Λ hΛS hΛB hfc hrp hrpΛ
  have hj : (b.scan rp).Grain (fun d => S d.i) During.j := chopG hrp
  have hw := wbitG (fun d : During rp => Λ d.i) hl.1 hl.2 (grain_lift (n := rp) hfc) hj
    (fun d => by have := d.hj; have := hrpΛ d.i; omega)
  have hs := sG (fun d : During rp => Λ d.i) hl.1 hl.2 (grain_lift (n := rp) hx)
    (grain_lift (n := rp) hell) (grain_lift (n := rp) hdO) (grain_lift (n := rp) hrp)
    (grain_lift (n := rp) hpv) hj (fun d => hellΛ d.i)
  have hsum := sumG hrp (hΛS.mono hrpΛ)
    (fun i j => wbit (fc i) j * sN (x i) (ell i) (dO i) (rp i) (pivN (fc i) (rp i)) j) (hw.mul hs).dry
    ((smallB_Λ Λ hΛS hΛB).mono fun i => (sum_bits_le _ _ fun j => by
      have := wbit_lt (fc i) j; have := sN_le (x i) (ell i) (dO i) (rp i) (pivN (fc i) (rp i)) j
      nlinarith).trans (hrpΛ i))
  exact ((Grain.wc 1).add hsum).residue (Grain.wc 2)

theorem dbitG {fc x ell dO rp k : ι → ℕ} (hfc : b.Grain S fc) (hx : b.Grain S x)
    (hell : b.Grain S ell) (hdO : b.Grain S dO) (hrp : b.Grain S rp) (hk : b.Grain S k)
    (hellΛ : ∀ i, ell i ≤ Λ i) (hrpΛ : ∀ i, rp i ≤ Λ i) :
    b.Grain S fun i => dbitN (fc i) (x i) (ell i) (dO i) (rp i) (k i) := by
  have hpv := pivG Λ hΛS hΛB hfc hrp hrpΛ
  have he := eqG hk.dry hpv.dry
  have hc := corG Λ hΛS hΛB hfc hx hell hdO hrp hellΛ hrpΛ
  have hs := sG Λ hΛS hΛB hx hell hdO hrp hpv hk hellΛ
  exact ((he.mul hc).add ((grain_sub (Grain.wc 1) he).mul hs)).congr fun i => by
    unfold dbitN; split_ifs <;> simp

theorem nzG {fc x ell dO rp : ι → ℕ} (hfc : b.Grain S fc) (hx : b.Grain S x)
    (hell : b.Grain S ell) (hdO : b.Grain S dO) (hrp : b.Grain S rp)
    (hellΛ : ∀ i, ell i ≤ Λ i) (hrpΛ : ∀ i, rp i ≤ Λ i) :
    b.Grain S fun i => nzN (fc i) (x i) (ell i) (dO i) (rp i) := by
  have hl := lift_Λ Λ hΛS hΛB rp
  have body := dbitG (fun d : During rp => Λ d.i) hl.1 hl.2 (grain_lift (n := rp) hfc)
    (grain_lift (n := rp) hx) (grain_lift (n := rp) hell) (grain_lift (n := rp) hdO)
    (grain_lift (n := rp) hrp) (chopG hrp) (fun d => hellΛ d.i) (fun d => hrpΛ d.i)
  exact sumG hrp (hΛS.mono hrpΛ) (fun i j => dbitN (fc i) (x i) (ell i) (dO i) (rp i) j) body.dry
    ((smallB_Λ Λ hΛS hΛB).mono fun i =>
      (sum_bits_le _ _ fun j => dbitN_le _ _ _ _ _ _).trans (hrpΛ i))

theorem dotG {code fc x ell dO oO rp : ι → ℕ} (hc : b.Grain S code) (hfc : b.Grain S fc)
    (hx : b.Grain S x) (hell : b.Grain S ell) (hdO : b.Grain S dO) (hoO : b.Grain S oO)
    (hrp : b.Grain S rp) (hellΛ : ∀ i, ell i ≤ Λ i) (horΛ : ∀ i, oO i + rp i ≤ Λ i) :
    b.Grain S fun i => dotN (code i) (fc i) (x i) (ell i) (dO i) (oO i) (rp i) := by
  have hl := lift_Λ Λ hΛS hΛB rp
  have hrpΛ : ∀ i, rp i ≤ Λ i := fun i => (Nat.le_add_left _ _).trans (horΛ i)
  have b1 := dbitG (fun d : During rp => Λ d.i) hl.1 hl.2 (grain_lift (n := rp) hfc)
    (grain_lift (n := rp) hx) (grain_lift (n := rp) hell) (grain_lift (n := rp) hdO)
    (grain_lift (n := rp) hrp) (chopG hrp) (fun d => hellΛ d.i) (fun d => hrpΛ d.i)
  have b2 := wbitG (fun d : During rp => Λ d.i) hl.1 hl.2 (grain_lift (n := rp) hc)
    ((grain_lift (n := rp) hoO).add (chopG hrp))
    (fun d => by have := horΛ d.i; have := d.hj; omega)
  have hs := sumG hrp (hΛS.mono hrpΛ)
    (fun i j => wbit (code i) (oO i + j) * dbitN (fc i) (x i) (ell i) (dO i) (rp i) j) (b2.mul b1).dry
    ((smallB_Λ Λ hΛS hΛB).mono fun i => (sum_bits_le _ _ fun j => by
      have := wbit_lt (code i) (oO i + j); have := dbitN_le (fc i) (x i) (ell i) (dO i) (rp i) j
      nlinarith).trans (hrpΛ i))
  exact hs.residue (Grain.wc 2)

/-! ## The kernel sums -/


theorem supBadG {L dm ell x : ι → ℕ} {rT oT bT kT dT : ι → Tape ℕ}
    (hT : Tables (b := b) (S := S) Λ L rT oT bT kT) (hdT : b.Dry S (a w) dT)
    (hdle : ∀ i p, (dT i).look p 0 ≤ Λ i) (hdm : b.Grain S dm) (hell : b.Grain S ell)
    (hellΛ : ∀ i, ell i ≤ Λ i) (hx : b.Grain S x) :
    b.Grain S fun i => supBad (L i) (dm i) (ell i) (x i) (fun p => (rT i).look p 0)
      (fun p => (dT i).look p 0) (fun p => (kT i).look p 0) := by
  have hl := lift_Λ Λ hΛS hΛB L
  have hT' := hT.lift L
  have hj : (b.scan L).Grain (fun d => S d.i) During.j := chopG hT.hL
  have hr := lookG hT'.hr hj.dry (fun d => Λ d.i) (smallB_Λ _ hl.1 hl.2) fun d p => hT.r_le d.i p
  have hd := lookG (Dry.transfer hdT (Instant.scan b L)) hj.dry (fun d => Λ d.i)
    (smallB_Λ _ hl.1 hl.2) fun d p => hdle d.i p
  have hkk := lookG hT'.hk hj.dry (fun d => 2 ^ Λ d.i) hl.2 fun d p => hT.hkle d.i p
  have hnz := nzG (fun d : During L => Λ d.i) hl.1 hl.2 hkk (grain_lift hx) (grain_lift hell) hd hr
    (fun d => hellΛ d.i) (fun d => hT.r_le d.i _)
  have hw := wbitG (fun d : During L => Λ d.i) hl.1 hl.2 (grain_lift hdm) hj
    (fun d => by have := d.hj; have := hT.hLΛ d.i; omega)
  have hz := ltG hnz.dry (Grain.wc 1).dry
  have body := hw.mul hz
  refine (sumG hT.hL (hΛS.mono hT.hLΛ) (fun i p => wbit (dm i) p *
      ltW (nzN ((kT i).look p 0) (x i) (ell i) ((dT i).look p 0) ((rT i).look p 0)) 1) body.dry
    ((smallB_Λ Λ hΛS hΛB).mono fun i => (sum_bits_le _ _ fun j => ?_).trans (hT.hLΛ i))).congr
    fun i => ?_
  · have := wbit_lt (dm i) j; have := ltW_le (nzN ((kT i).look j 0) (x i) (ell i) ((dT i).look j 0) ((rT i).look j 0)) 1
    nlinarith
  · unfold supBad ltW
    refine sum_congr rfl fun p _ => ?_
    beta_reduce
    congr 1
    split_ifs <;> omega

theorem sepBadG {L dm ell x blk code : ι → ℕ} {rT oT bT kT dT : ι → Tape ℕ}
    (hT : Tables (b := b) (S := S) Λ L rT oT bT kT) (hdT : b.Dry S (a w) dT)
    (hdle : ∀ i p, (dT i).look p 0 ≤ Λ i) (hdm : b.Grain S dm) (hell : b.Grain S ell)
    (hellΛ : ∀ i, ell i ≤ Λ i) (hx : b.Grain S x) (hblk : b.Dry S w blk) (hc : b.Grain S code) :
    b.Grain S fun i => sepBad (L i) (dm i) (ell i) (x i) (blk i) (code i) (fun p => (rT i).look p 0)
      (fun p => (oT i).look p 0) (fun p => (bT i).look p 0) (fun p => (dT i).look p 0) (fun p => (kT i).look p 0) := by
  have hl := lift_Λ Λ hΛS hΛB L
  have hT' := hT.lift L
  have hj : (b.scan L).Grain (fun d => S d.i) During.j := chopG hT.hL
  have hr := lookG hT'.hr hj.dry (fun d => Λ d.i) (smallB_Λ _ hl.1 hl.2) fun d p => hT.r_le d.i p
  have ho := lookG hT'.ho hj.dry (fun d => Λ d.i) (smallB_Λ _ hl.1 hl.2) fun d p => hT.o_le d.i p
  have hd := lookG (Dry.transfer hdT (Instant.scan b L)) hj.dry (fun d => Λ d.i)
    (smallB_Λ _ hl.1 hl.2) fun d p => hdle d.i p
  have hbb : (b.scan L).Dry (fun d => S d.i) w fun d => (bT d.i).look d.j 0 := Dry.look hT'.hb hj.dry
  have hkk := lookG hT'.hk hj.dry (fun d => 2 ^ Λ d.i) hl.2 fun d p => hT.hkle d.i p
  have hdot := dotG (fun d : During L => Λ d.i) hl.1 hl.2 (grain_lift hc) hkk (grain_lift hx)
    (grain_lift hell) hd ho hr (fun d => hellΛ d.i) (fun d => hT.hor d.i _)
  have hw := wbitG (fun d : During L => Λ d.i) hl.1 hl.2 (grain_lift hdm) hj
    (fun d => by have := d.hj; have := hT.hLΛ d.i; omega)
  have he := eqG hbb (Dry.transfer hblk (Instant.scan b L))
  have hne := grain_sub (Grain.wc 1) (eqG hdot.dry (Grain.wc 1).dry)
  have body := (he.mul hw).mul hne
  refine (sumG hT.hL (hΛS.mono hT.hLΛ) (fun i p => (if (bT i).look p 0 = blk i then 1 else 0) *
      wbit (dm i) p * (1 - if dotN (code i) ((kT i).look p 0) (x i) (ell i) ((dT i).look p 0) ((oT i).look p 0)
        ((rT i).look p 0) = 1 then 1 else 0)) body.dry
    ((smallB_Λ Λ hΛS hΛB).mono fun i => (sum_bits_le _ _ fun j => ?_).trans (hT.hLΛ i))).congr
    fun i => ?_
  · have := wbit_lt (dm i) j
    split_ifs <;> simp <;> omega
  · unfold sepBad
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> simp

/-- The first separating form index of a block, from the bank tape `F`. -/
theorem hitG {L dm ell x blk : ι → ℕ} {rT oT bT kT dT F : ι → Tape ℕ}
    (hT : Tables (b := b) (S := S) Λ L rT oT bT kT) (hdT : b.Dry S (a w) dT)
    (hdle : ∀ i p, (dT i).look p 0 ≤ Λ i) (hdm : b.Grain S dm) (hell : b.Grain S ell)
    (hellΛ : ∀ i, ell i ≤ Λ i) (hx : b.Grain S x) (hblk : b.Dry S w blk)
    (hF : b.Dry S (a w) F) (Φ : ι → ℕ) (hΦS : Small S Φ) (hΦB : Small b.size Φ)
    (hFlen : ∀ i, (F i).len ≤ Φ i) (hFc : ∀ i j, (F i).look j 0 < 2 ^ Λ i) :
    b.Grain S fun i => hitN (L i) (dm i) (ell i) (x i) (blk i) (fun p => (rT i).look p 0)
      (fun p => (oT i).look p 0) (fun p => (bT i).look p 0) (fun p => (dT i).look p 0) (fun p => (kT i).look p 0) (F i) := by
  have hlen : b.Grain S fun i => (F i).len := ⟨PolyCan.lift2 hF hF fun h _ => Can.len h (hΦB.mono hFlen),
    hΦB.mono hFlen⟩
  let n := fun i => (F i).len
  have hl := lift_Λ Λ hΛS hΛB n
  have hj : (b.scan n).Grain (fun d => S d.i) During.j := chopG hlen
  have hcode := lookG (Dry.transfer hF (Instant.scan b n)) hj.dry (fun d => 2 ^ Λ d.i) hl.2
    fun d p => (hFc d.i p).le
  have hsep := sepBadG (fun d : During n => Λ d.i) hl.1 hl.2 (hT.lift n)
    (Dry.transfer hdT (Instant.scan b n)) (fun d p => hdle d.i p) (grain_lift hdm) (grain_lift hell)
    (fun d => hellΛ d.i) (grain_lift hx) (Dry.transfer hblk (Instant.scan b n)) hcode
  have hpv := ltG hsep.dry (Grain.wc 1).dry
  exact findD_grain hlen (hΦS.mono hFlen) _ _ hpv.dry fun d => by
    unfold ltW; split_ifs with h <;> simp <;> omega

/-- The bank tape selected by block `blk` of a key: entry `[blk][card]` of the bank, form part. -/
def Fsel (bankT : Tape (Tape (Tape ℕ × Tape ℕ))) (stT : Tape (ℕ × ℕ × ℕ)) (blk : ℕ) : Tape ℕ :=
  ((bankT.look blk (Ty.blank (a (p (a w) (a w))))).look (stT.look blk (Ty.blank (p w (p w w)))).1
    (Ty.blank (p (a w) (a w)))).1

/-- The form index of block `blk` of a key. -/
def fsel (stT : Tape (ℕ × ℕ × ℕ)) (blk : ℕ) : ℕ := (stT.look blk (Ty.blank (p w (p w w)))).2.1

theorem blkBadG {L d dm ell x : ι → ℕ} {rT oT bT kT dT : ι → Tape ℕ}
    {bankT : ι → Tape (Tape (Tape ℕ × Tape ℕ))} {stT : ι → Tape (ℕ × ℕ × ℕ)}
    (hT : Tables (b := b) (S := S) Λ L rT oT bT kT) (hdT : b.Dry S (a w) dT)
    (hdle : ∀ i p, (dT i).look p 0 ≤ Λ i) (hdm : b.Grain S dm) (hell : b.Grain S ell)
    (hellΛ : ∀ i, ell i ≤ Λ i) (hx : b.Grain S x) (hd : b.Grain S d) (hdS : Small S d)
    (hbank : b.Dry S (a (a (p (a w) (a w)))) bankT) (hst : b.Dry S (a (p w (p w w))) stT)
    (Φ : ι → ℕ) (hΦS : Small S Φ) (hΦB : Small b.size Φ)
    (hFlen : ∀ i blk, (Fsel (bankT i) (stT i) blk).len ≤ Φ i)
    (hFc : ∀ i blk j, (Fsel (bankT i) (stT i) blk).look j 0 < 2 ^ Λ i) :
    b.Grain S fun i => blkBad (L i) (d i) (dm i) (ell i) (x i) (fun p => (rT i).look p 0)
      (fun p => (oT i).look p 0) (fun p => (bT i).look p 0) (fun p => (dT i).look p 0)
      (fun p => (kT i).look p 0) (fsel (stT i)) (Fsel (bankT i) (stT i)) := by
  have hl := lift_Λ Λ hΛS hΛB d
  have hj : (b.scan d).Grain (fun e => S e.i) During.j := chopG hd
  have hb' := Dry.transfer hbank (Instant.scan b d)
  have hs' := Dry.transfer hst (Instant.scan b d)
  have hSt := Dry.look hs' hj.dry
  have hF : (b.scan d).Dry (fun e => S e.i) (a w) fun e => Fsel (bankT e.i) (stT e.i) e.j :=
    Dry.fst (Dry.look (Dry.look hb' hj.dry) (Dry.fst hSt))
  have hf : (b.scan d).Dry (fun e => S e.i) w fun e => fsel (stT e.i) e.j := Dry.fst (Dry.snd hSt)
  have hhit := hitG (fun e : During d => Λ e.i) hl.1 hl.2 (hT.lift d)
    (Dry.transfer hdT (Instant.scan b d)) (fun e p => hdle e.i p) (grain_lift hdm) (grain_lift hell)
    (fun e => hellΛ e.i) (grain_lift hx) hj.dry hF (fun e => Φ e.i) (hΦS.reindex _) (hΦB.reindex _)
    (fun e => hFlen e.i e.j) (fun e j => hFc e.i e.j j)
  have hlen : (b.scan d).Dry (fun e => S e.i) w fun e => (Fsel (bankT e.i) (stT e.i) e.j).len :=
    PolyCan.lift2 hF hF fun h _ => Can.len h ((hΦB.reindex During.i).mono fun e => hFlen e.i e.j)
  have hok := (eqG hhit.dry hf).mul (ltG hf hlen)
  have body := grain_sub (Grain.wc 1) hok
  refine (sumG hd hdS (fun i j => 1 - (if hitN (L i) (dm i) (ell i) (x i) j (fun p => (rT i).look p 0)
      (fun p => (oT i).look p 0) (fun p => (bT i).look p 0) (fun p => (dT i).look p 0)
      (fun p => (kT i).look p 0) (Fsel (bankT i) (stT i) j) = fsel (stT i) j then 1 else 0) *
      ltW (fsel (stT i) j) (Fsel (bankT i) (stT i) j).len) body.dry ((smallB_Λ Λ hΛS hΛB |>.add hd.small).mono fun i =>
    (sum_bits_le _ _ fun j => Nat.sub_le _ _).trans (Nat.le_add_left _ _))).congr fun i => ?_
  unfold blkBad
  refine sum_congr rfl fun j _ => ?_
  unfold ltW
  split_ifs <;> simp_all

/-! ## Chosen sets and indices -/

theorem omG {L x : ι → ℕ} {rT : ι → Tape ℕ} (hL : b.Grain S L) (hLΛ : ∀ i, L i ≤ Λ i)
    (hr : b.Dry S (a w) rT) (hrle : ∀ i p, (rT i).look p 0 ≤ Λ i) (hx : b.Grain S x) :
    b.Grain S fun i => omN (L i) (x i) (fun p => (rT i).look p 0) := by
  have hl := lift_Λ Λ hΛS hΛB L
  have hj : (b.scan L).Grain (fun e => S e.i) During.j := chopG hL
  have hrr := lookG (Dry.transfer hr (Instant.scan b L)) hj.dry (fun e => Λ e.i) (smallB_Λ _ hl.1 hl.2)
    fun e p => hrle e.i p
  have hw := wbitG (fun e : During L => Λ e.i) hl.1 hl.2 (grain_lift hx)
    (grain_sub (grain_sub (grain_lift hL) (Grain.wc 1)) hj) (fun e => by have := hLΛ e.i; omega)
  exact sumG hL (hΛS.mono hLΛ) (fun i p => wbit (x i) (L i - 1 - p) * (rT i).look p 0) (hw.mul hrr).dry
    (((smallB_Λ Λ hΛS hΛB).mul (smallB_Λ Λ hΛS hΛB)).mono fun i => by
      calc ∑ p ∈ range (L i), wbit (x i) (L i - 1 - p) * (rT i).look p 0
          ≤ ∑ _p ∈ range (L i), Λ i := sum_le_sum fun p _ => by
            have := wbit_lt (x i) (L i - 1 - p); have := hrle i p; nlinarith
        _ = L i * Λ i := by simp
        _ ≤ Λ i * Λ i := Nat.mul_le_mul_right _ (hLΛ i))

theorem totG {L : ι → ℕ} {rT : ι → Tape ℕ} (hL : b.Grain S L) (hLΛ : ∀ i, L i ≤ Λ i)
    (hr : b.Dry S (a w) rT) (hrle : ∀ i p, (rT i).look p 0 ≤ Λ i) :
    b.Grain S fun i => totN (L i) (fun p => (rT i).look p 0) := by
  have hl := lift_Λ Λ hΛS hΛB L
  have hj : (b.scan L).Grain (fun e => S e.i) During.j := chopG hL
  have hrr := lookG (Dry.transfer hr (Instant.scan b L)) hj.dry (fun e => Λ e.i) (smallB_Λ _ hl.1 hl.2)
    fun e p => hrle e.i p
  exact sumG hL (hΛS.mono hLΛ) (fun i p => (rT i).look p 0) hrr.dry
    (((smallB_Λ Λ hΛS hΛB).mul (smallB_Λ Λ hΛS hΛB)).mono fun i => by
      calc ∑ p ∈ range (L i), (rT i).look p 0 ≤ ∑ _p ∈ range (L i), Λ i := sum_le_sum fun p _ => hrle i p
        _ = L i * Λ i := by simp
        _ ≤ Λ i * Λ i := Nat.mul_le_mul_right _ (hLΛ i))

theorem chosenWG {L pz x : ι → ℕ} {rT : ι → Tape ℕ} (hL : b.Grain S L) (hLΛ : ∀ i, L i ≤ Λ i)
    (hr : b.Dry S (a w) rT) (hrle : ∀ i p, (rT i).look p 0 ≤ Λ i) (hx : b.Grain S x)
    (hpz : b.Grain S pz) :
    b.Grain S fun i => chosenW (L i) (pz i) (x i) (fun p => (rT i).look p 0) := by
  have ho := (Grain.wc 2).mul (omG Λ hΛS hΛB hL hLΛ hr hrle hx)
  have ht := totG Λ hΛS hΛB hL hLΛ hr hrle
  have hw := wbitG Λ hΛS hΛB hx (grain_sub (grain_sub hL (Grain.wc 1)) hpz)
    (fun i => by have := hLΛ i; omega)
  exact ((ltG ho.dry ht.dry).add (((grain_sub (Grain.wc 1) (ltG ho.dry ht.dry)).mul
    (grain_sub (Grain.wc 1) (ltG ht.dry ho.dry))).mul hw)).congr fun i => rfl

omit hΛS hΛB in
theorem idxN_lt (L dm : ℕ) : idxN L dm < 2 ^ L := by
  unfold idxN
  rw [← sum_range_reflect]
  have : ∀ j ∈ range L, wbit dm (L - 1 - j) * 2 ^ (L - 1 - (L - 1 - j)) = wbit dm (L - 1 - j) * 2 ^ j :=
    fun j hj => by rw [mem_range] at hj; congr 2; omega
  rw [sum_congr rfl this]
  exact sum_pow_lt _ _ fun j => wbit_lt _ _

theorem idxG {L dm : ι → ℕ} (hL : b.Grain S L) (hLΛ : ∀ i, L i ≤ Λ i) (hdm : b.Grain S dm) :
    b.Grain S fun i => idxN (L i) (dm i) := by
  have hl := lift_Λ Λ hΛS hΛB L
  have hj : (b.scan L).Grain (fun e => S e.i) During.j := chopG hL
  have hw := wbitG (fun e : During L => Λ e.i) hl.1 hl.2 (grain_lift hdm) hj
    (fun e => by have := e.hj; have := hLΛ e.i; omega)
  have he := grain_sub (grain_sub (grain_lift hL) (Grain.wc 1)) hj
  have hp := Grain.twoPow he (hl.1.mono fun e => by have := hLΛ e.i; omega)
    (hl.2.mono fun e => Nat.pow_le_pow_right (by norm_num) (by have := hLΛ e.i; omega))
  exact sumG hL (hΛS.mono hLΛ) (fun i p => wbit (dm i) p * 2 ^ (L i - 1 - p)) (hw.mul hp).dry
    (hΛB.mono fun i => ((idxN_lt _ _).le.trans (Nat.pow_le_pow_right (by norm_num) (hLΛ i))))

end Bits

end
end Multiscale.PlanStageSpectra


