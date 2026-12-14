-- Prove2me | Definitions.hex_76.hex_e2.Def_DSubmissionCubePlanStageCharged
-- name    : DSubmissionCubePlanStageCharged
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:17:11.40903+00:00
-- url     : https://prove2.me/theorems/76e2865e-9d0f-5cb5-8e0f-ab66347b9169
-- title:
--   D module Submission.Cube.PlanStageCharged
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_77.hex_20.Def_DSubmissionCubePlanStageChargedKit
import Definitions.hex_c7.hex_6e.Def_DSubmissionCubePlanStageEnds
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
import Definitions.hex_4a.hex_e9.Def_DSubmissionCubePlanStageCodesEnc
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! # Planner stage C3: the charged tables

`stage_charged' : b9.Dry small TCharged charged` (work item C3 of `PlannerSpec`).

* **Math** (`PlanStageChargedMath`): `charged k = chargedN k`. Charged sets are the masks
  `n < 2^L` with `posK ≠ negK` (`CSi`), groups are the kept product indices `c·W + l`
  (`GIL`, vanishing test `vanN`), members of a group are the label codes agreeing with its
  anchor on its set (`memL`, `agrN`), the coefficient is `coefC`, the directory of a label is a
  filter over group indices with its rank as a count (`dirL`).
* **Words** (`PlanStageChargedKit`): every test is a word `Grain` on any bench above `b1`.
* **Here.** The tapes of `CSi` and `GIL` are `Dry` on `b9` (`PlanCanList.filter_dry`, an
  append-copy loop) and are recomputed wherever they are read (`gq`, `gJ`, `gA`); the
  group table, the flags and the directory are `arrayG`s. Every loop count and word is below
  `U = 12·W^3` or `2^smallExp`, polynomial in `small` and in `2^k`.

Cube port of `Multiscale/PlanStageCharged.lean` (credit to its authors). The cube `b9`, the cube math and word layers `Cube/PlanStageCharged{Math,Kit}.lean`, and the cube size facts of `Cube/PlanStageEnds.lean` (`ma_le`, `lt_pow`, `small_size`, `pow_smallExp_le`, `f_le_k`). -/

namespace Cube.PlanStageCharged
open Multiscale
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Cube.PlannerSpec
open Multiscale.PlannerSpec (finTab maskCode flipCode can_of_prog Cell TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol TEnds TRoutes TSpec TGroup TCharged TLabel)
open Cube.PlanStageCodes (U Uq UqS scanI prmM rL dig bitN eqN eqN_le eqN_eq bitN_le)
open Multiscale.PlanCanList (ofList)

noncomputable section

/-! ## The bench -/

theorem inst91 : b9.Instant b1 fun k => k :=
  Instant.next (Instant.extend (t := TSpec) b8 spectra)
   (Instant.next (Instant.extend (t := TRoutes) b7 freeRoutes)
    (Instant.next (Instant.extend (t := TEnds) b6 freeEnds)
     (Instant.next (Instant.extend (t := TVol) b5 vtapes)
      (Instant.next (Instant.extend (t := TRanks) b4 ranks)
       (Instant.next (Instant.extend (t := TTrees) b3 trees)
        (Instant.next (Instant.extend (t := TKeys) b2 keyTab) (Instant.extend (t := TCodes) b1 codes)))))))

section Up
variable {κ : Type} {q : Bench false κ} {φ : κ → ℕ}

theorem up1 (g : q.Instant b9 φ) : q.Instant b1 φ := Instant.next g inst91

theorem dry_up {t : Ty} {x : ℕ → T t} (h : b9.Dry small t x) (g : q.Instant b9 φ) :
    q.Dry (fun e => small (φ e)) t fun e => x (φ e) := Dry.transfer h g

theorem scan9 (g : q.Instant b9 φ) (n : κ → ℕ) : (q.scan n).Instant b9 fun d => φ d.i :=
  Instant.next (Instant.scan q n) g

theorem WG (g : q.Instant b1 φ) : q.Grain (fun e => small (φ e)) fun e => WidthPlan.W (φ e) :=
  (⟨(prmM g).snd.snd.snd.snd.snd.snd.snd.snd.fst, (Uq g).mono fun e => PlanStageCodes.W_le_U _⟩ :
    q.Nick fun e => WidthPlan.W (φ e)).grain _

end Up

/-! ## Bounds -/

theorem L_W (k : ℕ) : 2 ^ Lk k ≤ WidthPlan.W k :=
  Nat.pow_le_pow_right (by norm_num) (PlanStageCodes.L_le_labelBits k)

theorem cw_U (k : ℕ) : nCS k * WidthPlan.W k ≤ U k :=
  (Nat.mul_le_mul_right _ ((nCS_le k).trans (L_W k))).trans
    (by rw [← sq]; exact PlanStageCodes.W2_le_U k)

theorem nG_U (k : ℕ) : nG k ≤ U k := (nG_le k).trans (cw_U k)

theorem SU {κ : Type} {φ : κ → ℕ} {x : κ → ℕ} (h : ∀ e, x e ≤ U (φ e)) :
    Small (fun e => small (φ e)) x := (UqS (f := φ)).mono h

theorem BU {κ : Type} {q : Bench false κ} {φ : κ → ℕ} (g : q.Instant b1 φ) {x : κ → ℕ}
    (h : ∀ e, x e ≤ U (φ e)) : Small q.size x := (Uq g).mono h

/-! ## The charged sets -/

abbrev nL : ℕ → ℕ := fun k => 2 ^ Lk k

theorem CS_dry : b9.Dry small (a w) fun k => ofList 0 (CSi k) := by
  have hn := twoLG inst91
  have sc := scanI inst91 nL
  have hj := chopG hn
  have pv := PlanCanParams.grain_sub (Grain.wc 1) (PlanStageCodes.eqG (posG sc hj) (negG sc hj))
  refine (PlanCanList.filter_dry hn (SU twoL_U) (fun k n => decide (posK k n ≠ negK k n))
    (fun d => 1 - eqN (posK d.i d.j) (negK d.i d.j)) (fun _ j => j) pv.dry (fun d => ?_)
    hj.dry).congr fun k => ?_
  · rw [eqN_eq]; by_cases h : posK d.i d.j = negK d.i d.j <;> simp [h]
  · show ofList 0 _ = _
    rw [List.map_id']; rfl

theorem nCS_grain : b9.Grain small nCS := by
  have hn := twoLG inst91
  have sc := scanI inst91 nL
  have hj := chopG hn
  have pv := PlanCanParams.grain_sub (Grain.wc 1) (PlanStageCodes.eqG (posG sc hj) (negG sc hj))
  refine (PlanCanList.count_grain hn (SU twoL_U) (fun k n => decide (posK k n ≠ negK k n))
    (fun d => 1 - eqN (posK d.i d.j) (negK d.i d.j)) pv.dry (fun d => ?_)).congr fun k => ?_
  · rw [eqN_eq]; by_cases h : posK d.i d.j = negK d.i d.j <;> simp [h]
  · rw [List.countP_eq_length_filter]; rfl

section Reads
variable {κ : Type} {q : Bench false κ} {φ : κ → ℕ}

theorem csG (g : q.Instant b9 φ) {c : κ → ℕ} (hc : q.Grain (fun e => small (φ e)) c) :
    q.Grain (fun e => small (φ e)) fun e => (CSi (φ e)).getD (c e) 0 :=
  (PlanStageSpectra.lookG (dry_up CS_dry g) hc.dry (fun e => U (φ e)) (BU (up1 g) fun _ => le_rfl)
    fun e p => by
      rw [PlanCanList.ofList_look]; exact (CSi_getD_lt _ _).le.trans (twoL_U _)).congr
    fun e => PlanCanList.ofList_look _ _ _

end Reads

/-! ## Bounds and parameters on any bench above `b9` -/

theorem af_le (k : ℕ) : (WidthPlan.a k + 1) * WidthPlan.f k ≤ k := by
  unfold WidthPlan.f
  rcases Nat.eq_zero_or_pos (WidthPlan.m k + WidthPlan.a k) with h | h
  · rw [h, Nat.mul_zero, Nat.div_zero, Nat.mul_zero]; exact Nat.zero_le _
  · calc (WidthPlan.a k + 1) * ((k - (WidthPlan.reserve k + WidthPlan.labelBits k)) /
          (2 * (WidthPlan.m k + WidthPlan.a k)))
        ≤ (2 * (WidthPlan.m k + WidthPlan.a k)) * ((k - (WidthPlan.reserve k + WidthPlan.labelBits k)) /
          (2 * (WidthPlan.m k + WidthPlan.a k))) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ k - (WidthPlan.reserve k + WidthPlan.labelBits k) := Nat.mul_div_le _ _
      _ ≤ k := Nat.sub_le _ _

theorem m_le_Z (k : ℕ) : WidthPlan.m k ≤ 2 ^ smallExp k :=
  (show WidthPlan.m k ≤ smallExp k by have := PlanStageEnds.ma_le k; omega).trans (PlanStageEnds.lt_pow _)
theorem a_le_Z (k : ℕ) : WidthPlan.a k ≤ 2 ^ smallExp k :=
  (show WidthPlan.a k ≤ smallExp k by have := PlanStageEnds.ma_le k; omega).trans (PlanStageEnds.lt_pow _)
theorem H2_le_Z (k : ℕ) : 2 * (WidthPlan.m k + WidthPlan.a k) ≤ 2 ^ smallExp k :=
  (PlanStageEnds.ma_le k).trans (PlanStageEnds.lt_pow _)

section Params
variable {κ : Type} {q : Bench false κ} {φ : κ → ℕ}

theorem ZB (g : q.Instant b1 φ) {x : κ → ℕ} (h : ∀ e, x e ≤ 2 ^ smallExp (φ e)) : Small q.size x :=
  ((PlanStageEnds.small_size.reindex φ).trans g.covers).mono h

theorem ZS {x : κ → ℕ} (h : ∀ e, x e ≤ 2 ^ smallExp (φ e)) : Small (fun e => small (φ e)) x :=
  ((Small.self small).reindex φ).mono fun e => (h e).trans (PlanStageEnds.pow_smallExp_le _)

theorem mG (g : q.Instant b1 φ) : q.Grain (fun e => small (φ e)) fun e => WidthPlan.m (φ e) :=
  (⟨(prmM g).snd.snd.snd.snd.fst, ZB g fun e => m_le_Z _⟩ : q.Nick fun e => WidthPlan.m (φ e)).grain _

theorem aG (g : q.Instant b1 φ) : q.Grain (fun e => small (φ e)) fun e => WidthPlan.a (φ e) :=
  (⟨(prmM g).snd.snd.snd.snd.snd.snd.snd.fst, ZB g fun e => a_le_Z _⟩ :
    q.Nick fun e => WidthPlan.a (φ e)).grain _

theorem afG (g : q.Instant b1 φ) :
    q.Grain (fun e => small (φ e)) fun e => (WidthPlan.a (φ e) + 1) * WidthPlan.f (φ e) := by
  have nf : q.Nick fun e => WidthPlan.f (φ e) :=
    ⟨(prmM g).snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst,
      (g.covers).mono fun e => (PlanStageEnds.f_le_k _).trans (PlanStageEnds.lt_pow _)⟩
  have na : q.Nick fun e => WidthPlan.a (φ e) :=
    ⟨(prmM g).snd.snd.snd.snd.snd.snd.snd.fst, ZB g fun e => a_le_Z _⟩
  have h := (na.add (Nick.wc 1)).mul nf
  exact h.grain _

theorem afS : Small (fun e => small (φ e)) fun e => (WidthPlan.a (φ e) + 1) * WidthPlan.f (φ e) :=
  ((Small.self small).reindex φ).mono fun e => (af_le _).trans (le_small _)

end Params

/-! ## The groups -/

abbrev nQ : ℕ → ℕ := fun k => nCS k * WidthPlan.W k

theorem nQ_grain : b9.Grain small nQ := nCS_grain.mul (WG inst91)

theorem GIL_pv (d : During nQ) :
    decide (vanN d.i ((CSi d.i).getD (d.j / WidthPlan.W d.i) 0) (d.j % WidthPlan.W d.i) = 0) = true ↔
      eqN (vanN d.i ((CSi d.i).getD (d.j / WidthPlan.W d.i) 0) (d.j % WidthPlan.W d.i)) 0 ≠ 0 := by
  rw [decide_eq_true_iff, PlanStageCodes.eqN_ne_zero]

theorem GIL_word : (b9.scan nQ).Grain (fun d => small d.i) fun d =>
    eqN (vanN d.i ((CSi d.i).getD (d.j / WidthPlan.W d.i) 0) (d.j % WidthPlan.W d.i)) 0 := by
  have g9 : (b9.scan nQ).Instant b9 During.i := Instant.scan b9 nQ
  have sc := up1 g9
  have hj := chopG nQ_grain
  have hW := WG sc
  exact PlanStageCodes.eqG (vanG sc (csG g9 (hj.div hW)) (hj.residue hW)) (Grain.wc 0)

theorem GIL_dry : b9.Dry small (a w) fun k => ofList 0 (GIL k) :=
  (PlanCanList.filter_dry nQ_grain (SU cw_U)
    (fun k q => decide (vanN k ((CSi k).getD (q / WidthPlan.W k) 0) (q % WidthPlan.W k) = 0))
    _ (fun _ j => j) GIL_word.dry GIL_pv (chopG nQ_grain).dry).congr fun k => by
      show ofList 0 _ = _
      rw [List.map_id']; rfl

theorem nG_grain : b9.Grain small nG :=
  (PlanCanList.count_grain nQ_grain (SU cw_U)
    (fun k q => decide (vanN k ((CSi k).getD (q / WidthPlan.W k) 0) (q % WidthPlan.W k) = 0))
    _ GIL_word.dry GIL_pv).congr fun k => by
      rw [List.countP_eq_length_filter, nG_eq]; rfl

theorem GIL_getD_le (k p : ℕ) : (GIL k).getD p 0 ≤ U k := by
  by_cases hp : p < (GIL k).length
  · rw [List.getD_eq_getElem _ _ hp]; exact (GIL_lt k (List.getElem_mem hp)).le.trans (cw_U k)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

section Reads2
variable {κ : Type} {q : Bench false κ} {φ : κ → ℕ}

theorem gqG (g : q.Instant b9 φ) {x : κ → ℕ} (hx : q.Grain (fun e => small (φ e)) x) :
    q.Grain (fun e => small (φ e)) fun e => gq (φ e) (x e) :=
  (PlanStageSpectra.lookG (dry_up GIL_dry g) hx.dry (fun e => U (φ e)) (BU (up1 g) fun _ => le_rfl)
    fun e p => by rw [PlanCanList.ofList_look]; exact GIL_getD_le _ _).congr
    fun e => PlanCanList.ofList_look _ _ _

theorem gJG (g : q.Instant b9 φ) {x : κ → ℕ} (hx : q.Grain (fun e => small (φ e)) x) :
    q.Grain (fun e => small (φ e)) fun e => gJ (φ e) (x e) :=
  csG g ((gqG g hx).div (WG (up1 g)))

theorem gAG (g : q.Instant b9 φ) {x : κ → ℕ} (hx : q.Grain (fun e => small (φ e)) x) :
    q.Grain (fun e => small (φ e)) fun e => gA (φ e) (x e) :=
  (gqG g hx).residue (WG (up1 g))

/-- The membership test of label `l` in group `x`. -/
theorem memWord (g : q.Instant b9 φ) {x l : κ → ℕ} (hx : q.Grain (fun e => small (φ e)) x)
    (hl : q.Grain (fun e => small (φ e)) l) :
    q.Grain (fun e => small (φ e)) fun e => eqN (agrN (φ e) (gJ (φ e) (x e)) (l e) (gA (φ e) (x e))) 0 :=
  PlanStageCodes.eqG (agrG (up1 g) (gJG g hx) hl (gAG g hx)) (Grain.wc 0)

theorem mem_pv (k x l : ℕ) : decide (agrN k (gJ k x) l (gA k x) = 0) = true ↔
    eqN (agrN k (gJ k x) l (gA k x)) 0 ≠ 0 := by
  rw [decide_eq_true_iff, PlanStageCodes.eqN_ne_zero]

theorem memG (g : q.Instant b9 φ) {x : κ → ℕ} (hx : q.Grain (fun e => small (φ e)) x) :
    q.Dry (fun e => small (φ e)) (a w) fun e => ofList 0 (memL (φ e) (x e)) := by
  have hn := WG (up1 g)
  have g' := scan9 g fun e => WidthPlan.W (φ e)
  have hj := chopG hn
  exact (PlanCanList.filter_dry hn (SU fun e => PlanStageCodes.W_le_U _)
    (fun e l => decide (agrN (φ e) (gJ (φ e) (x e)) l (gA (φ e) (x e)) = 0)) _ (fun _ j => j)
    (memWord g' (upG hx) hj).dry (fun d => mem_pv _ _ _) hj.dry).congr fun e => by
      show ofList 0 _ = _
      rw [List.map_id']; rfl

theorem memLenG (g : q.Instant b9 φ) {x : κ → ℕ} (hx : q.Grain (fun e => small (φ e)) x) :
    q.Grain (fun e => small (φ e)) fun e => (memL (φ e) (x e)).length := by
  have hn := WG (up1 g)
  have g' := scan9 g fun e => WidthPlan.W (φ e)
  have hj := chopG hn
  exact (PlanCanList.count_grain hn (SU fun e => PlanStageCodes.W_le_U _)
    (fun e l => decide (agrN (φ e) (gJ (φ e) (x e)) l (gA (φ e) (x e)) = 0)) _
    (memWord g' (upG hx) hj).dry (fun d => mem_pv _ _ _)).congr fun e => by
      rw [List.countP_eq_length_filter]; rfl

theorem coefG (g : q.Instant b9 φ) {n : κ → ℕ} (hn : q.Grain (fun e => small (φ e)) n) :
    q.Dry (fun e => small (φ e)) sc fun e => coefC (φ e) (n e) := by
  have g1 := up1 g
  have L1 := PlanCanParams.grain_sub (LG g1) (Grain.wc 1)
  have A := cpowInvG L1 ((LS (f := φ)).mono fun e => Nat.sub_le _ _)
  have B := cpowG (pcG g1 hn) (SU fun e => (pcN_le _ _).trans (PlanStageCodes.L_le_U _))
  have P := PlanStageSpectra.numeralG (posG g1 hn) (SU fun e => (posN_le _ _ _ _ _).trans (twoL_U _))
  have N := PlanStageSpectra.numeralG (negG g1 hn) (SU fun e => (negN_le _ _ _ _ _).trans (twoL_U _))
  have C := cpowInvG (afG g1) afS
  exact Dry.mul (Dry.mul A (Dry.mul B (PolyCan.sub P N))) C

end Reads2

theorem groups_dry : b9.Dry small (a TGroup) fun k =>
    Tape.tab (nG k) fun g => ((memL k g).length, coefC k (gJ k g), ofList 0 (memL k g)) := by
  have g9 : (b9.scan nG).Instant b9 During.i := Instant.scan b9 nG
  have hj := chopG nG_grain
  exact arrayG nG_grain (SU nG_U) _
    (Dry.pair (memLenG g9 hj).dry (Dry.pair (coefG g9 (gJG g9 hj)) (memG g9 hj)))

/-! ## The active flags -/

theorem flag_word (x j m : ℕ) :
    (if eqN x j + (1 - (if x < m then 1 else 0)) = 0 then 0 else 1) =
      if x = j ∨ m ≤ x then 1 else 0 := by
  rw [eqN_eq]
  by_cases h1 : x = j <;> by_cases h2 : x < m <;> simp [h1, h2]

abbrev cM : Bench false (During fun k => WidthPlan.m k) := b9.scan fun k => WidthPlan.m k
abbrev cF : Bench false (During fun d : During (fun k => WidthPlan.m k) =>
    2 * (WidthPlan.m d.i + WidthPlan.a d.i)) := cM.scan fun d => 2 * (WidthPlan.m d.i + WidthPlan.a d.i)

/-- The flag word, before `flag_word`. -/
def flagW (k j x : ℕ) : ℕ :=
  if eqN (x % (WidthPlan.m k + WidthPlan.a k)) j +
      (1 - (if x % (WidthPlan.m k + WidthPlan.a k) < WidthPlan.m k then 1 else 0)) = 0 then 0 else 1

theorem flag_body : cF.Dry (fun e => small e.i.i) w fun e => flagW e.i.i e.i.j e.j := by
  have g1 : cM.Instant b1 During.i := up1 (Instant.scan b9 _)
  have hH := (Grain.wc 2).mul ((mG g1).add (aG g1))
  have hj : cM.Grain (fun d => small d.i) During.j := chopG (mG inst91)
  have hjF : cF.Grain (fun e => small e.i.i) fun e => e.i.j := Grain.transfer hj (Instant.scan cM _)
  have g2 : cF.Instant b1 fun d => d.i.i := up1 (scan9 (Instant.scan b9 _) _)
  have hq := chopG hH
  have hx := hq.residue ((mG g2).add (aG g2))
  have hv := (PlanStageCodes.eqG hx hjF).add (PlanCanParams.grain_sub (Grain.wc 1) (hx.cmp (mG g2)))
  exact Dry.branch hv.dry (Dry.wc 0) (Dry.wc 1)

theorem flag_inner : cM.Dry (fun d => small d.i) (a w) fun d =>
    Tape.tab (2 * (WidthPlan.m d.i + WidthPlan.a d.i)) (flagW d.i d.j) := by
  have g1 : cM.Instant b1 During.i := up1 (Instant.scan b9 _)
  have hH := (Grain.wc 2).mul ((mG g1).add (aG g1))
  exact arrayG (t := w) hH (ZS fun d => H2_le_Z _) (fun d x => flagW d.i d.j x) flag_body

theorem flags_dry : b9.Dry small (a (a w)) fun k => Tape.tab (WidthPlan.m k) (flagT k) :=
  (arrayG (t := a w) (mG inst91) (ZS fun k => m_le_Z _)
    (fun k j => Tape.tab (2 * (WidthPlan.m k + WidthPlan.a k)) (flagW k j)) flag_inner).congr fun k =>
    PlanCanList.tab_congr fun j _ => PlanCanList.tab_congr fun x _ => flag_word _ _ _

/-! ## The directory -/

abbrev cW : Bench false (During fun k => WidthPlan.W k) := b9.scan fun k => WidthPlan.W k
abbrev cG : Bench false (During fun d : During (fun k => WidthPlan.W k) => nG d.i) :=
  cW.scan fun d => nG d.i

theorem gcW : cW.Instant b9 During.i := Instant.scan b9 _
theorem gcG : cG.Instant b9 fun e => e.i.i := scan9 gcW _

theorem nGW : cW.Grain (fun d => small d.i) fun d => nG d.i := Grain.transfer nG_grain (Instant.scan b9 _)

theorem lG : cG.Grain (fun e => small e.i.i) fun e => e.i.j :=
  Grain.transfer (chopG (WG inst91) : cW.Grain (fun d => small d.i) During.j) (Instant.scan cW _)

theorem lS : Small (fun e : During (fun d : During (fun k => WidthPlan.W k) => nG d.i) => small e.i.i)
    fun e => e.i.j :=
  SU (φ := fun e : During (fun d : During (fun k => WidthPlan.W k) => nG d.i) => e.i.i)
    fun e => (e.i.hj.le).trans (PlanStageCodes.W_le_U _)

abbrev cR : Bench false (During fun e : During (fun d : During (fun k => WidthPlan.W k) => nG d.i) => e.i.j) :=
  cG.scan fun e => e.i.j

theorem gcR : cR.Instant b9 fun d => d.i.i.i := scan9 gcG _

theorem gR : cR.Grain (fun d => small d.i.i.i) fun d => d.i.j :=
  Grain.transfer (chopG nGW : cG.Grain (fun e => small e.i.i) During.j) (Instant.scan cG _)

theorem lR : cR.Grain (fun d => small d.i.i.i) During.j := chopG lG

theorem rank_word : cR.Grain (fun d => small d.i.i.i) fun d =>
    eqN (agrN d.i.i.i (gJ d.i.i.i d.i.j) d.j (gA d.i.i.i d.i.j)) 0 :=
  memWord gcR gR lR

theorem rank_grain : cG.Grain (fun e => small e.i.i) fun e =>
    (List.range e.i.j).countP fun l' => decide (agrN e.i.i (gJ e.i.i e.j) l' (gA e.i.i e.j) = 0) :=
  PlanCanList.count_grain (b := cG) (S := fun e => small e.i.i) (n := fun e => e.i.j) lG lS
    (fun e l' => decide (agrN e.i.i (gJ e.i.i e.j) l' (gA e.i.i e.j) = 0))
    (fun d => eqN (agrN d.i.i.i (gJ d.i.i.i d.i.j) d.j (gA d.i.i.i d.i.j)) 0)
    rank_word.dry (fun d => mem_pv _ _ _)

theorem dir_word : cG.Grain (fun e => small e.i.i) fun e =>
    eqN (agrN e.i.i (gJ e.i.i e.j) e.i.j (gA e.i.i e.j)) 0 :=
  memWord gcG (chopG nGW) lG

theorem dir_inner : cW.Dry (fun d => small d.i) (a (p w w)) fun d => ofList (0, 0) (dirL d.i d.j) :=
  PlanCanList.filter_dry (b := cW) (S := fun d => small d.i) (n := fun d => nG d.i) (t := p w w)
    nGW (SU (φ := During.i) fun d => nG_U _)
    (fun d g => decide (agrN d.i (gJ d.i g) d.j (gA d.i g) = 0))
    (fun e => eqN (agrN e.i.i (gJ e.i.i e.j) e.i.j (gA e.i.i e.j)) 0)
    (fun d g => (g, (List.range d.j).countP fun l' => decide (agrN d.i (gJ d.i g) l' (gA d.i g) = 0)))
    dir_word.dry (fun e => mem_pv _ _ _) (Dry.pair (chopG nGW).dry rank_grain.dry)

theorem dir_dry : b9.Dry small Dir fun k => Tape.tab (WidthPlan.W k) fun l => ofList (0, 0) (dirL k l) :=
  arrayG (t := a (p w w)) (WG inst91) (SU fun k => PlanStageCodes.W_le_U _) (fun k l => ofList (0, 0) (dirL k l))
    dir_inner

/-- **C3.** The charged tables. -/
theorem stage_charged' : b9.Dry small TCharged charged :=
  (Dry.pair groups_dry (Dry.pair flags_dry dir_dry)).congr fun k => (charged_eq k).symm

end

end Cube.PlanStageCharged


