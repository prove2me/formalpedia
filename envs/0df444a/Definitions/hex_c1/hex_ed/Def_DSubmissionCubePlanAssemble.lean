-- Prove2me | Definitions.hex_c1.hex_ed.Def_DSubmissionCubePlanAssemble
-- name    : DSubmissionCubePlanAssemble
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:33:22.433861+00:00
-- url     : https://prove2.me/theorems/c1ed1445-6f8a-5313-bd23-cd7e2cfa07ae
-- title:
--   D module Submission.Cube.PlanAssemble
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_76.hex_f2.Def_DSubmissionCubePlanAssembleMath
import Definitions.hex_28.hex_16.Def_DSubmissionCubePlanPortFacts2
import Definitions.hex_d0.hex_94.Def_DSubmissionCubePlanStageSpectraBounds
import Definitions.hex_11.hex_8b.Def_DSubmissionMultiscalePlanStageChargedKit
import Definitions.hex_2b.hex_dc.Def_DSubmissionMultiscaleCountingLabels
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! # Planner stage D3c: the assembly of the preparation (work item `stage_assemble`)

`stage_assemble' : b13.Dry small Prep target`, the statement of `Cube.PlannerSpec.stage_assemble`.

The preparation is the reference form `targetR` of `PlanAssembleMath` (`targetR_eq`): tuples,
tables and reads of the stored stage values only. Every table has `poly(small)` cells__m2fee64 (`m`,
`d`, `W`, `nK`, `nG`, `2^ell ≤ W`, members `≤ W`, one-entry tapes), each cell a constant
number of reads, so the whole assembly is `Dry` (cost polynomial in `small`):
* the pool values are projections of the `b13` environment (`mPar`, …, `mGr`), read on any
  bench `q` with `q.Instant b13 K` (`rd`), at no cost;
* the scalars are parameter words (`m`, `a`, `f`, `W`, `low`, …), the key words `ell`, `hs`,
  `hd` of the key encoding (`key_enc`), `V = 2^low` and the free scale `(2^((a+1)f))⁻¹`
  (a doubling loop of `(a+1)f ≤ k` steps, `cpowInvG`);
* tables are `arrayG` over a scan of the bench (`arr`), the index read by `chopG` (`ix`).

All generic lemmas are stated for an arbitrary bench `q` above `b13`, so the nested tables
(`mixR` under `m × nK`, `rowMR` under `m × nG × members`) reuse them on scans of scans. -/

namespace Cube.PlanAssemble
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Bench
open Cube.WidthPlan Cube.PlannerSpec
open Multiscale (Shape)
open Multiscale.PlannerSpec (Cell TGroup KeyEnc TKeys TTrees TVol TEnds TRoutes TSpec TCharged TLabel)
open AdaptiveDFT
noncomputable section

/-! ## Bounds: every table length is below `small` -/

theorem small_pow : Small (fun k : ℕ => 2 ^ k) small :=
  (Cube.PlanPortFacts2.small_size.add ((Small.self _).mono fun k => (Nat.lt_two_pow_self).le)).mono
    fun k => le_of_eq rfl

theorem exp_le_small (k : ℕ) : smallExp k ≤ small k := by
  have := (Nat.lt_two_pow_self (n := smallExp k)).le
  unfold small; omega

theorem one_sm (k : ℕ) : 1 ≤ small k := by
  have := Nat.one_le_two_pow (n := smallExp k); unfold small; omega

theorem m_sm (k : ℕ) : m k ≤ small k := (by unfold smallExp; omega : m k ≤ smallExp k).trans (exp_le_small k)

theorem a_sm (k : ℕ) : a k ≤ small k := (by unfold smallExp; omega : a k ≤ smallExp k).trans (exp_le_small k)

theorem f_sm (k : ℕ) : f k ≤ small k :=
  ((f_le k).trans (Nat.div_le_self _ _)).trans (le_small k)

theorem low_sm (k : ℕ) : low k ≤ small k := (low_le_k k).trans (le_small k)

theorem W_sm (k : ℕ) : W k ≤ small k := Cube.PlanPortFacts2.W_le_small k

theorem lb_eq (k : ℕ) : Cube.PlanStageSpectra.lb k = labelBits k := rfl

theorem pow2lb_sm (k : ℕ) : 2 ^ (2 * labelBits k) ≤ small k := Cube.PlanStageSpectra.pow_lb_small k

theorem d_sm (k : ℕ) : (Sh k).d ≤ small k := by
  have h1 := Cube.PlanStageSpectra.d_le_lb k
  have h2 := Cube.PlanStageSpectra.lb_lt k
  have h3 := Cube.PlanStageSpectra.pow_lb_le k
  have h4 := pow2lb_sm k
  rw [lb_eq] at h1 h2 h3
  omega

theorem nK_sm (k : ℕ) : nK k ≤ small k := (Cube.PlanStageSpectra.nK_le k).trans (pow2lb_sm k)

theorem nG_sm (k : ℕ) : nG k ≤ small k := by
  have h := Multiscale.CountingLabels.chargedGroups_length_sharp (Sh k)
  have h1 : 2 ^ (Sh k).L ≤ 2 ^ labelBits k :=
    Nat.pow_le_pow_right (by norm_num) (Cube.PlanStageSpectra.L_le_lb k)
  have h2 : 2 ^ ((Sh k).labelBits / 2) ≤ 2 ^ labelBits k :=
    Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
  have h3 : 2 ^ (2 * labelBits k) = 2 ^ labelBits k * 2 ^ labelBits k := by rw [two_mul, pow_add]
  have h4 := Nat.mul_le_mul h1 h2
  have h5 := pow2lb_sm k
  show (Sh k).chargedGroups.length ≤ small k
  rw [h3] at h5
  omega

theorem pell_sm (k e : ℕ) : 2 ^ ell k e ≤ small k := (two_pow_ell_le k e).trans (W_sm k)

theorem ell_sm (k e : ℕ) : ell k e ≤ small k := (Nat.lt_two_pow_self).le.trans (pell_sm k e)

theorem nM_le (k g : ℕ) : nMR k g ≤ W k := by
  by_cases hg : g < nG k
  · rw [nM_eq k g hg]
    refine (List.length_filter_le _ _).trans (le_of_eq ?_)
    exact Multiscale.Shape.labels_length (Sh k)
  · show ((Tape.tab (nG k) _ : Tape TGroup.T).look g (Ty.blank TGroup)).1 ≤ _
    rw [Tape.look_tab, if_neg hg]
    exact Nat.zero_le _

theorem nM_sm (k g : ℕ) : nMR k g ≤ small k := (nM_le k g).trans (W_sm k)

theorem scl_sm (k : ℕ) : (a k + 1) * f k ≤ small k := by
  have h1 := m_pos k
  have h2 : (a k + 1) * f k ≤ (m k + a k) * f k := Nat.mul_le_mul_right _ (by omega)
  have h3 := e_le k
  unfold e at h3
  exact h2.trans (h3.trans (low_sm k))

theorem V_pw (k : ℕ) : 2 ^ low k ≤ 2 ^ k := (V_eq k) ▸ Cube.PlanPortFacts2.V_le k

/-! ## The pool on `b13` -/

theorem mGr : b13.Moves (fun _ => 0) TGrades grades := Moves.snd (envNow b13)
theorem mEv : b13.Moves (fun _ => 0) TEv events := Moves.snd (Moves.fst (envNow b13))
theorem mLab : b13.Moves (fun _ => 0) TLabel labelCharts :=
  Moves.snd (Moves.fst (Moves.fst (envNow b13)))
theorem mCh : b13.Moves (fun _ => 0) TCharged charged :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (envNow b13))))
theorem mSpec : b13.Moves (fun _ => 0) TSpec spectra :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b13)))))
theorem mRoutes : b13.Moves (fun _ => 0) TRoutes freeRoutes :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b13))))))
theorem mEnds : b13.Moves (fun _ => 0) TEnds freeEnds :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b13)))))))
theorem mVol : b13.Moves (fun _ => 0) TVol vtapes :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst
    (envNow b13))))))))
theorem mRanks : b13.Moves (fun _ => 0) TRanks ranks :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst
    (Moves.fst (envNow b13)))))))))
theorem mTrees : b13.Moves (fun _ => 0) TTrees trees :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst
    (Moves.fst (Moves.fst (envNow b13))))))))))
theorem mKeys : b13.Moves (fun _ => 0) TKeys keyTab :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst
    (Moves.fst (Moves.fst (Moves.fst (envNow b13)))))))))))
theorem mPar : b13.Moves (fun _ => 0) Multiscale.PlanCanParams.Out params :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst
    (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b13)))))))))))))

theorem mS2 : b13.Moves (fun _ => 0) Multiscale.PlanCanParams.Scal2 fun k => (params k).2.2 :=
  Moves.snd (Moves.snd mPar)

theorem mm : b13.Moves (fun _ => 0) w m := Moves.fst (Moves.snd (Moves.snd mS2))
theorem ma : b13.Moves (fun _ => 0) w a :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd mS2)))))
theorem mW : b13.Moves (fun _ => 0) w W :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd mS2))))))
theorem mslots : b13.Moves (fun _ => 0) w slots :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd (Moves.snd mS2)))))))))
theorem mf : b13.Moves (fun _ => 0) w f :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd (Moves.snd (Moves.snd mS2))))))))))
theorem mlow : b13.Moves (fun _ => 0) w low :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd (Moves.snd (Moves.snd (Moves.snd mS2)))))))))))
theorem mtail : b13.Moves (fun _ => 0) w tail :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd mS2))))))))))))
theorem me : b13.Moves (fun _ => 0) w e :=
  Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd mS2)))))))))))))
theorem md : b13.Moves (fun _ => 0) w fun k => (Sh k).d := Moves.snd (Moves.snd (Moves.fst mPar))

theorem size13 {F : ℕ → ℕ} (h : ∀ k, F k ≤ small k) : Small b13.size F :=
  (small_pow : Small (fun k : ℕ => 2 ^ k) small).mono h

theorem mnK : b13.Moves (fun _ => 0) w nK := Moves.len (Moves.fst mKeys) (size13 nK_sm)
theorem mnG : b13.Moves (fun _ => 0) w nG := Moves.len (Moves.fst mCh) (size13 nG_sm)

/-! ## Generic reads on a bench above `b13` -/

theorem tab_zero {α : Type} (g : ℕ → α) : Tape.tab 0 g = Tape.empty α := by
  unfold Tape.tab Tape.empty; congr 1; funext i; exact i.elim0

/-- The blank value of any type. -/
theorem blankG : ∀ (t : Ty) {ι : Type} {b : Bench false ι} {S : ι → ℕ}, b.Dry S t fun _ => t.blank
  | .w, _, _, _ => Dry.wc 0
  | .c _, _, _, _ => PolyCan.zero
  | .p s t, _, _, _ => Dry.pair (blankG s) (blankG t)
  | .a t, _, _, _ =>
    Dry.congr (arrayG (n := fun _ => 0) (Grain.wc 0) (Small.const _ 0) (fun _ _ => t.blank) (blankG t))
      fun _ => tab_zero _

section Gen
variable {κ : Type} {q : Bench false κ} {K : κ → ℕ}

theorem rd (hq : q.Instant b13 K) {t : Ty} {x : ℕ → T t} (h : b13.Moves (fun _ => 0) t x) :
    q.Dry (fun y => small (K y)) t fun y => x (K y) :=
  (Moves.transfer h hq).dunes _

theorem smS {F : κ → ℕ} (hF : ∀ y, F y ≤ small (K y)) : Small (fun y => small (K y)) F :=
  ((Small.self small).reindex K).mono hF

theorem smB (hq : q.Instant b13 K) {F : κ → ℕ} (hF : ∀ y, F y ≤ small (K y)) : Small q.size F :=
  ((small_pow.reindex K).trans hq.covers).mono hF

theorem smP (hq : q.Instant b13 K) {F : κ → ℕ} (hF : ∀ y, F y ≤ 2 ^ K y) : Small q.size F :=
  (((Small.self fun k : ℕ => 2 ^ k).reindex K).trans hq.covers).mono hF

theorem grn (hq : q.Instant b13 K) {x : κ → ℕ} (hd : q.Dry (fun y => small (K y)) w x)
    (hb : ∀ y, x y ≤ small (K y)) : q.Grain (fun y => small (K y)) x :=
  ⟨hd, smB hq hb⟩

theorem arr (hq : q.Instant b13 K) {t : Ty} {n : κ → ℕ} (hn : q.Dry (fun y => small (K y)) w n)
    (hb : ∀ y, n y ≤ small (K y)) {F : κ → ℕ → T t}
    (hF : (q.scan n).Dry (fun d => small (K d.i)) t fun d => F d.i d.j) :
    q.Dry (fun y => small (K y)) (a t) fun y => Tape.tab (n y) (F y) :=
  arrayG (grn hq hn hb) (smS hb) F hF

theorem sI (hq : q.Instant b13 K) (n : κ → ℕ) : (q.scan n).Instant b13 fun d => K d.i :=
  (Instant.scan q n).next hq

theorem up {t : Ty} {x : κ → T t} (h : q.Dry (fun y => small (K y)) t x) (n : κ → ℕ) :
    (q.scan n).Dry (fun d => small (K d.i)) t fun d => x d.i :=
  Dry.transfer h (Instant.scan q n)

theorem ix (hq : q.Instant b13 K) {n : κ → ℕ} (hn : q.Dry (fun y => small (K y)) w n)
    (hb : ∀ y, n y ≤ small (K y)) : (q.scan n).Dry (fun d => small (K d.i)) w During.j :=
  (chopG (grn hq hn hb)).dry

/-! ### Scalars -/

theorem dm (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) w fun y => m (K y) := rd hq mm
theorem da (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) w fun y => a (K y) := rd hq ma
theorem df (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) w fun y => f (K y) := rd hq mf
theorem dlow (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) w fun y => low (K y) := rd hq mlow
theorem dd (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) w fun y => (Sh (K y)).d := rd hq md
theorem dnK (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) w fun y => nK (K y) := rd hq mnK
theorem dnG (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) w fun y => nG (K y) := rd hq mnG

theorem dma (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) w fun y => m (K y) + a (K y) :=
  ((grn hq (dm hq) fun y => m_sm _).add (grn hq (da hq) fun y => a_sm _)).dry

theorem dV (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) w fun y => V (K y) :=
  Dry.congr (Grain.twoPow (grn hq (dlow hq) fun y => low_sm _) (smS fun y => low_sm _)
    (smP hq fun y => V_pw _)).dry fun y => (V_eq _).symm

theorem dfH (hq : q.Instant b13 K) :
    q.Dry (fun y => small (K y)) w fun y => f (K y) * (2 * (m (K y) + a (K y))) :=
  Dry.congr (dlow hq) fun y => Nat.mul_comm _ _

theorem dscale (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) sc fun y => scaleR (K y) :=
  Multiscale.PlanStageCharged.cpowInvG
    (((grn hq (da hq) fun y => a_sm _).add (Grain.wc 1)).mul (grn hq (df hq) fun y => f_sm _))
    (smS fun y => scl_sm _)

theorem denc (hq : q.Instant b13 K) {E : κ → ℕ} (hE : q.Dry (fun y => small (K y)) w E) :
    q.Dry (fun y => small (K y)) KeyEnc fun y => (keyTab (K y)).1.look (E y) (Ty.blank KeyEnc) :=
  Dry.look (Dry.fst (rd hq mKeys)) hE

theorem dell (hq : q.Instant b13 K) {E : κ → ℕ} (hE : q.Dry (fun y => small (K y)) w E)
    (hlt : ∀ y, E y < nK (K y)) : q.Dry (fun y => small (K y)) w fun y => ell (K y) (E y) :=
  Dry.congr (Dry.snd (Dry.snd (Dry.fst (denc hq hE)))) fun y => by
    rw [Cube.PlanStageSpectra.key_enc _ _ (hlt y)]; rfl

theorem enc_hs (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).2.2.1.2.2.1 = (Sh k).hsOf σ := rfl
theorem enc_hd (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).2.2.1.2.2.2 = (Sh k).hdOf σ := rfl
theorem enc_ell (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).1.2.2 = (Sh k).ell σ := rfl

theorem dhs (hq : q.Instant b13 K) {E : κ → ℕ} (hE : q.Dry (fun y => small (K y)) w E)
    (hlt : ∀ y, E y < nK (K y)) :
    q.Dry (fun y => small (K y)) w fun y => (Sh (K y)).hsOf (key (K y) (E y)) :=
  Dry.congr (Dry.fst (Dry.snd (Dry.snd (Dry.fst (Dry.snd (Dry.snd (denc hq hE))))))) fun y => by
    rw [Cube.PlanStageSpectra.key_enc _ _ (hlt y), enc_hs]

theorem dhd (hq : q.Instant b13 K) {E : κ → ℕ} (hE : q.Dry (fun y => small (K y)) w E)
    (hlt : ∀ y, E y < nK (K y)) :
    q.Dry (fun y => small (K y)) w fun y => (Sh (K y)).hdOf (key (K y) (E y)) :=
  Dry.congr (Dry.snd (Dry.snd (Dry.snd (Dry.fst (Dry.snd (Dry.snd (denc hq hE))))))) fun y => by
    rw [Cube.PlanStageSpectra.key_enc _ _ (hlt y), enc_hd]

theorem dpell (hq : q.Instant b13 K) {E : κ → ℕ} (hE : q.Dry (fun y => small (K y)) w E)
    (hlt : ∀ y, E y < nK (K y)) : q.Dry (fun y => small (K y)) w fun y => 2 ^ ell (K y) (E y) :=
  (Grain.twoPow (grn hq (dell hq hE hlt) fun y => ell_sm _ _) (smS fun y => ell_sm _ _)
    (smB hq fun y => pell_sm _ _)).dry

/-- The one-entry rank tape `[1]`. -/
theorem done (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) (a w) fun _ => Edge.oneRank :=
  arr hq (n := fun _ => 1) (F := fun _ _ => 1) (Dry.wc 1) (fun y => one_sm _) (Dry.wc 1)

/-- The empty rank tape. -/
theorem dzero (hq : q.Instant b13 K) :
    q.Dry (fun y => small (K y)) (a w) fun _ => Tape.tab 0 fun _ => 0 :=
  arr hq (n := fun _ => 0) (F := fun _ _ => 0) (Dry.wc 0) (fun y => Nat.zero_le _) (Dry.wc 0)

/-! ### The boundary plan -/

theorem chirpG (hq : q.Instant b13 K) :
    q.Dry (fun y => small (K y)) Multiscale.BoundaryRAM.Phase fun y => chirpR (K y) := by
  have hT : q.Dry (fun y => small (K y)) (a FreeRectangleEndpointsRAM.Descriptor) fun y =>
      Tape.tab (W (K y)) fun l => (l, (vtapes (K y)).1) :=
    arr hq (rd hq mW) (fun y => W_sm _)
      (Dry.pair (ix hq (rd hq mW) fun y => W_sm _) (up (Dry.fst (rd hq mVol)) _))
  exact Dry.pair (Dry.pair (Dry.pair (Dry.pair (Dry.pair (dma hq) (dm hq))
    (Dry.pair (Dry.wc 0) (df hq))) Dry.one) (Dry.wc 1)) hT

theorem ingG (hq : q.Instant b13 K) :
    q.Dry (fun y => small (K y)) (a Multiscale.BoundaryRAM.Level) fun y => ingR (K y) :=
  arr hq (dd hq) (fun y => d_sm _)
    (Dry.pair (Dry.pair (up (df hq) _) (Dry.wc 1))
      (Dry.look (up (Dry.fst (Dry.fst (rd hq mTrees))) _) (ix hq (dd hq) fun y => d_sm _)))

theorem egG (hq : q.Instant b13 K) :
    q.Dry (fun y => small (K y)) (a (p Multiscale.BoundaryRAM.Level Multiscale.BoundaryRAM.Fold))
      fun y => egR (K y) :=
  arr hq (dd hq) (fun y => d_sm _)
    (Dry.pair
      (Dry.pair (Dry.pair (up (df hq) _) (Dry.wc 1))
        (Dry.look (up (Dry.fst (Dry.snd (Dry.fst (rd hq mTrees)))) _) (ix hq (dd hq) fun y => d_sm _)))
      (Dry.pair (Dry.pair (Dry.wc 1) (up (dV hq) _))
        (Dry.look (up (Dry.snd (Dry.snd (Dry.fst (rd hq mTrees)))) _) (ix hq (dd hq) fun y => d_sm _))))

theorem srcG (hq : q.Instant b13 K) {E : κ → ℕ} (hE : q.Dry (fun y => small (K y)) w E)
    (hlt : ∀ y, E y < nK (K y)) :
    q.Dry (fun y => small (K y)) (a FreeRectangleEndpointsRAM.Descriptor) fun y => srcR (K y) (E y) :=
  arr hq (dpell hq hE hlt) (fun y => pell_sm _ _)
    (Dry.pair
      (Dry.look (Dry.look (up (Dry.fst (Dry.snd (rd hq mTrees))) _) (up hE _))
        (ix hq (dpell hq hE hlt) fun y => pell_sm _ _))
      (Dry.look (Dry.fst (Dry.look (up (rd hq mEnds) _) (up hE _)))
        (ix hq (dpell hq hE hlt) fun y => pell_sm _ _)))

theorem dstG (hq : q.Instant b13 K) {E : κ → ℕ} (hE : q.Dry (fun y => small (K y)) w E)
    (hlt : ∀ y, E y < nK (K y)) :
    q.Dry (fun y => small (K y)) (a FreeRectangleEndpointsRAM.Descriptor) fun y => dstR (K y) (E y) :=
  arr hq (dpell hq hE hlt) (fun y => pell_sm _ _)
    (Dry.pair (Dry.wc 0)
      (Dry.look (Dry.snd (Dry.look (up (rd hq mEnds) _) (up hE _)))
        (ix hq (dpell hq hE hlt) fun y => pell_sm _ _)))

theorem queriesG (hq : q.Instant b13 K) {E : κ → ℕ} (hE : q.Dry (fun y => small (K y)) w E) :
    q.Dry (fun y => small (K y)) (a FreeQueryMixingRAM.Query) fun y => queriesR (K y) (E y) := by
  have hR : q.Dry (fun y => small (K y)) (a (a w)) fun y =>
      Tape.tab (m (K y)) fun j => (ranks (K y)).look j (Tape.empty _) :=
    arr hq (dm hq) (fun y => m_sm _) (Dry.look (up (rd hq mRanks) _) (ix hq (dm hq) fun y => m_sm _))
  have hA := Dry.fst (Dry.look (rd hq mRoutes) hE)
  have hB := Dry.snd (Dry.look (rd hq mRoutes) hE)
  have hT : q.Dry (fun y => small (K y)) (a FreeQueryMixingRAM.Query) fun y =>
      Tape.tab (m (K y)) fun j =>
        ((Tape.tab (m (K y)) fun j => (ranks (K y)).look j (Tape.empty _)).look j (Tape.empty _),
          ((freeRoutes (K y)).look (E y) (Ty.blank RoutesE)).1.look j (Tape.empty _),
          ((freeRoutes (K y)).look (E y) (Ty.blank RoutesE)).2.look j (Tape.empty _)) :=
    arr hq (dm hq) (fun y => m_sm _)
      (Dry.pair (Dry.look (up hR _) (ix hq (dm hq) fun y => m_sm _))
        (Dry.pair (Dry.look (up hA _) (ix hq (dm hq) fun y => m_sm _))
          (Dry.look (up hB _) (ix hq (dm hq) fun y => m_sm _))))
  exact Dry.congr hT fun y => rfl

theorem freePlanG (hq : q.Instant b13 K) {E : κ → ℕ} (hE : q.Dry (fun y => small (K y)) w E)
    (hlt : ∀ y, E y < nK (K y)) :
    q.Dry (fun y => small (K y)) FreeRectangleBoundaryRAM.Plan fun y => freePlanR (K y) (E y) := by
  have cfg := fun {h : κ → ℕ} (hh : q.Dry (fun y => small (K y)) w h) =>
    Dry.pair (Dry.pair (Dry.pair (dma hq) (dm hq)) (Dry.pair hh (df hq))) (dscale hq)
  exact Dry.pair (Dry.pair (Dry.pair (cfg (dhs hq hE hlt)) (Dry.wc 1)) (srcG hq hE hlt))
    (Dry.pair (Dry.pair (Dry.pair (Dry.pair (dell hq hE hlt) (dV hq)) (Dry.wc 1))
        (Dry.pair (Dry.look (rd hq mSpec) hE) (queriesG hq hE)))
      (Dry.pair (Dry.pair (cfg (dhd hq hE hlt)) (Dry.wc 1)) (dstG hq hE hlt)))

theorem freePrepG (hq : q.Instant b13 K) :
    q.Dry (fun y => small (K y)) PreparedGradeBoundaryRAM.Plan fun y => freePrepR (K y) :=
  Dry.pair (Dry.pair (Dry.wc 1) (dV hq))
    (Dry.pair (dzero hq)
      (Dry.pair (Dry.snd (Dry.snd (rd hq mTrees)))
        (arr hq (dnK hq) (fun y => nK_sm _)
          (Dry.pair (Dry.wc 1) (Dry.pair (blankG _)
            (freePlanG (sI hq _) (ix hq (dnK hq) fun y => nK_sm _) fun d => d.hj))))))

/-! ### The charged plans -/

theorem dgrp (hq : q.Instant b13 K) {G : κ → ℕ} (hG : q.Dry (fun y => small (K y)) w G) :
    q.Dry (fun y => small (K y)) TGroup fun y => grpR (K y) (G y) :=
  Dry.look (Dry.fst (rd hq mCh)) hG

theorem dnM (hq : q.Instant b13 K) {G : κ → ℕ} (hG : q.Dry (fun y => small (K y)) w G) :
    q.Dry (fun y => small (K y)) w fun y => nMR (K y) (G y) :=
  Dry.fst (dgrp hq hG)

theorem dcR (hq : q.Instant b13 K) {G X : κ → ℕ} (hG : q.Dry (fun y => small (K y)) w G)
    (hX : q.Dry (fun y => small (K y)) w X) :
    q.Dry (fun y => small (K y)) w fun y => cR (K y) (G y) (X y) :=
  Dry.look (Dry.snd (Dry.snd (dgrp hq hG))) hX

theorem dlab (hq : q.Instant b13 K) {C : κ → ℕ} (hC : q.Dry (fun y => small (K y)) w C) :
    q.Dry (fun y => small (K y)) LabelE fun y => labR (K y) (C y) :=
  Dry.look (rd hq mLab) hC

theorem rowMG (hq : q.Instant b13 K) {G J : κ → ℕ} (hG : q.Dry (fun y => small (K y)) w G)
    (hJ : q.Dry (fun y => small (K y)) w J) :
    q.Dry (fun y => small (K y)) (a (a Cell)) fun y => rowMR (K y) (G y) (J y) :=
  arr hq (dnM hq hG) (fun y => nM_sm _ _)
    (Dry.look (Dry.fst (dlab (sI hq _) (dcR (sI hq _) (up hG _)
      (ix hq (dnM hq hG) fun y => nM_sm _ _)))) (up hJ _))

theorem memRG (hq : q.Instant b13 K) {G J : κ → ℕ} (hG : q.Dry (fun y => small (K y)) w G)
    (hJ : q.Dry (fun y => small (K y)) w J) :
    q.Dry (fun y => small (K y)) (a ChargedRectangleSourceRAM.Descriptor) fun y =>
      memR (K y) (G y) (J y) :=
  arr hq (dnM hq hG) (fun y => nM_sm _ _)
    (Dry.pair (dcR (sI hq _) (up hG _) (ix hq (dnM hq hG) fun y => nM_sm _ _))
      (Dry.look (Dry.snd (dlab (sI hq _) (dcR (sI hq _) (up hG _)
        (ix hq (dnM hq hG) fun y => nM_sm _ _)))) (up hJ _)))

theorem dflags (hq : q.Instant b13 K) {J : κ → ℕ} (hJ : q.Dry (fun y => small (K y)) w J) :
    q.Dry (fun y => small (K y)) (a w) fun y => flagsR (K y) (J y) :=
  Dry.look (Dry.fst (Dry.snd (rd hq mCh))) hJ

theorem drank (hq : q.Instant b13 K) {J : κ → ℕ} (hJ : q.Dry (fun y => small (K y)) w J) :
    q.Dry (fun y => small (K y)) (a w) fun y => (ranks (K y)).look (J y) (Tape.empty _) :=
  Dry.look (rd hq mRanks) hJ

theorem chPlanG (hq : q.Instant b13 K) {G : κ → ℕ} (hG : q.Dry (fun y => small (K y)) w G) :
    q.Dry (fun y => small (K y)) ChargedRectangleBoundaryRAM.Plan fun y => chPlanR (K y) (G y) := by
  have hM : q.Dry (fun y => small (K y)) ChargedRectangleReadoutRAM.Maps fun y =>
      Tape.tab (m (K y)) fun j => rowMR (K y) (G y) j :=
    arr hq (dm hq) (fun y => m_sm _)
      (rowMG (sI hq _) (up hG _) (ix hq (dm hq) fun y => m_sm _))
  have hQ : q.Dry (fun y => small (K y)) (a ChargedRectangleQueriesRAM.Query) fun y =>
      Tape.tab (m (K y)) fun j => ((flagsR (K y) j, f (K y) * (2 * (m (K y) + a (K y)))),
        (ranks (K y)).look j (Tape.empty _), memR (K y) (G y) j) :=
    arr hq (dm hq) (fun y => m_sm _)
      (Dry.pair (Dry.pair (dflags (sI hq _) (ix hq (dm hq) fun y => m_sm _)) (dfH (sI hq _)))
        (Dry.pair (drank (sI hq _) (ix hq (dm hq) fun y => m_sm _))
          (memRG (sI hq _) (up hG _) (ix hq (dm hq) fun y => m_sm _))))
  exact Dry.pair (Dry.pair (Dry.pair (dnM hq hG) (Dry.pair (Dry.wc 1) (dV hq)))
    (Dry.pair (Dry.fst (Dry.snd (dgrp hq hG))) hM)) hQ

theorem chPrepG (hq : q.Instant b13 K) :
    q.Dry (fun y => small (K y)) PreparedGradeBoundaryRAM.Plan fun y => chPrepR (K y) :=
  Dry.pair (Dry.pair (Dry.wc 1) (dV hq))
    (Dry.pair (drank hq (dm hq))
      (Dry.pair (Dry.snd (Dry.snd (rd hq mCh)))
        (arr hq (dnG hq) (fun y => nG_sm _)
          (Dry.pair (Dry.wc 0) (Dry.pair (chPlanG (sI hq _) (ix hq (dnG hq) fun y => nG_sm _))
            (blankG _))))))

theorem boundaryG (hq : q.Instant b13 K) :
    q.Dry (fun y => small (K y)) Multiscale.BoundaryRAM.Plan fun y => boundaryR (K y) :=
  Dry.pair (Dry.pair (Dry.pair (chirpG hq) (ingG hq))
    (Dry.pair (freePrepG hq) (Dry.pair (egG hq) (chirpG hq)))) (chPrepG hq)

/-! ### The edge plans -/

theorem mixG (hq : q.Instant b13 K) {J E : κ → ℕ} (hJ : q.Dry (fun y => small (K y)) w J)
    (hE : q.Dry (fun y => small (K y)) w E) (hlt : ∀ y, E y < nK (K y)) :
    q.Dry (fun y => small (K y)) FreeRectangleBoundaryRAM.MixPlan fun y => mixR (K y) (J y) (E y) := by
  have hA := Dry.fst (Dry.look (rd hq mRoutes) hE)
  have hB := Dry.snd (Dry.look (rd hq mRoutes) hE)
  exact Dry.pair (Dry.pair (Dry.pair (dell hq hE hlt) (dV hq)) (Dry.wc 1))
    (Dry.pair (Dry.look (rd hq mSpec) hE)
      (arr hq (Dry.wc 1) (fun y => one_sm _)
        (Dry.pair (done (sI hq _))
          (Dry.pair (Dry.look (up hA _) (up hJ _)) (Dry.look (up hB _) (up hJ _))))))

theorem chPlan1G (hq : q.Instant b13 K) {G J : κ → ℕ} (hG : q.Dry (fun y => small (K y)) w G)
    (hJ : q.Dry (fun y => small (K y)) w J) :
    q.Dry (fun y => small (K y)) ChargedRectangleBoundaryRAM.Plan fun y =>
      chPlan1R (K y) (G y) (J y) := by
  have hM : q.Dry (fun y => small (K y)) ChargedRectangleReadoutRAM.Maps fun y =>
      Tape.tab 1 fun _ => rowMR (K y) (G y) (J y) :=
    arr hq (Dry.wc 1) (fun y => one_sm _) (up (rowMG hq hG hJ) _)
  have hQ : q.Dry (fun y => small (K y)) (a ChargedRectangleQueriesRAM.Query) fun y =>
      Tape.tab 1 fun _ => ((flagsR (K y) (J y), f (K y) * (2 * (m (K y) + a (K y)))),
        Edge.oneRank, memR (K y) (G y) (J y)) :=
    arr hq (Dry.wc 1) (fun y => one_sm _)
      (up (Dry.pair (Dry.pair (dflags hq hJ) (dfH hq)) (Dry.pair (done hq) (memRG hq hG hJ))) _)
  exact Dry.pair (Dry.pair (Dry.pair (dnM hq hG) (Dry.pair (Dry.wc 1) (dV hq)))
    (Dry.pair (Dry.fst (Dry.snd (dgrp hq hG))) hM)) hQ

theorem chPrep1G (hq : q.Instant b13 K) {J : κ → ℕ} (hJ : q.Dry (fun y => small (K y)) w J) :
    q.Dry (fun y => small (K y)) PreparedGradeBoundaryRAM.Plan fun y => chPrep1R (K y) (J y) :=
  Dry.pair (Dry.pair (Dry.wc 1) (dV hq))
    (Dry.pair (dzero hq)
      (Dry.pair (Dry.snd (Dry.snd (rd hq mCh)))
        (arr hq (dnG hq) (fun y => nG_sm _)
          (Dry.pair (Dry.wc 0)
            (Dry.pair (chPlan1G (sI hq _) (ix hq (dnG hq) fun y => nG_sm _) (up hJ _)) (blankG _))))))

theorem edgeG (hq : q.Instant b13 K) :
    q.Dry (fun y => small (K y)) Edge.Plan fun y => edgeR (K y) := by
  have hX : q.Dry (fun y => small (K y)) (a (a FreeRectangleBoundaryRAM.MixPlan)) fun y =>
      Tape.tab (m (K y)) fun j => Tape.tab (nK (K y)) fun e => mixR (K y) j e :=
    arr hq (dm hq) (fun y => m_sm _)
      (arr (sI hq _) (dnK (sI hq _)) (fun d => nK_sm _)
        (mixG (sI (sI hq _) _) (up (ix hq (dm hq) fun y => m_sm _) _)
          (ix (sI hq _) (dnK (sI hq _)) fun d => nK_sm _) fun d => d.hj))
  have hY : q.Dry (fun y => small (K y)) (a PreparedGradeBoundaryRAM.Plan) fun y =>
      Tape.tab (m (K y)) fun j => chPrep1R (K y) j :=
    arr hq (dm hq) (fun y => m_sm _) (chPrep1G (sI hq _) (ix hq (dm hq) fun y => m_sm _))
  exact Dry.pair (boundaryG hq) (Dry.pair hX hY)

theorem QG (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) CPlan fun y => QR (K y) :=
  Dry.pair (Dry.pair (edgeG hq) (rd hq mEv))
    (Dry.pair (Dry.pair (rd hq me) (Dry.snd (rd hq mGr)))
      (Dry.pair (Dry.fst (rd hq mGr)) (Dry.snd (rd hq mVol))))

theorem targetG (hq : q.Instant b13 K) : q.Dry (fun y => small (K y)) Prep fun y => targetR (K y) :=
  Dry.pair (Dry.pair (rd hq mtail)
      (Dry.pair (Dry.pair (rd hq mW) (rd hq mslots))
        (Dry.pair (Grain.twoPow (grn hq (dlow hq) fun y => low_sm _) (smS fun y => low_sm _)
          (smP hq fun y => V_pw _)).dry (rd hq mslots))))
    (QG hq)

end Gen

theorem i13 : b13.Instant b13 id := ⟨envNow b13, Small.self _⟩

/-- **Stage D3c (assembly)**, `Cube.PlannerSpec.stage_assemble`. -/
theorem stage_assemble' : b13.Dry small Prep target :=
  Dry.congr (targetG i13) targetR_eq

end
end Cube.PlanAssemble


