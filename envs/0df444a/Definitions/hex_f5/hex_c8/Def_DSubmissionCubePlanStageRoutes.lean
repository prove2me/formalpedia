-- Prove2me | Definitions.hex_f5.hex_c8.Def_DSubmissionCubePlanStageRoutes
-- name    : DSubmissionCubePlanStageRoutes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:14:44.758253+00:00
-- url     : https://prove2.me/theorems/f5c8a8c6-b1d5-5653-851c-4aea8d050ae1
-- title:
--   D module Submission.Cube.PlanStageRoutes
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_c3.hex_a5.Def_DSubmissionMultiscalePlanStageRoutesDry
import Definitions.hex_06.hex_b9.Def_DSubmissionCubePlanStageRoutesMath
import Definitions.hex_c7.hex_6e.Def_DSubmissionCubePlanStageEnds
import Definitions.hex_28.hex_16.Def_DSubmissionCubePlanPortFacts2
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_aa.hex_9a.Def_DSubmissionCubePlanStageEndsMath
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_d0.hex_68.Def_DSubmissionMultiscalePlanStageRoutesTab
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_2d.hex_11.Def_DSubmissionMultiscalePlanStageEndsRAM
import Definitions.hex_2a.hex_e7.Def_DSubmissionMultiscalePlanStageRoutesMath
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Planner stage B2: the route charts

`stage_routes' : Lin b7 nRoutes TRoutes freeRoutes` (work item B2 of `PlannerSpec`).

* **Math** (`PlanStageRoutesMath`). For a realized key `e`, a query `j < m` and a local label `l`,
  the source route chart of the red source `srcLoc k e l` is the column lift of the numeric table
  `RS k e j l`, the destination route chart of the blue destination `dstLoc k e l` that of
  `RD k e j l` (`freeRoutes_eq`). The tables read the key encoding, the parameter tables, the letter
  tape `vlT` of the coset label (coset coordinates at the pivots of the key's forms) and the blue
  bits `colourNat` of the key colouring.
* **Evaluation** (`PlanStageRoutesEv`, `…Tab`, `…Gen`, `…Dry`). Every word formula of the route
  tables is `Dry` (polynomial in `small`) from the free numeric data (`KD`); one chart is the table,
  bound and lifted once by `PlannerPoC.lift_moves`: `V + f + poly` (`route_src_moves`,
  `route_dst_moves`).
* **Here.** Read the parameters, the codes and the key tape from the `b7` environment; per key bind
  `2^ell`, then two nested arrays over `j < m` and `l < 2^ell` of single charts; an array over the
  keys; the cost is `nRoutes · V + poly(small)`.

Cube port of `Multiscale/PlanStageRoutes.lean` (credit to its authors), together with the width-`k`
section of `Multiscale/PlanStageRoutesGen.lean` (`RS_eq`, `RD_eq`): the cube `b7`, the cube math
layer `Cube/PlanStageRoutesMath.lean`, the cube B1 facts of `Cube/PlanStageEnds.lean`, the generic
evaluation layers `Multiscale/PlanStageRoutes{Ev,Tab,Gen,Dry}.lean` unchanged (`KD`,
`route_src_moves`, `route_dst_moves`), and the cube numeric facts of `Cube/PlanPortFacts2.lean` in
place of `PlanStageVTapes.vol_eq/V_le` and `PlanStageCodes.W_le_small`. -/

namespace Cube.PlanStageRoutes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.ChartDigits Cube.PlannerSpec Cube.WidthPlan
open Multiscale (Shape)
open Multiscale.PlannerSpec (KeyEnc TKeys TCodes TRoutes Cell finTab)
open Multiscale.PlanStageEnds (Bd lk)
open Multiscale.PlanStageRoutes (KD route_src_moves route_dst_moves bd_tr)
open Cube.PlanStageEnds (KE dmE ellE ptE hsE spT dpT ppT nField hB6 L_le ma_le lb_le
  lt_pow nK_le ell_le_Z two_ell_le f_le_k dm_lt pt_le hs_le sp_le dp_le pp_le pow_smallExp_le
  finTab_le)
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns)
noncomputable section

/-! ## The tables as plain-number functions (the width-`k` section of `PlanStageRoutesGen`) -/

section Plan
open Multiscale.PlanStageRoutes (RSp RDp)

theorem RS_eq (k e j l : ℕ) : RS k e j l = RSp (m k) (a k) (Policy.L k) j l (ellE k e) (dmE k e) (ptE k e)
    (psE k e) (hsE k e) (ccE k e) (rT k) (offT k) (ooT k) (ppT k) (spT k e) (ddT k e) (fcT k e) (flT k e) :=
  rfl

theorem RD_eq (k e j l : ℕ) : RD k e j l = RDp (m k) (a k) (Policy.L k) j l (ellE k e) (dmE k e) (ptE k e)
    (hsE k e) (ccE k e) (rT k) (offT k) (ooT k) (ppT k) (dpT k e) (ddT k e) (fcT k e) (flT k e) :=
  rfl

end Plan

/-! ## Bounds of width `k` -/

theorem LL_le (k : ℕ) : Policy.L k * Policy.L k ≤ 2 ^ smallExp k := by
  have h1 : Policy.L k * Policy.L k ≤ 2 ^ Policy.L k * 2 ^ Policy.L k :=
    Nat.mul_le_mul (lt_pow _) (lt_pow _)
  rw [← pow_add] at h1
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by unfold smallExp; omega))

theorem or_le (k p : ℕ) : lk (offT k) p + lk (rT k) p ≤ smallExp k :=
  (Cube.PlanStageSpectra.hor_k k p).trans (lb_le k)

theorem oo_le (k p : ℕ) : lk (ooT k) p ≤ 2 ^ smallExp k := by
  unfold ooT codes
  refine finTab_le _ _ _ (fun q => ?_) p
  have h1 := (Sh k).outOffset_add_le_total q
  have h2 : (Sh k).outTotal ≤ a k := Nat.le_add_right _ _
  have h3 := ma_le k
  have h4 := lt_pow (smallExp k)
  omega

theorem dd_le (k e p : ℕ) : lk (ddT k e) p ≤ 2 ^ smallExp k := by
  simp only [ddT, KE, keyEnc]
  exact finTab_le _ _ _ (fun q => ((Cube.PlanStageSpectra.dOff_le_ell _ _ q).trans
    ((Cube.PlanStageSpectra.ell_le_lb _ _).trans (lb_le k))).trans (lt_pow _)) p

theorem fc_le (k e p : ℕ) : lk (fcT k e) p ≤ 2 ^ smallExp k := by
  simp only [fcT, KE, keyEnc]
  exact finTab_le _ _ _ (fun q => (Cube.PlanStageSpectra.loc_lt _ _).le.trans
    (Nat.pow_le_pow_right (by norm_num) ((Cube.PlanStageSpectra.r_le_lb _ q).trans (lb_le k)))) p

theorem fl_le (k e p : ℕ) : lk (flT k e) p ≤ 2 ^ smallExp k := by
  simp only [flT, KE, keyEnc]
  exact finTab_le _ _ _ (fun q => (Nat.lt_succ_iff.1 (ZMod.val_lt _)).trans Nat.one_le_two_pow) p

theorem cc_le (k e : ℕ) : ccE k e ≤ 2 ^ smallExp k := by
  rw [cc_eq]
  exact ((Sh k).labelCode_lt _).le.trans (Nat.pow_le_pow_right (by norm_num) (lb_le k))

theorem ps_le (k e : ℕ) : psE k e ≤ 2 ^ smallExp k := by
  rw [← ps_eq]
  exact ((Fin.isLt _).le.trans (L_le k)).trans (lt_pow _)

/-! ## Reading the `b7` environment -/

theorem hB7 : Bd b7 small smallExp := ⟨hB6.s, hB6.w⟩

theorem hPar : b7.Moves (fun _ => 0) Multiscale.PlanCanParams.Out params :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b7)))))))

theorem hCodes : b7.Moves (fun _ => 0) TCodes codes :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b7))))))

theorem hKT : b7.Moves (fun _ => 0) TKeys keyTab :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b7)))))

theorem hLm : b7.Moves (fun _ => 0) w Policy.L := Moves.fst (Moves.snd (Moves.fst hPar))

theorem hm : b7.Moves (fun _ => 0) w m :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar))))

theorem ha : b7.Moves (fun _ => 0) w a :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar)))))))

theorem hf : b7.Moves (fun _ => 0) w f :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar))))))))))))

theorem hrT : b7.Moves (fun _ => 0) (a w) rT :=
  Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.fst (Moves.snd hPar)))))

theorem hoffT : b7.Moves (fun _ => 0) (a w) offT := Moves.fst (Moves.fst hCodes)
theorem hooT : b7.Moves (fun _ => 0) (a w) ooT := Moves.snd (Moves.fst hCodes)

theorem hKeys : b7.Moves (fun _ => 0) (a KeyEnc) fun k => Tape.tab (nK k) fun e => KE k e :=
  Moves.fst hKT

theorem hPP : b7.Moves (fun _ => 0) (a w) ppT := Moves.snd hKT

theorem nL : b7.Nick Policy.L := ⟨hLm, hB7.wm fun k => (L_le k).trans (lt_pow _)⟩
theorem nm : b7.Nick m := ⟨hm, hB7.wm fun k => (by have := ma_le k; omega : m k ≤ _).trans (lt_pow _)⟩
theorem na : b7.Nick a := ⟨ha, hB7.wm fun k => (by have := ma_le k; omega : a k ≤ _).trans (lt_pow _)⟩
theorem nf : b7.Nick f := ⟨hf, (Small.self _).mono fun k => (f_le_k k).trans (lt_pow _)⟩

theorem nnK : b7.Nick nK :=
  have hs : Small b7.size nK := hB7.wm nK_le
  ⟨(Moves.len hKeys (hs.mono fun k => by rw [Tape.len_tab])).congr fun k => Tape.len_tab _ _, hs⟩

/-! ## The benches -/

/-- One key. -/
abbrev cK : Bench false (During nK) := b7.scan nK
/-- One key, with `2^ell` bound. -/
abbrev cK' : Bench false (During nK) := cK.extend w fun d => 2 ^ ell d.i d.j
/-- One query of one key. -/
abbrev cJ : Bench false (During fun d : During nK => m d.i) := cK'.scan fun d => m d.i
/-- One local label of one query of one key. -/
abbrev cL : Bench false (During fun d : During (fun d : During nK => m d.i) => 2 ^ ell d.i.i d.i.j) :=
  cJ.scan fun d => 2 ^ ell d.i.i d.i.j

theorem iK : cK.Instant b7 During.i := Instant.scan b7 nK
theorem iK' : cK'.Instant cK id := Instant.extend cK _
theorem iJ : cJ.Instant cK' During.i := Instant.scan cK' _
theorem iL : cL.Instant cJ During.i := Instant.scan cJ _
theorem iLK : cL.Instant cK fun d => d.i.i := ⟨(iL.next (iJ.next iK')).prep, (iL.next (iJ.next iK')).covers⟩
theorem iL7 : cL.Instant b7 fun d => d.i.i.i := ⟨(iLK.next iK).prep, (iLK.next iK).covers⟩

theorem hKE : cK.Moves (fun _ => 0) KeyEnc fun d => KE d.i d.j := by
  have h1 : cK.Moves (fun _ => 0) (a KeyEnc) fun d => Tape.tab (nK d.i) fun e => KE d.i e :=
    Moves.transfer hKeys iK
  have h2 : cK.Moves (fun _ => 0) w fun d => d.j := (chop nnK).close
  exact Moves.pick (b := cK) (W := fun _ => 0) (t := KeyEnc) (n := fun (d : During nK) => nK d.i)
    (k := fun (d : During nK) => d.j) (fun (d : During nK) (e : ℕ) => KE d.i e) h1 h2 fun d => d.hj

/-! ## Words and tapes on the label bench -/

abbrev SL : (During fun d : During (fun d : During nK => m d.i) => 2 ^ ell d.i.i d.i.j) → ℕ :=
  fun d => small d.i.i.i

theorem hBL : Bd cL SL fun d => smallExp d.i.i.i := bd_tr hB7 iL7

theorem g7 {x : ℕ → ℕ} (h : b7.Nick x) : cL.Grain SL fun d => x d.i.i.i :=
  (Nick.transfer h iL7).grain SL

theorem d7 {T : ℕ → Tape ℕ} (h : b7.Moves (fun _ => 0) (a w) T) : cL.Dry SL (a w) fun d => T d.i.i.i :=
  (Moves.transfer h iL7).dunes SL

theorem gK {x : ℕ → ℕ → ℕ} (h : cK.Moves (fun _ => 0) w fun d => x d.i d.j) (hb : ∀ k e, x k e ≤ 2 ^ smallExp k) :
    cL.Grain SL fun d => x d.i.i.i d.i.i.j :=
  ⟨(Moves.transfer h iLK).dunes SL, hBL.wm fun _ => hb _ _⟩

theorem dK {T : ℕ → ℕ → Tape ℕ} (h : cK.Moves (fun _ => 0) (a w) fun d => T d.i d.j) :
    cL.Dry SL (a w) fun d => T d.i.i.i d.i.i.j :=
  (Moves.transfer h iLK).dunes SL

theorem two_ell_Z (k e : ℕ) : 2 ^ ell k e ≤ 2 ^ smallExp k :=
  Nat.pow_le_pow_right (by norm_num) (ell_le_Z k e)

theorem n2 : cK'.Nick fun d => 2 ^ ell d.i d.j :=
  ⟨cherry (t := w) cK _, (hB7.up nK).wm fun d => two_ell_Z d.i d.j⟩

theorem nmK' : cK'.Nick fun d => m d.i := by
  have h1 : cK.Nick fun d => m d.i := Nick.transfer nm iK
  have h2 := Nick.transfer h1 iK'
  exact h2

theorem gj : cL.Grain SL fun d => d.i.j :=
  (Nick.transfer (chop nmK') iL).grain SL

theorem gl : cL.Grain SL fun d => d.j :=
  (chop (Nick.transfer n2 iJ)).grain SL

/-- The key data of one route chart. -/
theorem KL_data : KD cL SL (fun d => smallExp d.i.i.i) (fun d => m d.i.i.i) (fun d => a d.i.i.i)
    (fun d => Policy.L d.i.i.i) (fun d => d.i.j) (fun d => d.j) (fun d => ellE d.i.i.i d.i.i.j)
    (fun d => dmE d.i.i.i d.i.i.j) (fun d => ptE d.i.i.i d.i.i.j) (fun d => psE d.i.i.i d.i.i.j)
    (fun d => hsE d.i.i.i d.i.i.j) (fun d => ccE d.i.i.i d.i.i.j)
    (fun d => rT d.i.i.i) (fun d => offT d.i.i.i) (fun d => ooT d.i.i.i) (fun d => ppT d.i.i.i)
    (fun d => spT d.i.i.i d.i.i.j) (fun d => dpT d.i.i.i d.i.i.j) (fun d => ddT d.i.i.i d.i.i.j)
    (fun d => fcT d.i.i.i d.i.i.j) (fun d => flT d.i.i.i d.i.i.j) where
  B := hBL
  gm := g7 nm
  ga := g7 na
  gL := g7 nL
  gj := gj
  gx := gl
  gell := gK (x := ellE) (Moves.snd (Moves.snd (Moves.fst hKE))) fun k e => by
    rw [Cube.PlanStageEnds.ell_eq]; exact (ell_le_Z k e).trans (lt_pow _)
  gdm := gK (x := dmE) (Moves.fst (Moves.fst hKE)) Cube.PlanStageEnds.dm_le
  gpt := gK (x := ptE) (Moves.fst (Moves.fst (Moves.snd (Moves.snd hKE)))) pt_le
  gps := gK (x := psE) (Moves.fst (Moves.snd (Moves.fst (Moves.snd (Moves.snd hKE))))) ps_le
  ghs := gK (x := hsE) (Moves.fst (Moves.snd (Moves.snd (Moves.fst (Moves.snd (Moves.snd hKE)))))) hs_le
  gcc := gK (x := ccE) (Moves.fst (Moves.snd (Moves.fst hKE))) cc_le
  dr := d7 hrT
  doff := d7 hoffT
  doo := d7 hooT
  dpp := d7 hPP
  dsp := dK (T := spT) (Moves.fst (Moves.fst (Moves.snd (Moves.snd (Moves.snd hKE)))))
  ddp := dK (T := dpT) (Moves.fst (Moves.snd (Moves.fst (Moves.snd (Moves.snd (Moves.snd hKE))))))
  ddd := dK (T := ddT) (Moves.snd (Moves.snd (Moves.fst (Moves.snd (Moves.snd (Moves.snd hKE))))))
  dfc := dK (T := fcT) (Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd hKE)))))
  dfl := dK (T := flT) (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd hKE)))))
  maZ := fun d => ma_le _
  LZ := fun d => L_le _
  LL := fun d => LL_le _
  dmL := fun d => dm_lt _ _
  ellZ := fun d => by rw [Cube.PlanStageEnds.ell_eq]; exact ell_le_Z _ _
  orZ := fun d p => or_le _ p
  ooB := fun d p => oo_le _ p
  ppB := fun d p => (pp_le _ p).trans (lt_pow _)
  spB := fun d p => (sp_le _ _ p).trans (lt_pow _)
  dpB := fun d p => (dp_le _ _ p).trans (lt_pow _)
  ddB := fun d p => dd_le _ _ p
  fcB := fun d p => fc_le _ _ p
  flB := fun d p => fl_le _ _ p

/-! ## One key -/

theorem hV0 : Small (fun k : ℕ => 2 ^ k) fun k => (2 ^ (2 * (m k + a k))) ^ f k :=
  (Small.self _).mono fun k => by rw [Cube.PlanPortFacts2.vol_eq]; exact Cube.PlanPortFacts2.V_le k

theorem nfL : cL.Nick fun d => f d.i.i.i := Nick.transfer nf iL7

theorem b7_size (k : ℕ) : b7.size k = 2 ^ k := rfl

theorem hVL : Small cL.size fun d => (2 ^ (2 * (m d.i.i.i + a d.i.i.i))) ^ f d.i.i.i := by
  have h7 : Small b7.size fun k => (2 ^ (2 * (m k + a k))) ^ f k := by
    rw [show b7.size = fun k => 2 ^ k from funext b7_size]; exact hV0
  exact (Small.reindex (B := b7.size) (F := fun k => (2 ^ (2 * (m k + a k))) ^ f k) h7
    (fun d : During fun d : During (fun d : During nK => m d.i) => 2 ^ ell d.i.i d.i.j => d.i.i.i)).trans
    iL7.covers

/-- The cost of one key, `P = (small + 2)^D`. -/
def costJ (k e P : ℕ) : ℕ := m k + m k * (2 ^ ell k e + 2 ^ ell k e * (V k + f k + P))

/-- The source and destination route banks of one key. -/
def banks (k e : ℕ) : T (p (a (a (a Cell))) (a (a (a Cell)))) :=
  (Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l => liftColumns (RS k e j l) (f k),
   Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l => liftColumns (RD k e j l) (f k))

theorem sum_c (n c : ℕ) : ∑ _j ∈ range n, c = n * c := by
  rw [sum_const, card_range, smul_eq_mul]

theorem pow_DD (x E D : ℕ) (h : E ≤ D) : (x + 2) ^ E ≤ (x + 2) ^ D := Nat.pow_le_pow_right (by omega) h

theorem srcL : ∃ D : ℕ, cL.Moves (fun d => V d.i.i.i + f d.i.i.i + (small d.i.i.i + 2) ^ D) (a Cell)
    fun d => liftColumns (RS d.i.i.i d.i.i.j d.i.j d.j) (f d.i.i.i) := by
  obtain ⟨D, h⟩ := route_src_moves KL_data nfL hVL
  exact ⟨D, (h.weaken (Dom.of_le fun d => by simp only [SL, Cube.PlanPortFacts2.vol_eq]; exact le_rfl)).congr
    fun d => rfl⟩

theorem dstL : ∃ D : ℕ, cL.Moves (fun d => V d.i.i.i + f d.i.i.i + (small d.i.i.i + 2) ^ D) (a Cell)
    fun d => liftColumns (RD d.i.i.i d.i.i.j d.i.j d.j) (f d.i.i.i) := by
  obtain ⟨D, h⟩ := route_dst_moves KL_data nfL hVL
  exact ⟨D, (h.weaken (Dom.of_le fun d => by simp only [SL, Cube.PlanPortFacts2.vol_eq]; exact le_rfl)).congr
    fun d => rfl⟩

theorem n2J : cJ.Nick fun d => 2 ^ ell d.i.i d.i.j :=
  Nick.transfer (x := fun d : During nK => 2 ^ ell d.i d.j) n2 iJ

/-- One bank (source or destination) of one key, from its single charts. -/
theorem bank {R : ℕ → ℕ → ℕ → ℕ → Tape (ℕ × ℕ)} {D : ℕ}
    (h : cL.Moves (fun d => V d.i.i.i + f d.i.i.i + (small d.i.i.i + 2) ^ D) (a Cell)
      fun d => liftColumns (R d.i.i.i d.i.i.j d.i.j d.j) (f d.i.i.i)) :
    cK'.Moves (fun d => costJ d.i d.j ((small d.i + 2) ^ D)) (a (a (a Cell)))
      fun d => Tape.tab (m d.i) fun j => Tape.tab (2 ^ ell d.i d.j) fun l => liftColumns (R d.i d.j j l) (f d.i) := by
  have aS := arrayM (b := cJ) (t := a Cell) (n := fun d => 2 ^ ell d.i.i d.i.j)
    (u := fun d _ => V d.i.i + f d.i.i + (small d.i.i + 2) ^ D) n2J
    (fun d l => liftColumns (R d.i.i d.i.j d.j l) (f d.i.i)) h
  have bS := arrayM (b := cK') (t := a (a Cell)) (n := fun d => m d.i)
    (u := fun d _ => 2 ^ ell d.i d.j + ∑ _l ∈ range (2 ^ ell d.i d.j), (V d.i + f d.i + (small d.i + 2) ^ D))
    nmK' (fun d j => Tape.tab (2 ^ ell d.i d.j) fun l => liftColumns (R d.i d.j j l) (f d.i)) aS
  exact bS.weaken (Dom.of_le fun d => by simp only [sum_c, costJ]; exact le_rfl)

theorem g2K : cK.Grain (fun d => small d.i) fun d => 2 ^ ell d.i d.j := by
  have hB := hB7.up nK
  have nell : cK.Nick fun d => ellE d.i d.j :=
    ⟨Moves.snd (Moves.snd (Moves.fst hKE)), hB.wm fun d => by
      rw [Cube.PlanStageEnds.ell_eq]; exact (ell_le_Z _ _).trans (lt_pow _)⟩
  exact (Grain.twoPow (nell.grain _) (hB.lin fun d => by rw [Cube.PlanStageEnds.ell_eq]; exact ell_le_Z _ _)
      (hB.pw fun d => by rw [Cube.PlanStageEnds.ell_eq]; exact ell_le_Z _ _)).congr
      fun d => by rw [Cube.PlanStageEnds.ell_eq]

theorem one_key : ∃ D D' : ℕ, cK.Moves (fun d => 2 * costJ d.i d.j ((small d.i + 2) ^ D) + (small d.i + 2) ^ D')
    (p (a (a (a Cell))) (a (a (a Cell)))) fun d => banks d.i d.j := by
  obtain ⟨D1, hS⟩ := srcL
  obtain ⟨D2, hD⟩ := dstL
  have hS' := bank (D := max D1 D2) (hS.weaken (Dom.of_le fun d => by
    have := pow_DD (small d.i.i.i) D1 _ (le_max_left D1 D2); omega))
  have hD' := bank (D := max D1 D2) (hD.weaken (Dom.of_le fun d => by
    have := pow_DD (small d.i.i.i) D2 _ (le_max_right D1 D2); omega))
  have hpair : cK'.Moves (fun d => 2 * costJ d.i d.j ((small d.i + 2) ^ max D1 D2))
      (p (a (a (a Cell))) (a (a (a Cell)))) fun d => banks d.i d.j :=
    Moves.pair (hS'.weaken (Dom.of_le fun d => by omega)) (hD'.weaken (Dom.of_le fun d => by omega))
  obtain ⟨D', hE⟩ := g2K.dry
  exact ⟨max D1 D2, D', caseM (hE.weaken (Dom.of_le fun d => Nat.le_add_left _ _))
    (hpair.weaken (Dom.of_le fun d => by omega))⟩

/-! ## The stage -/

/-- The polynomial part of one key. -/
def polyK (D D' k : ℕ) : ℕ := 2 * (m k + m k * (W k + W k * (k + (small k + 2) ^ D))) + (small k + 2) ^ D' + 1

theorem key_le (D D' k e : ℕ) : 2 * costJ k e ((small k + 2) ^ D) + (small k + 2) ^ D' ≤
    2 * m k * 2 ^ ell k e * V k + (polyK D D' k - 1) := by
  have hE := Cube.PlanStageEnds.two_ell_le k e
  have hf := f_le_k k
  have h1 : m k * (2 ^ ell k e + 2 ^ ell k e * (V k + f k + (small k + 2) ^ D)) =
      m k * 2 ^ ell k e * V k + m k * (2 ^ ell k e + 2 ^ ell k e * (f k + (small k + 2) ^ D)) := by ring
  have h2 : m k * (2 ^ ell k e + 2 ^ ell k e * (f k + (small k + 2) ^ D)) ≤
      m k * (W k + W k * (k + (small k + 2) ^ D)) := by gcongr
  unfold costJ polyK
  rw [h1]
  have h3 : 2 * (m k * 2 ^ ell k e * V k) = 2 * m k * 2 ^ ell k e * V k := by ring
  omega

theorem cost_le (D D' k : ℕ) :
    nK k + ∑ e ∈ range (nK k), (2 * costJ k e ((small k + 2) ^ D) + (small k + 2) ^ D') ≤
      nRoutes k * V k + nK k * polyK D D' k := by
  have h1 := sum_le_sum fun e (_ : e ∈ range (nK k)) => key_le D D' k e
  have h2 : ∑ e ∈ range (nK k), (2 * m k * 2 ^ ell k e * V k + (polyK D D' k - 1)) =
      nRoutes k * V k + nK k * (polyK D D' k - 1) := by
    rw [sum_add_distrib, sum_c, nRoutes, sum_mul]
  have h3 : nK k * polyK D D' k = nK k * (polyK D D' k - 1) + nK k := by
    have : 1 ≤ polyK D D' k := by unfold polyK; omega
    rw [show polyK D D' k = (polyK D D' k - 1) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  omega

theorem small_G (D D' : ℕ) : Small small fun k => nK k * polyK D D' k := by
  have hs : Small small fun k => small k + 2 := (Small.self _).add (Small.const _ 2)
  have hm : Small small m := (Small.self small).mono fun k => by
    have := ma_le k; have := lt_pow (smallExp k); have := pow_smallExp_le k; omega
  have hW : Small small W := (Small.self small).mono Cube.PlanPortFacts2.W_le_small
  have hk : Small small fun k => k := (Small.self small).mono le_small
  refine ((Small.self small).mul ((((Small.const _ 2).mul (hm.add (hm.mul (hW.add (hW.mul (hk.add (hs.pow D))))))).add
    (hs.pow D')).add (Small.const _ 1))).mono fun k => Nat.mul_le_mul ((Cube.PlanStageEnds.nK_le k).trans (pow_smallExp_le k)) ?_
  unfold polyK; exact le_rfl

/-- **B2.** The route charts: `nRoutes` tapes of length `V`. -/
theorem stage_routes' : Lin b7 nRoutes TRoutes freeRoutes := by
  obtain ⟨D, D', h⟩ := one_key
  have hA := arrayM (t := p (a (a (a Cell))) (a (a (a Cell))))
    (u := fun k e => 2 * costJ k e ((small k + 2) ^ D) + (small k + 2) ^ D') nnK (fun k e => banks k e) h
  exact Lin.of_moves (hA.congr fun k => (freeRoutes_eq k).symm) (cost_le D D') (small_G D D')

end
end Cube.PlanStageRoutes


