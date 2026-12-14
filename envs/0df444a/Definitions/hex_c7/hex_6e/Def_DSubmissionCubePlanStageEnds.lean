-- Prove2me | Definitions.hex_c7.hex_6e.Def_DSubmissionCubePlanStageEnds
-- name    : DSubmissionCubePlanStageEnds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:56:18.273163+00:00
-- url     : https://prove2.me/theorems/c76e37d8-f755-5611-b7d5-3995b6d23e29
-- title:
--   D module Submission.Cube.PlanStageEnds
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_2d.hex_11.Def_DSubmissionMultiscalePlanStageEndsRAM
import Definitions.hex_aa.hex_9a.Def_DSubmissionCubePlanStageEndsMath
import Definitions.hex_28.hex_16.Def_DSubmissionCubePlanPortFacts2
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Planner stage B1: the endpoint charts

`stage_ends' : Lin b6 nEnds TEnds freeEnds` (work item B1 of `PlannerSpec`).

* **Math** (`PlanStageEndsMath`). For a realized key every local label `l` names a red source
  `srcLoc` and a blue destination `dstLoc` (coset coordinates), so its endpoint charts are the
  column lifts `liftColumns (Tsrc k e) f`, `liftColumns (Tdst k e) f` of one source and one
  destination column table per key (`src_entry`, `dst_entry`, `freeEnds_eq`). The tables are
  `endTab` of the inside matrices `srcM`/`dstM`, functions of the key encoding only.
* **RAM** (`PlanStageEndsRAM`). `key_moves`: from the numeric key data the two matrix tapes
  and the two column tables are `Dry` (polynomial in `small`), each table is lifted once
  (`lift_moves`, `V + f`) and shared by the `2^ell` entries of its side.
* **Here.** Read the parameters, the key tape and the plain order from the `b6`
  environment, run `key_moves` for every key (`arrayM`), and bound the cost by
  `nEnds·V + poly(small)`.

The per-key local-label enumeration does not enter the RAM side: a side tape is `2^ell`
copies of one chart, so only `src_entry`/`dst_entry` (math) see the labels.

Cube port of `Multiscale/PlanStageEnds.lean` (credit to its authors): the cube `b6`, the cube
math layer `Cube/PlanStageEndsMath.lean`, the generic RAM layer `Multiscale/PlanStageEndsRAM.lean`
unchanged, and the cube numeric facts of `Cube/PlanPortFacts2.lean` in place of
`PlanStageVTapes.ma_lin/vol_eq/V_le` and `PlanStageCodes.L_le_labelBits/W_le_small`. -/

namespace Cube.PlanStageEnds
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.ChartDigits Cube.PlannerSpec Cube.WidthPlan
open Multiscale (Shape)
open Multiscale.PlannerSpec (KeyEnc TKeys Cell TEnds maskCode finTab)
open Multiscale.PlanStageEnds
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns)
noncomputable section

/-! ## Size bounds -/

theorem smallExp_lin : ∃ C, ∀ k, smallExp k ≤ C * (k + 1) := by
  obtain ⟨C1, h1⟩ := Cube.PlanPortFacts2.ma_lin
  obtain ⟨C2, h2⟩ := Cube.PlanStageParams.labelBits_lin
  refine ⟨3 * C1 + 4 * C2 + 1, fun k => ?_⟩
  have := h1 k
  have := h2 k
  have := Cube.PlanPortFacts2.L_le_labelBits k
  have := twice_t_le k
  have e : (3 * C1 + 4 * C2 + 1) * (k + 1) = 3 * (C1 * (k + 1)) + 4 * (C2 * (k + 1)) + (k + 1) := by
    ring
  rw [e]; unfold smallExp; omega

theorem small_size : Small (fun k : ℕ => 2 ^ k) fun k => 2 ^ smallExp k := by
  obtain ⟨C, hC⟩ := smallExp_lin
  exact (Multiscale.PlanCanParams.pow_lin C).mono fun k => Nat.pow_le_pow_right (by norm_num) (hC k)

theorem pow_smallExp_le (k : ℕ) : 2 ^ smallExp k ≤ small k := Nat.le_add_right _ _

theorem hB6 : Bd b6 small smallExp := ⟨(Small.self small).mono pow_smallExp_le, small_size⟩

theorem lb_le (k : ℕ) : labelBits k ≤ smallExp k := by unfold smallExp; omega
theorem L_le (k : ℕ) : Policy.L k ≤ smallExp k := by unfold smallExp; omega
theorem ma_le (k : ℕ) : 2 * (m k + a k) ≤ smallExp k := by unfold smallExp; omega
theorem lt_pow (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem nK_le (k : ℕ) : nK k ≤ 2 ^ smallExp k := by
  have h := Multiscale.InputsWidth.keyList_length_le (Sh k) (Bk k)
  have e : 2 ^ (Sh k).labelBits * 2 ^ (Sh k).labelBits = 2 ^ (2 * labelBits k) := by
    rw [← pow_add, two_mul]; rfl
  rw [e] at h
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (by unfold smallExp; omega))

theorem ell_le' (k e : ℕ) : ell k e ≤ labelBits k := Multiscale.InputsWidth.ell_le (Sh k) (key k e)

theorem ell_le_Z (k e : ℕ) : ell k e ≤ smallExp k := (ell_le' k e).trans (lb_le k)

theorem two_ell_le (k e : ℕ) : 2 ^ ell k e ≤ W k := Nat.pow_le_pow_right (by norm_num) (ell_le' k e)

theorem f_le_k (k : ℕ) : f k ≤ k := (f_le k).trans (Nat.div_le_self _ _)

/-! ## Values of the key encoding -/

theorem finTab_le (n : ℕ) (g : Fin n → ℕ) (B : ℕ) (hg : ∀ i, g i ≤ B) (r : ℕ) :
    lk (finTab n g) r ≤ B := by
  unfold lk finTab
  rw [Tape.look_tab]
  split_ifs with h
  · exact hg _
  · exact Nat.zero_le _

theorem dm_eq (k e : ℕ) : dmE k e = maskCode (key k e).D := by simp only [dmE, KE, keyEnc]
theorem sp_eq (k e : ℕ) :
    spT k e = finTab ((Sh k).L - 1) fun i => ((Sh k).srcPos (key k e) i).val := by
  simp only [spT, KE, keyEnc]
theorem dp_eq (k e : ℕ) :
    dpT k e = finTab ((Sh k).L - 1) fun i => ((Sh k).dstPos (key k e) i).val := by
  simp only [dpT, KE, keyEnc]

theorem dm_lt (k e : ℕ) : dmE k e < 2 ^ Policy.L k := by
  rw [dm_eq, maskCode_digits]
  exact digits_lt _ (fun n => by split_ifs <;> omega) _

theorem dm_le (k e : ℕ) : dmE k e ≤ 2 ^ smallExp k :=
  (dm_lt k e).le.trans (Nat.pow_le_pow_right (by norm_num) (L_le k))

theorem pt_le (k e : ℕ) : ptE k e ≤ 2 ^ smallExp k := by
  rw [← pt_eq]
  exact ((Fin.isLt _).le.trans (L_le k)).trans (lt_pow _)

theorem hs_le (k e : ℕ) : hsE k e ≤ 2 ^ smallExp k := by
  rw [← hs_eq]
  have : (Sh k).hsOf (key k e) ≤ 1 := by unfold Shape.hsOf; split_ifs <;> omega
  exact this.trans Nat.one_le_two_pow

theorem sp_le (k e r : ℕ) : lk (spT k e) r ≤ smallExp k := by
  rw [sp_eq]; exact finTab_le _ _ _ (fun _ => (Fin.isLt _).le.trans (L_le k)) r
theorem dp_le (k e r : ℕ) : lk (dpT k e) r ≤ smallExp k := by
  rw [dp_eq]; exact finTab_le _ _ _ (fun _ => (Fin.isLt _).le.trans (L_le k)) r
theorem pp_le (k r : ℕ) : lk (ppT k) r ≤ smallExp k :=
  finTab_le _ _ _ (fun _ => (Fin.isLt _).le.trans (L_le k)) r

/-! ## Reading the `b6` environment -/

theorem hPar : b6.Moves (fun _ => 0) Multiscale.PlanCanParams.Out params :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b6))))))

theorem hKT : b6.Moves (fun _ => 0) TKeys keyTab :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (envNow b6))))

theorem hLm : b6.Moves (fun _ => 0) w Policy.L := Moves.fst (Moves.snd (Moves.fst hPar))

theorem hm : b6.Moves (fun _ => 0) w m :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar))))

theorem ha : b6.Moves (fun _ => 0) w Cube.WidthPlan.a :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar)))))))

theorem hf : b6.Moves (fun _ => 0) w f :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar))))))))))))

theorem hKeys : b6.Moves (fun _ => 0) (a KeyEnc) fun k => Tape.tab (nK k) fun e => KE k e :=
  Moves.fst hKT

theorem hPP : b6.Moves (fun _ => 0) (a w) ppT := Moves.snd hKT

theorem nL : b6.Nick Policy.L := ⟨hLm, hB6.wm fun k => (L_le k).trans (lt_pow _)⟩
theorem nm : b6.Nick m := ⟨hm, hB6.wm fun k => (by have := ma_le k; omega : m k ≤ _).trans (lt_pow _)⟩
theorem na : b6.Nick Cube.WidthPlan.a := ⟨ha, hB6.wm fun k => (by have := ma_le k; omega : a k ≤ _).trans (lt_pow _)⟩
theorem nf : b6.Nick f := ⟨hf, (Small.self _).mono fun k => (f_le_k k).trans (lt_pow _)⟩

theorem nnK : b6.Nick nK :=
  have hs : Small b6.size nK := hB6.wm nK_le
  ⟨(Moves.len hKeys (hs.mono fun k => by rw [Tape.len_tab])).congr fun k => Tape.len_tab _ _, hs⟩

/-! ## One key -/

/-- The bench of one key. -/
abbrev cK : Bench false (During nK) := b6.scan nK

theorem iK : cK.Instant b6 During.i := Instant.scan b6 nK

theorem nUp {x : ℕ → ℕ} (h : b6.Nick x) : cK.Nick fun d => x d.i := Nick.transfer h iK

theorem hKE : cK.Moves (fun _ => 0) KeyEnc fun d => KE d.i d.j := by
  have h1 : cK.Moves (fun _ => 0) (a KeyEnc) fun d => Tape.tab (nK d.i) fun e => KE d.i e :=
    Moves.transfer hKeys iK
  have h2 : cK.Moves (fun _ => 0) w fun d => d.j := (chop nnK).close
  exact Moves.pick (b := cK) (W := fun _ => 0) (t := KeyEnc) (n := fun (d : During nK) => nK d.i)
    (k := fun (d : During nK) => d.j) (fun (d : During nK) (e : ℕ) => KE d.i e) h1 h2 fun d => d.hj

theorem nField {x : ℕ → ℕ → ℕ} (h : cK.Moves (fun _ => 0) w fun d => x d.i d.j)
    (hb : ∀ k e, x k e ≤ 2 ^ smallExp k) : cK.Nick fun d => x d.i d.j :=
  ⟨h, (hB6.up nK).wm fun d => hb d.i d.j⟩

/-- The two side tapes of key `e`. -/
def sides (k e : ℕ) : T (p (a (a Cell)) (a (a Cell))) :=
  (Tape.tab (2 ^ ell k e) fun _ => liftColumns (Tsrc k e) (f k),
   Tape.tab (2 ^ ell k e) fun _ => liftColumns (Tdst k e) (f k))

theorem one_key : ∃ D : ℕ, cK.Moves (fun d => V d.i + f d.i + 2 ^ ell d.i d.j + (small d.i + 2) ^ D)
    (p (a (a Cell)) (a (a Cell))) fun d => sides d.i d.j := by
  have hB := hB6.up nK
  have ndm : cK.Nick fun d => dmE d.i d.j := nField (Moves.fst (Moves.fst hKE)) dm_le
  have npt : cK.Nick fun d => ptE d.i d.j :=
    nField (Moves.fst (Moves.fst (Moves.snd (Moves.snd hKE)))) pt_le
  have nhs : cK.Nick fun d => hsE d.i d.j :=
    nField (Moves.fst (Moves.snd (Moves.snd (Moves.fst (Moves.snd (Moves.snd hKE)))))) hs_le
  have nell : cK.Nick fun d => ellE d.i d.j :=
    nField (Moves.snd (Moves.snd (Moves.fst hKE))) fun k e => by
      rw [ell_eq]; exact (ell_le_Z k e).trans (lt_pow _)
  have gnl : cK.Grain (fun d => small d.i) fun d => 2 ^ ellE d.i d.j :=
    Grain.twoPow (nell.grain _) (hB.lin fun d => by rw [ell_eq]; exact ell_le_Z _ _)
      (hB.pw fun d => by rw [ell_eq]; exact ell_le_Z _ _)
  have hsp : cK.Moves (fun _ => 0) (a w) fun d => spT d.i d.j :=
    Moves.fst (Moves.fst (Moves.snd (Moves.snd (Moves.snd hKE))))
  have hdp : cK.Moves (fun _ => 0) (a w) fun d => dpT d.i d.j :=
    Moves.fst (Moves.snd (Moves.fst (Moves.snd (Moves.snd (Moves.snd hKE)))))
  have hV0 : Small (fun k : ℕ => 2 ^ k) fun k => (2 ^ (2 * (m k + a k))) ^ f k :=
    (Small.self _).mono fun k => by rw [Cube.PlanPortFacts2.vol_eq]; exact Cube.PlanPortFacts2.V_le k
  have hV : Small cK.size fun d => (2 ^ (2 * (m d.i + a d.i))) ^ f d.i := hV0.reindex During.i
  obtain ⟨D, h⟩ := key_moves hB (nUp nL) (nUp nm) (nUp na) (nUp nf) ndm npt nhs gnl hsp hdp
    (Moves.transfer hPP iK) (fun d => L_le d.i) (fun d => Cube.PlanStageParams.L_le_a d.i)
    (fun d => ma_le d.i) (fun d r => sp_le d.i d.j r) (fun d r => dp_le d.i d.j r)
    (fun d r => pp_le d.i r) hV
  refine ⟨D, Moves.congr (h.weaken (Dom.of_le fun d => ?_)) fun d => ?_⟩
  · simp only [Cube.PlanPortFacts2.vol_eq, ell_eq]; exact le_rfl
  · simp only [sides, ell_eq, Tsrc, Tdst]

/-! ## The stage -/

theorem cost_le (D k : ℕ) :
    nK k + ∑ e ∈ range (nK k), (V k + f k + 2 ^ ell k e + (small k + 2) ^ D) ≤
      nEnds k * V k + nK k * (k + W k + (small k + 2) ^ D + 1) := by
  have h1 : ∑ e ∈ range (nK k), (V k + f k + 2 ^ ell k e + (small k + 2) ^ D) ≤
      ∑ e ∈ range (nK k), (2 * 2 ^ ell k e * V k + (k + W k + (small k + 2) ^ D)) :=
    sum_le_sum fun e _ => by
      have := two_ell_le k e
      have := f_le_k k
      have : V k ≤ 2 * 2 ^ ell k e * V k :=
        Nat.le_mul_of_pos_left _ (by have := Nat.one_le_two_pow (n := ell k e); omega)
      omega
  have h2 : ∑ e ∈ range (nK k), (2 * 2 ^ ell k e * V k + (k + W k + (small k + 2) ^ D)) =
      nEnds k * V k + nK k * (k + W k + (small k + 2) ^ D) := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, nEnds, sum_mul]
  have h3 : nK k * (k + W k + (small k + 2) ^ D + 1) = nK k * (k + W k + (small k + 2) ^ D) + nK k := by
    ring
  omega

theorem small_G (D : ℕ) : Small small fun k => nK k * (k + W k + (small k + 2) ^ D + 1) := by
  have hs : Small small fun k => small k + 2 := (Small.self _).add (Small.const _ 2)
  refine ((Small.self small).mul ((((Small.self small).add (Small.self small)).add (hs.pow D)).add
    (Small.const _ 1))).mono fun k => Nat.mul_le_mul ((nK_le k).trans (pow_smallExp_le k)) ?_
  have := le_small k
  have := Cube.PlanPortFacts2.W_le_small k
  omega

/-- **B1.** The endpoint charts: `nEnds` tapes of length `V`. -/
theorem stage_ends' : Lin b6 nEnds TEnds freeEnds := by
  obtain ⟨D, h⟩ := one_key
  have hA := arrayM (t := p (a (a Cell)) (a (a Cell)))
    (u := fun k e => V k + f k + 2 ^ ell k e + (small k + 2) ^ D) nnK (fun k e => sides k e) h
  refine Lin.of_moves (hA.congr fun k => (freeEnds_eq k).symm) (cost_le D) (small_G D)

end
end Cube.PlanStageEnds


