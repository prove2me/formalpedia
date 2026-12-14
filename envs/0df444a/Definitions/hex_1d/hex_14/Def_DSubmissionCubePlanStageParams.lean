-- Prove2me | Definitions.hex_1d.hex_14.Def_DSubmissionCubePlanStageParams
-- name    : DSubmissionCubePlanStageParams
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:03:00.467789+00:00
-- url     : https://prove2.me/theorems/1d14cf65-b423-5c9c-a4d5-fd4e96099bb9
-- title:
--   D module Submission.Cube.PlanStageParams
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_ab.hex_3e.Def_DSubmissionCubePolicy
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_6d.hex_9c.Def_DSubmissionMultiscalePolicy
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Cube planner, work item P0: the parameter tuple

`PlanStageParams.stage_params : b0.Dry id Out params`, the statement of
`Cube.PlannerSpec.stage_params`.

Port of `Multiscale.PlanCanParams.dry` (credit to its authors; the generic combinators
`logG`, `sqrtG`, `sumG`, `Budget`, `oddLG`, `blocksG`, `blockSizeG`, `prefixG`, `blockBitsG`,
`capacityG`, `lin_of_eventually` are imported from there unchanged). Cube changes:
* `z = ⌊u/2⌋ - 16⌊√u⌋` (`sqrtG`, as in `PlanEvents.policy_m_grain`);
* the feasibility word tests `2L + z + 2 ≤ capacity` (`feasG`, the multiscale one has `2z`);
* `R = slots = 2^m` and `reserve = m` (no binomial, no ceiling logarithm);
* the linear budget bounds `beta_lin`, `labelBits_lin` from `Cube.WidthPlan.eventually_f_pos`. -/

namespace Cube.PlanStageParams
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Filter Bench
open Multiscale.PlanCanList (count_grain findD_grain)
open Multiscale.PlanCanParams (grain_sub grain_lift logG sqrtG sumG pow_lin Budget oddLG
  oddL_small blocksG blocks_small blockSizeG prefixG blockBitsG capacityG find?_getD_eq
  lin_of_eventually beta_lt oddL_le bitsAt_le Out env)
open Multiscale.Policy (oddL blocks blockBits capacity)
open Cube.Policy (beta L d)
open Cube.PlannerSpec (params blkN rN)
noncomputable section

/-! ## The cube feasibility word -/

section Feas
universe U
variable {ι : Type U} {b : Bench false ι} {S : ι → ℕ} {β : ι → ℕ}

/-- **Feasibility test** of the cube policy (copy of `PlanCanParams.feasG` with `z` for `2z`). -/
theorem feasG {z : ι → ℕ} (hB : Budget b S β) (hz : b.Grain S z) :
    ∃ pv : ι → ℕ, b.Grain S pv ∧ ∀ i, (1 ≤ oddL (β i) ∧
      (∀ j < blocks (oddL (β i)), 1 ≤ blockBits (β i) j) ∧
      2 * oddL (β i) + z i + 2 ≤ capacity (β i)) ↔ pv i ≠ 0 := by
  have hL := oddLG hB
  have hD := blocksG hB
  have f1 := (Grain.wc 0).cmp hL
  have hB' := hB.lift (fun i => blocks (oddL (β i)))
  have j := chopG hD
  have zb := (blockBitsG hB' j fun d => d.hj).cmp (Grain.wc 1)
  have cnt := count_grain hD (blocks_small hB) (fun i j => decide (blockBits (β i) j = 0)) _ zb.dry
    (fun d => by simp only [decide_eq_true_eq]; split_ifs <;> omega)
  have f2 := cnt.cmp (Grain.wc 1)
  have thr := (((Grain.wc 2).mul hL).add hz).add (Grain.wc 2)
  have f3 := grain_sub (Grain.wc 1) ((capacityG hB).cmp thr)
  refine ⟨_, (f1.mul f2).mul f3, fun i => ?_⟩
  have e2 : (∀ j < blocks (oddL (β i)), 1 ≤ blockBits (β i) j) ↔
      (List.range (blocks (oddL (β i)))).countP (fun j => decide (blockBits (β i) j = 0)) = 0 := by
    rw [List.countP_eq_zero]
    simp only [List.mem_range, decide_eq_true_eq]
    exact ⟨fun h j hj => by have := h j hj; omega, fun h j hj => by have := h j hj; omega⟩
  rw [e2]
  simp only [mul_ne_zero_iff]
  split_ifs <;> omega

end Feas

/-! ## Linear bounds -/

open Cube.WidthPlan in
theorem fold_bounds (k : ℕ) (hf : 0 < f k) :
    reserve k + labelBits k < k ∧ 2 * (m k + a k) ≤ k := by
  have h1 := f_pos_imp k hf
  have h2 : 2 * (m k + a k) ≤ k - (reserve k + labelBits k) := by
    unfold f at hf
    exact (Nat.div_pos_iff.1 hf).2
  exact ⟨h1, by omega⟩

open Cube.WidthPlan in
theorem L_le_a (k : ℕ) : L k ≤ Cube.WidthPlan.a k + 1 := by
  unfold Cube.WidthPlan.a Multiscale.Shape.auxDim; rw [shape_L]; omega

theorem beta_lin : ∃ C, ∀ k, beta k < C * (k + 1) := by
  obtain ⟨C, hC⟩ := lin_of_eventually (fun k => beta k + 1) 7 (by
    filter_upwards [Cube.WidthPlan.eventually_f_pos] with k hf
    have h1 := (fold_bounds k hf).2
    have h2 := L_le_a k
    have h3 := beta_lt (beta k)
    change beta k < 2 * L k + 4 at h3
    omega)
  exact ⟨C, fun k => by have := hC k; omega⟩

theorem labelBits_lin : ∃ C, ∀ k, Cube.WidthPlan.labelBits k ≤ C * (k + 1) :=
  lin_of_eventually Cube.WidthPlan.labelBits 1 (by
    filter_upwards [Cube.WidthPlan.eventually_f_pos] with k hf
    have := (fold_bounds k hf).1
    omega)

/-! ## Read-back of the block search -/

theorem blkN_eq (k : ℕ) (p : Fin (L k)) : blkN k p = Cube.WidthPlan.blk k p :=
  find?_getD_eq (Cube.WidthPlan.exists_block k p) (d k) (Cube.WidthPlan.blk_lt k p)

theorem blkN_lt (k p : ℕ) (hp : p < L k) : blkN k p < d k := by
  rw [blkN_eq k ⟨p, hp⟩]; exact Cube.WidthPlan.blk_lt k _

theorem rN_eq (k : ℕ) (p : Fin (L k)) : rN k p = (Cube.WidthPlan.shape k).r p := by
  unfold rN; rw [blkN_eq]; rfl

theorem labelBits_eq (k : ℕ) : Cube.WidthPlan.labelBits k = ∑ p ∈ range (L k), rN k p := by
  unfold Cube.WidthPlan.labelBits Multiscale.Shape.labelBits
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun p _ => (rN_eq k p).symm

theorem a_eq (k : ℕ) :
    Cube.WidthPlan.a k = ∑ p ∈ range (L k), (2 ^ rN k p - 1) + (L k - 1) := by
  unfold Cube.WidthPlan.a Multiscale.Shape.auxDim Multiscale.Shape.outTotal
  rw [← Fin.sum_univ_eq_sum_range (fun p => 2 ^ rN k p - 1)]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [rN_eq k p]

theorem rN_le (k p : ℕ) : rN k p ≤ 2 * beta k := bitsAt_le _ _

/-! ## The stage -/

theorem u_le (k : ℕ) : Cube.Policy.u k ≤ k := PlanEvents.policy_u_le k

/-- **P0.** The cube parameter tuple from the width `k`, work polynomial in `k`. -/
theorem stage_params : env.Dry id Out params := by
  have hw : Small env.size id := (Small.self _).mono fun i => Nat.lt_two_pow_self.le
  have hk : env.Grain id id := ⟨PolyCan.id, hw⟩
  -- the query count
  have hu : env.Grain id Cube.Policy.u := PlanEvents.policy_u_grain
  have huS : Small id Cube.Policy.u := (Small.self id).mono u_le
  have hs := sqrtG hu huS
  have hz : env.Grain id Cube.Policy.z :=
    (grain_sub (hu.div (Grain.wc 2)) ((Grain.wc Cube.Policy.D0).mul hs)).congr fun _ => rfl
  have hzS : Small id Cube.Policy.z := huS.mono PlanEvents.policy_z_le
  have hm : env.Grain id Cube.WidthPlan.m := PlanEvents.policy_m_grain
  have hmle : ∀ k, Cube.WidthPlan.m k ≤ k + 2 := PlanEvents.policy_m_le
  have hmS : Small id Cube.WidthPlan.m := ((Small.self id).add (Small.const _ 2)).mono hmle
  have hmP : Small env.size fun k => 2 ^ Cube.WidthPlan.m k :=
    (pow_lin 3).mono fun k => Nat.pow_le_pow_right (by norm_num) (by have := hmle k; omega)
  have ht : env.Grain id Cube.WidthPlan.t := (hm.add (Grain.wc 1)).div (Grain.wc 2)
  have hR : env.Grain id Cube.WidthPlan.R := Grain.twoPow hm hmS hmP
  have hres : env.Grain id Cube.WidthPlan.reserve := hm
  have hslots : env.Grain id Cube.WidthPlan.slots := hR
  -- the budget search
  obtain ⟨C0, hC0⟩ := beta_lin
  have hk1 := hk.add (Grain.wc 1)
  have hnb : env.Grain id fun k => C0 * (k + 1) := (Grain.wc C0).mul hk1
  have hnbS : Small id fun k => C0 * (k + 1) := (Small.const id C0).mul ((Small.self id).add (Small.const _ 1))
  have hnbP := pow_lin C0
  have hBs : Budget (env.scan fun k => C0 * (k + 1)) (fun e => id e.i) During.j :=
    ⟨chopG hnb, (hnbS.reindex During.i).mono fun e => e.hj.le,
      (hnbP.reindex During.i).mono fun e => Nat.pow_le_pow_right (by norm_num) e.hj.le⟩
  obtain ⟨pv, hpv, hiff⟩ := feasG hBs (grain_lift (n := fun k => C0 * (k + 1)) hz)
  have hbeta : env.Grain id beta :=
    (findD_grain hnb hnbS (fun k j => decide (Cube.Policy.Feasible k j)) pv hpv.dry
      (fun e => by rw [decide_eq_true_iff]; exact hiff e)).congr fun k =>
      find?_getD_eq (Cube.Policy.feasible_exists k) _ (hC0 k)
  have hB : Budget env id beta :=
    ⟨hbeta, hnbS.mono fun k => (hC0 k).le,
      hnbP.mono fun k => Nat.pow_le_pow_right (by norm_num) (hC0 k).le⟩
  have hL : env.Grain id L := oddLG hB
  have hLS : Small id L := oddL_small hB
  have hd : env.Grain id d := blocksG hB
  have hdS : Small id d := blocks_small hB
  -- tapes over blocks
  have hBd := hB.lift d
  have jd := chopG hd
  have T1 := arrayG (t := w) hd hdS (fun k i => Multiscale.Policy.blockSize (L k) (d k) i)
    (blockSizeG hBd jd).dry
  have T2 := arrayG (t := w) hd hdS (fun k i => Multiscale.Policy.prefixSize (L k) (d k) i)
    (prefixG hBd jd).dry
  have T3 := arrayG (t := w) hd hdS (fun k i => Cube.Policy.bits k i) (blockBitsG hBd jd fun e => e.hj).dry
  -- tapes over positions
  have hBL := hB.lift L
  have jL := chopG hL
  have hdL : (env.scan L).Grain (fun e => id e.i) fun e => d e.i := grain_lift hd
  have hdLS : Small (fun e : During L => id e.i) fun e => d e.i := hdS.reindex During.i
  have hBLd := hBL.lift fun e => d e.i
  have pv' := (grain_lift (n := fun e : During L => d e.i) jL).cmp (prefixG hBLd (chopG hdL))
  have hblk : (env.scan L).Grain (fun e => id e.i) fun e => blkN e.i e.j :=
    findD_grain hdL hdLS (fun e i => decide (e.j < Multiscale.Policy.prefixSize (L e.i) (d e.i) i)) _
      pv'.dry (fun f => by simp only [Cube.Policy.L, Cube.Policy.d]; split_ifs with h <;> simp [h])
  have T4 := arrayG (t := w) hL hLS blkN hblk.dry
  have hr : (env.scan L).Grain (fun e => id e.i) fun e => rN e.i e.j :=
    blockBitsG hBL hblk fun e => blkN_lt e.i e.j e.hj
  have T5 := arrayG (t := w) hL hLS rN hr.dry
  -- label width and auxiliary dimension
  have hlb : env.Grain id Cube.WidthPlan.labelBits :=
    (sumG hL hLS rN hr.dry ((hB.grain.small.mul ((Small.const _ 2).mul hB.grain.small)).mono
      fun k => by
        refine (sum_le_sum fun p _ => rN_le k p).trans ?_
        rw [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (oddL_le _))).congr fun k => (labelBits_eq k).symm
  have hrS : Small (fun e : During L => id e.i) fun e => rN e.i e.j :=
    ((Small.const _ 2).mul (hB.small.reindex During.i)).mono fun e => rN_le _ _
  have h2r := Grain.twoPow hr hrS ((hBL.powc 2).mono fun e =>
    Nat.pow_le_pow_right (by norm_num) (rN_le _ _))
  have ha : env.Grain id Cube.WidthPlan.a :=
    ((sumG hL hLS (fun k p => 2 ^ rN k p - 1) (grain_sub h2r (Grain.wc 1)).dry
      ((hB.grain.small.mul (hB.powc 2)).mono fun k => by
        refine (sum_le_sum fun p _ => (Nat.sub_le _ _).trans
          (Nat.pow_le_pow_right (by norm_num) (rN_le k p))).trans ?_
        rw [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (oddL_le _))).add (grain_sub hL (Grain.wc 1))).congr
      fun k => (a_eq k).symm
  obtain ⟨C1, hC1⟩ := labelBits_lin
  have hW : env.Grain id Cube.WidthPlan.W := Grain.twoPow hlb
    (((Small.const id C1).mul ((Small.self id).add (Small.const _ 1))).mono hC1)
    ((pow_lin C1).mono fun k => Nat.pow_le_pow_right (by norm_num) (hC1 k))
  -- the fold
  have hma := hm.add ha
  have hf : env.Grain id Cube.WidthPlan.f := (grain_sub hk (hres.add hlb)).div ((Grain.wc 2).mul hma)
  have hlow : env.Grain id Cube.WidthPlan.low := ((Grain.wc 2).mul hma).mul hf
  have htail : env.Grain id Cube.WidthPlan.tail := grain_sub hk hlow
  have hgS : Small id fun k => Cube.WidthPlan.tail k -
      (Cube.WidthPlan.reserve k + Cube.WidthPlan.labelBits k) :=
    (Small.self id).mono fun k => (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hgroups : env.Grain id Cube.WidthPlan.groups :=
    Grain.twoPow (grain_sub htail (hres.add hlb)) hgS
      ((Small.self _).mono fun k => Nat.pow_le_pow_right (by norm_num)
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
  have he : env.Grain id Cube.WidthPlan.e := hma.mul hf
  exact (hbeta.dry.pair (hL.dry.pair hd.dry)).pair ((T1.pair (T2.pair (T3.pair (T4.pair T5)))).pair
    (hu.dry.pair (hz.dry.pair (hm.dry.pair (ht.dry.pair (hlb.dry.pair (ha.dry.pair (hW.dry.pair
      (hR.dry.pair (hres.dry.pair (hslots.dry.pair (hf.dry.pair (hlow.dry.pair (htail.dry.pair
        (hgroups.dry.pair he.dry)))))))))))))))

end
end Cube.PlanStageParams


