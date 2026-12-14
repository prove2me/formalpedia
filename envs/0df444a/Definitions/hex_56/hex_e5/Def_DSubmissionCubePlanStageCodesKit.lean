-- Prove2me | Definitions.hex_56.hex_e5.Def_DSubmissionCubePlanStageCodesKit
-- name    : DSubmissionCubePlanStageCodesKit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:13:07.822839+00:00
-- url     : https://prove2.me/theorems/56e58161-418c-5a67-b8df-f5bc7d62e824
-- title:
--   D module Submission.Cube.PlanStageCodesKit
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_18.hex_3d.Def_DSubmissionMultiscalePlanStageCodesRAM
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Stage A1 (codes), word derivations on any bench above `b1`

Cube port of `Multiscale/PlanStageCodesKit.lean` (credit to its authors).

Every word of the stage (`rL`, `blkL`, `offL`, `dig`, `pdot`, `eqN`, `formF`, `flipF`, …) is a
`Grain` (measure `small`) on every bench `q` with `q.Instant b1 f`. All sizes are below
`U k = 12·W k ^ 3`, which is polynomial both in `2^k` (`U_size`) and in `small k` (`U_small`). -/

namespace Cube.PlanStageCodes
open Multiscale Multiscale.PlanStageCodes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.PlanCanList (ofList)
open Cube.PlannerSpec (b1 small smallExp)

noncomputable section

/-! ## The budget `U` -/

def U (k : ℕ) : ℕ := 12 * WidthPlan.W k ^ 3

theorem W_le_U (k : ℕ) : WidthPlan.W k ≤ U k := by
  have h := W_pos' k
  have : WidthPlan.W k ≤ WidthPlan.W k ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold U; omega

theorem W2_le_U (k : ℕ) : WidthPlan.W k ^ 2 ≤ U k := by
  have h := W_pos' k
  have : WidthPlan.W k ^ 2 ≤ WidthPlan.W k ^ 3 := Nat.pow_le_pow_right h (by norm_num)
  unfold U; omega

theorem twelve_le_U (k : ℕ) : 12 ≤ U k := by
  have : 1 ≤ WidthPlan.W k ^ 3 := Nat.one_le_pow _ _ (W_pos' k)
  unfold U; omega

theorem lb_le_U (k : ℕ) : WidthPlan.labelBits k ≤ U k :=
  (Nat.lt_two_pow_self).le.trans (W_le_U k)

theorem L_le_U (k : ℕ) : Policy.L k ≤ U k := (L_le_labelBits k).trans (lb_le_U k)

theorem L1_le_W (k : ℕ) : Policy.L k + 1 ≤ WidthPlan.W k :=
  (Nat.lt_two_pow_self).trans_le (two_pow_L_le_W k)

theorem d_le_U (k : ℕ) : Policy.d k ≤ U k :=
  (Multiscale.PlanCanParams.blocks_le _).trans ((L1_le_W k).trans (W_le_U k))

theorem U_le_pow : ∃ C : ℕ, ∀ k : ℕ, U k ≤ 2 ^ (C * (k + 1)) := by
  obtain ⟨C1, hC1⟩ := Cube.PlanStageParams.labelBits_lin
  refine ⟨4 + 3 * C1, fun k => ?_⟩
  have hW : WidthPlan.W k ≤ 2 ^ (C1 * (k + 1)) := Nat.pow_le_pow_right (by norm_num) (hC1 k)
  have h3 : WidthPlan.W k ^ 3 ≤ 2 ^ (3 * C1 * (k + 1)) := by
    calc WidthPlan.W k ^ 3 ≤ (2 ^ (C1 * (k + 1))) ^ 3 := Nat.pow_le_pow_left hW 3
      _ = 2 ^ (3 * C1 * (k + 1)) := by rw [← pow_mul]; ring_nf
  have h12 : 12 ≤ 2 ^ (4 * (k + 1)) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ 4 * (k + 1))).trans' (by norm_num)
  have e : 2 ^ ((4 + 3 * C1) * (k + 1)) = 2 ^ (4 * (k + 1)) * 2 ^ (3 * C1 * (k + 1)) := by
    rw [← pow_add]; ring_nf
  rw [e]; unfold U; exact Nat.mul_le_mul h12 h3

theorem U_size (c : ℕ) : Small (fun k : ℕ => 2 ^ k) fun k => U k ^ c := by
  obtain ⟨C, hC⟩ := U_le_pow
  refine (Multiscale.PlanCanParams.pow_lin (C * c)).mono fun k => ?_
  calc U k ^ c ≤ (2 ^ (C * (k + 1))) ^ c := Nat.pow_le_pow_left (hC k) c
    _ = 2 ^ (C * c * (k + 1)) := by rw [← pow_mul]; ring_nf

theorem W_le_small (k : ℕ) : WidthPlan.W k ≤ small k := by
  unfold small smallExp WidthPlan.W
  have : 2 ^ WidthPlan.labelBits k ≤ 2 ^ (2 * (WidthPlan.m k + WidthPlan.a k) +
      2 * WidthPlan.labelBits k + 2 * Policy.L k + 2 * WidthPlan.t k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem U_small (c : ℕ) : Small small fun k => U k ^ c := by
  refine ⟨6 * c, fun k => ?_⟩
  have hW := W_le_small k
  have h0 := W_pos' k
  have : U k ≤ (small k + 2) ^ 6 := by
    unfold U
    have h1 : WidthPlan.W k ^ 3 ≤ (small k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : 12 ≤ (small k + 2) ^ 3 :=
      (Nat.pow_le_pow_left (by omega : 3 ≤ small k + 2) 3).trans' (by norm_num)
    calc 12 * WidthPlan.W k ^ 3 ≤ (small k + 2) ^ 3 * (small k + 2) ^ 3 := Nat.mul_le_mul h2 h1
      _ = (small k + 2) ^ 6 := by ring
  calc U k ^ c ≤ ((small k + 2) ^ 6) ^ c := Nat.pow_le_pow_left this c
    _ = (small k + 2) ^ (6 * c) := by rw [← pow_mul]

theorem U1_size : Small (fun k : ℕ => 2 ^ k) U := (U_size 1).mono fun k => by simp
theorem U1_small : Small small U := (U_small 1).mono fun k => by simp


theorem sum_le_of_le_one (n : ℕ) (t : ℕ → ℕ) (h : ∀ p, t p ≤ 1) : ∑ p ∈ range n, t p ≤ n := by
  calc ∑ p ∈ range n, t p ≤ ∑ p ∈ range n, 1 := sum_le_sum fun p _ => h p
    _ = n := by simp

theorem two_pow_offL_le (k p : ℕ) : 2 ^ offL k p ≤ U k :=
  (Nat.pow_le_pow_right (by norm_num) (offL_le k p)).trans (W_le_U k)

theorem two_pow_rL_le (k p : ℕ) : 2 ^ rL k p ≤ U k :=
  (Nat.pow_le_pow_right (by norm_num) (rL_le k p)).trans (W_le_U k)

theorem two_pow_le_U_of_le_L (k p : ℕ) (h : p ≤ Policy.L k) : 2 ^ p ≤ U k :=
  (Nat.pow_le_pow_right (by norm_num) h).trans ((two_pow_L_le_W k).trans (W_le_U k))

theorem outL_le (k p : ℕ) (hp : p ≤ Policy.L k) : outL k p ≤ U k := by
  unfold outL
  calc ∑ q ∈ range p, (2 ^ rL k q - 1) ≤ ∑ q ∈ range p, WidthPlan.W k :=
        sum_le_sum fun q _ => (Nat.sub_le _ _).trans
          (Nat.pow_le_pow_right (by norm_num) (rL_le k q))
    _ = p * WidthPlan.W k := by simp
    _ ≤ WidthPlan.W k * WidthPlan.W k :=
        Nat.mul_le_mul_right _ (hp.trans ((Nat.le_succ _).trans (L1_le_W k)))
    _ = WidthPlan.W k ^ 2 := (sq _).symm
    _ ≤ U k := W2_le_U k

/-! ## Words on any bench above `b1` -/

section Kit
variable {κ : Type} {q : Bench false κ} {f : κ → ℕ}

theorem Uq (g : q.Instant b1 f) : Small q.size fun e => U (f e) := (U1_size.reindex f).trans g.covers
theorem UqS : Small (fun e => small (f e)) fun e => U (f e) := U1_small.reindex f

theorem scanI (g : q.Instant b1 f) (n : κ → ℕ) : (q.scan n).Instant b1 fun d => f d.i :=
  Instant.next (Instant.scan q n) g

theorem prmM (g : q.Instant b1 f) :
    q.Moves (fun _ => 0) Multiscale.PlanCanParams.Out fun e => Cube.PlannerSpec.params (f e) :=
  Moves.transfer (P := fun _ => 0) (Moves.snd (envNow b1)) g

theorem LN (g : q.Instant b1 f) : q.Nick fun e => Policy.L (f e) :=
  ⟨(prmM g).fst.snd.fst, (Uq g).mono fun e => L_le_U _⟩

theorem dN (g : q.Instant b1 f) : q.Nick fun e => Policy.d (f e) :=
  ⟨(prmM g).fst.snd.snd, (Uq g).mono fun e => d_le_U _⟩

theorem rG (g : q.Instant b1 f) {p : κ → ℕ} (hp : q.Grain (fun e => small (f e)) p) :
    q.Grain (fun e => small (f e)) fun e => rL (f e) (p e) :=
  ⟨(Dry.look (Moves.dunes (prmM g).snd.fst.snd.snd.snd.snd _) hp.dry).congr fun e => rL_look _ _,
    (Uq g).mono fun e => (rL_le _ _).trans (lb_le_U _)⟩

theorem blkG (g : q.Instant b1 f) {p : κ → ℕ} (hp : q.Grain (fun e => small (f e)) p) :
    q.Grain (fun e => small (f e)) fun e => blkL (f e) (p e) :=
  ⟨(Dry.look (Moves.dunes (prmM g).snd.fst.snd.snd.snd.fst _) hp.dry).congr fun e => blkL_look _ _,
    (Uq g).mono fun e => (blkL_lt _ _).trans (d_le_U _)⟩

theorem twoPowG (g : q.Instant b1 f) {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x)
    (hb : ∀ e, 2 ^ x e ≤ U (f e)) : q.Grain (fun e => small (f e)) fun e => 2 ^ x e :=
  Grain.twoPow hx (UqS.mono fun e => (Nat.lt_two_pow_self).le.trans (hb e)) ((Uq g).mono hb)

theorem offG (g : q.Instant b1 f) {p : κ → ℕ} (hp : q.Grain (fun e => small (f e)) p)
    (hpS : Small (fun e => small (f e)) p) :
    q.Grain (fun e => small (f e)) fun e => offL (f e) (p e) :=
  Multiscale.PlanCanParams.sumG hp hpS (fun e j => rL (f e) j) (rG (scanI g p) (chopG hp)).dry
    ((Uq g).mono fun e => (offL_le _ _).trans (lb_le_U _))

theorem outG (g : q.Instant b1 f) {p : κ → ℕ} (hp : q.Grain (fun e => small (f e)) p)
    (hpS : Small (fun e => small (f e)) p) (hpL : ∀ e, p e ≤ Policy.L (f e)) :
    q.Grain (fun e => small (f e)) fun e => outL (f e) (p e) :=
  Multiscale.PlanCanParams.sumG hp hpS (fun e j => 2 ^ rL (f e) j - 1)
    (Multiscale.PlanCanParams.grain_sub (twoPowG (scanI g p) (rG (scanI g p) (chopG hp))
      fun d => two_pow_rL_le _ _) (Grain.wc 1)).dry
    ((Uq g).mono fun e => outL_le _ _ (hpL e))

theorem digG (g : q.Instant b1 f) {c p : κ → ℕ} (hc : q.Grain (fun e => small (f e)) c)
    (hp : q.Grain (fun e => small (f e)) p) (hpS : Small (fun e => small (f e)) p) :
    q.Grain (fun e => small (f e)) fun e => dig (f e) (c e) (p e) :=
  (hc.div (twoPowG g (offG g hp hpS) fun e => two_pow_offL_le _ _)).residue
    (twoPowG g (rG g hp) fun e => two_pow_rL_le _ _)

theorem bitG (g : q.Instant b1 f) {x p : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x)
    (hp : q.Grain (fun e => small (f e)) p) (hb : ∀ e, 2 ^ p e ≤ U (f e)) :
    q.Grain (fun e => small (f e)) fun e => bitN (x e) (p e) :=
  (hx.div (twoPowG g hp hb)).residue (Grain.wc 2)

theorem pdotG (g : q.Instant b1 f) {r x y : κ → ℕ} (hr : q.Grain (fun e => small (f e)) r)
    (hb : ∀ e, 2 ^ r e ≤ U (f e)) (hx : q.Grain (fun e => small (f e)) x)
    (hy : q.Grain (fun e => small (f e)) y) :
    q.Grain (fun e => small (f e)) fun e => pdot (r e) (x e) (y e) := by
  have hrS : Small (fun e => small (f e)) r :=
    UqS.mono fun e => (Nat.lt_two_pow_self).le.trans (hb e)
  have sc := scanI g r
  have j := chopG hr
  have hj : ∀ d : During r, 2 ^ d.j ≤ U (f d.i) := fun d =>
    (Nat.pow_le_pow_right (by norm_num) d.hj.le).trans (hb d.i)
  have t := (bitG sc (Grain.transfer (f := During.i) hx (Instant.scan q r)) j hj).mul
    (bitG sc (Grain.transfer (f := During.i) hy (Instant.scan q r)) j hj)
  exact (Multiscale.PlanCanParams.sumG hr hrS (fun e j => bitN (x e) j * bitN (y e) j) t.dry
    ((Uq g).mono fun e => (sum_le_of_le_one _ _ fun p =>
      (Nat.mul_le_mul (bitN_le _ _) (bitN_le _ _)).trans (by norm_num)).trans
      ((Nat.lt_two_pow_self).le.trans (hb e)))).residue (Grain.wc 2)

theorem eqG {x y : κ → ℕ} {S : κ → ℕ} (hx : q.Grain S x) (hy : q.Grain S y) :
    q.Grain S fun e => eqN (x e) (y e) :=
  (Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (hx.cmp hy)).mul
    (Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (hy.cmp hx))

theorem formFG (g : q.Instant b1 f) {u v : κ → ℕ} (hu : q.Grain (fun e => small (f e)) u)
    (hv : q.Grain (fun e => small (f e)) v) :
    q.Grain (fun e => small (f e)) fun e => formF (f e) (u e) (v e) := by
  have LG := (LN g).grain fun e => small (f e)
  have LS : Small (fun e => small (f e)) fun e => Policy.L (f e) := UqS.mono fun e => L_le_U _
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG LG
  have jS : Small (fun d : During fun e => Policy.L (f e) => small (f d.i)) During.j :=
    (LS.reindex During.i).mono fun d => d.hj.le
  have uT := Grain.transfer (f := During.i) hu (Instant.scan q fun e => Policy.L (f e))
  have vT := Grain.transfer (f := During.i) hv (Instant.scan q fun e => Policy.L (f e))
  have dz := digG sc vT j jS
  have dc := digG sc uT j jS
  have pd := pdotG sc (rG sc j) (fun d => two_pow_rL_le _ _) dc dz
  have t := ((Grain.wc 0).cmp dz).mul (pd.cmp (Grain.wc 1))
  have hs := Multiscale.PlanCanParams.sumG LG LS (fun e p => (if 0 < dig (f e) (v e) p then 1 else 0) *
      (if pdot (rL (f e) p) (dig (f e) (u e) p) (dig (f e) (v e) p) < 1 then 1 else 0))
    t.dry ((Uq g).mono fun e =>
    (sum_le_of_le_one _ _ fun p => by split_ifs <;> simp).trans (L_le_U _))
  exact hs.cmp (Grain.wc 1)

theorem flipFG (g : q.Instant b1 f) {i u v : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
    (hu : q.Grain (fun e => small (f e)) u) (hv : q.Grain (fun e => small (f e)) v) :
    q.Grain (fun e => small (f e)) fun e => flipF (f e) (i e) (u e) (v e) := by
  have LG := (LN g).grain fun e => small (f e)
  have LS : Small (fun e => small (f e)) fun e => Policy.L (f e) := UqS.mono fun e => L_le_U _
  have P2 := twoPowG g LG fun e => two_pow_le_U_of_le_L _ _ le_rfl
  have κG := hv.residue P2
  have δG := hv.div P2
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG LG
  have hj : ∀ d : During fun e => Policy.L (f e), 2 ^ d.j ≤ U (f d.i) := fun d =>
    two_pow_le_U_of_le_L _ _ d.hj.le
  have tr : ∀ {x : κ → ℕ}, q.Grain (fun e => small (f e)) x →
      (q.scan fun e => Policy.L (f e)).Grain (fun d => small (f d.i)) fun d => x d.i :=
    fun hx => Grain.transfer (f := During.i) hx (Instant.scan q _)
  have eB := eqG (blkG sc j) (tr hi)
  have bδ := bitG sc (tr δG) j hj
  have bκ := bitG sc (tr κG) j hj
  have bφ := bitG sc (tr hu) j hj
  have par := (bκ.add bφ).residue (Grain.wc 2)
  have one_sub : ∀ {x : During (fun e => Policy.L (f e)) → ℕ},
      (q.scan fun e => Policy.L (f e)).Grain (fun d => small (f d.i)) x →
      (q.scan fun e => Policy.L (f e)).Grain (fun d => small (f d.i)) fun d => 1 - x d :=
    fun hx => Multiscale.PlanCanParams.grain_sub (Grain.wc 1) hx
  have bnd : ∀ (t : κ → ℕ → ℕ), (∀ e p, t e p ≤ 1) →
      Small q.size fun e => ∑ p ∈ range (Policy.L (f e)), t e p := fun t ht =>
    (Uq g).mono fun e => (sum_le_of_le_one _ _ (ht e)).trans (L_le_U _)
  have b01 : ∀ a b c : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → a * b * c ≤ 1 := fun a b c ha hb hc => by
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp
  have A := Multiscale.PlanCanParams.sumG LG LS (fun e p => eqN (blkL (f e) p) (i e) *
      bitN (v e / 2 ^ Policy.L (f e)) p *
      ((bitN (v e % 2 ^ Policy.L (f e)) p + bitN (u e) p) % 2)) ((eB.mul bδ).mul par).dry (bnd _ fun e p =>
    b01 _ _ _ (eqN_le _ _) (bitN_le _ _) (by omega))
  have R := Multiscale.PlanCanParams.sumG LG LS (fun e p => eqN (blkL (f e) p) (i e) *
      (1 - bitN (v e / 2 ^ Policy.L (f e)) p) *
      (1 - (bitN (v e % 2 ^ Policy.L (f e)) p + bitN (u e) p) % 2))
    ((eB.mul (one_sub bδ)).mul (one_sub par)).dry (bnd _ fun e p =>
    b01 _ _ _ (eqN_le _ _) (by omega) (by omega))
  have D := Multiscale.PlanCanParams.sumG LG LS (fun e p => eqN (blkL (f e) p) (i e) *
      bitN (v e / 2 ^ Policy.L (f e)) p) (eB.mul bδ).dry (bnd _ fun e p => by
    simpa using b01 _ _ 1 (eqN_le _ _) (bitN_le _ _) le_rfl)
  have Z := Multiscale.PlanCanParams.sumG LG LS (fun e p => eqN (blkL (f e) p) (i e)) eB.dry (bnd _ fun e p => eqN_le _ _)
  exact (A.cmp (Grain.wc 1)).mul (eqG R ((Multiscale.PlanCanParams.grain_sub Z D).div (Grain.wc 2)))

end Kit

end

end Cube.PlanStageCodes


