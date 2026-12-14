-- Prove2me | Definitions.hex_7e.hex_67.Def_DSubmissionCubePlanStageLocalCodesDry
-- name    : DSubmissionCubePlanStageLocalCodesDry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:45:32.249604+00:00
-- url     : https://prove2.me/theorems/7e67c0de-45f7-56b4-88e7-502002cb4304
-- title:
--   D module Submission.Cube.PlanStageLocalCodesDry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e0.hex_18.Def_DSubmissionMultiscalePlanStageLocalCodesDry
import Definitions.hex_d0.hex_b2.Def_DSubmissionCubePlanStageLocalCodesMath
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_ed.hex_9d.Def_DSubmissionMultiscalePlanStageLocalCodesMath
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_de.hex_d8.Def_DSubmissionMultiscalePlanStageTreesDry
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false

/-! # D2 helper: `Dry` derivations of the local-label numerics

On any bench `c` with `hc : c.Instant b3 π`: the key table entry fields (`gDm` … `gFf`), the
coset letter bit `insN` (`insG`, after `PlanStageSpectra.corG`), and the three words
`srcCN`, `dstWN`, `pkWN` as nested bit sums over the `L` positions and the letter widths.

Cube port of `Multiscale/PlanStageLocalCodesDry.lean` (credit to its authors). Only the
declarations that read the width plan are copied, with
`Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}` replaced by the cube modules (cube
read-backs of the parameter tuple in `Cube/PlanPortFacts3.lean`); cube names in
`Cube.PlanStageTrees` shadow the multiscale ones. The generic declarations (`sum_le_mul` `term_le`
`insN_le` `insG`) are imported unchanged from `Multiscale.PlanStageTrees`. -/

namespace Cube.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Cube.WidthPlan Cube.PlannerSpec
open Multiscale (Shape)
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol
  TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
open Multiscale.PlanStageTrees
open Multiscale.ChartDigits (wbit wbit_lt)
open Multiscale.PlanCanParams (grain_sub grain_lift sumG)
noncomputable section

/-! ## Bounds -/

theorem lb_le_bnd (k : ℕ) : labelBits k ≤ bnd k := Nat.le_add_right _ _

theorem srcBit_le (k e l p i : ℕ) : srcBit k e l p i ≤ 1 := by
  unfold srcBit; split_ifs
  · have := wbit_lt (ccK k e) (of k p + i); omega
  · exact insN_le _ _ _ _ _ _ _

theorem srcLet_lt (k e l p : ℕ) : srcLet k e l p < 2 ^ rr k p :=
  digits_lt _ (fun i => by have := srcBit_le k e l p i; omega) _

theorem srcCN_le (k e l : ℕ) : srcCN k e l ≤ bnd k * 2 ^ bnd k :=
  (sum_le_mul _ _ _ fun p _ => term_le _ _ _ _ (srcLet_lt k e l p)
    ((of_rr_le k p).trans (lb_le_bnd k))).trans
    (Nat.mul_le_mul_right _ (L_le_bnd k))

theorem dBad_le (k j u p : ℕ) : dBad k j u p ≤ 1 := by
  unfold dBad; split_ifs <;> omega

theorem pkBit_le (k j u p i : ℕ) : pkBit k j u p i ≤ 1 := by
  unfold pkBit; have := wbit_lt u (of k p + (if i < Multiscale.PlanStageSpectra.pivN (kkK k j p) (rr k p) then i else i + 1))
  omega

theorem pkLet_le (k j u p : ℕ) : pkLet k j u p ≤ bnd k * 2 ^ bnd k :=
  (sum_le_mul _ _ _ fun i _ => (Nat.mul_le_mul (pkBit_le k j u p i)
    (Nat.pow_le_pow_right (by norm_num) (show elK k j - 1 - (ddK k j p + i) ≤ bnd k by
      have := elK_le k j; have := lb_le_bnd k; omega))).trans (by rw [one_mul])).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (rr_le_bnd k p)))

theorem pkWN_le (k j u : ℕ) : pkWN k j u ≤ bnd k * (bnd k * 2 ^ bnd k) :=
  (sum_le_mul _ _ _ fun p _ => by
    split_ifs
    · exact Nat.zero_le _
    · exact pkLet_le k j u p).trans (Nat.mul_le_mul_right _ (L_le_bnd k))

/-! ## The key table entry on a generic bench -/

section Gen
variable {κ : Type} {c : Bench false κ} {π : κ → ℕ}

theorem dEK (hc : c.Instant b3 π) {e : κ → ℕ} (he : c.Grain (SM π) e) :
    c.Dry (SM π) KeyEnc fun z => EK (π z) (e z) := dKT hc he.dry

theorem gDm (hc : c.Instant b3 π) {e : κ → ℕ} (he : c.Grain (SM π) e) :
    c.Grain (SM π) fun z => dmK (π z) (e z) :=
  ⟨Dry.fst (Dry.fst (dEK hc he)), (cS hc twoL_small).mono fun z => dmK_le _ _⟩

theorem gCc (hc : c.Instant b3 π) {e : κ → ℕ} (he : c.Grain (SM π) e) :
    c.Grain (SM π) fun z => ccK (π z) (e z) :=
  ⟨Dry.fst (Dry.snd (Dry.fst (dEK hc he))), (cS hc W_small).mono fun z => (ccK_lt _ _).le⟩

theorem elK_le_bnd (k e : ℕ) : elK k e ≤ bnd k := (elK_le k e).trans (lb_le_bnd k)

theorem gEl (hc : c.Instant b3 π) {e : κ → ℕ} (he : c.Grain (SM π) e) :
    c.Grain (SM π) fun z => elK (π z) (e z) :=
  ⟨Dry.snd (Dry.snd (Dry.fst (dEK hc he))), (cS hc bnd_small).mono fun z => elK_le_bnd _ _⟩

theorem gDd (hc : c.Instant b3 π) {e p : κ → ℕ} (he : c.Grain (SM π) e) (hp : c.Grain (SM π) p) :
    c.Grain (SM π) fun z => ddK (π z) (e z) (p z) :=
  ⟨Dry.look (Dry.snd (Dry.snd (Dry.fst (Dry.snd (Dry.snd (Dry.snd (dEK hc he))))))) hp.dry,
    (cS hc bnd_small).mono fun z => (ddK_le _ _ _).trans (lb_le_bnd _)⟩

theorem gKk (hc : c.Instant b3 π) {e p : κ → ℕ} (he : c.Grain (SM π) e) (hp : c.Grain (SM π) p) :
    c.Grain (SM π) fun z => kkK (π z) (e z) (p z) :=
  ⟨Dry.look (Dry.fst (Dry.snd (Dry.snd (Dry.snd (Dry.snd (dEK hc he)))))) hp.dry,
    (cS hc twoE_small).mono fun z => (kkK_le _ _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (lb_le_bnd _))⟩

theorem gFf (hc : c.Instant b3 π) {e p : κ → ℕ} (he : c.Grain (SM π) e) (hp : c.Grain (SM π) p) :
    c.Grain (SM π) fun z => ffK (π z) (e z) (p z) :=
  ⟨Dry.look (Dry.snd (Dry.snd (Dry.snd (Dry.snd (Dry.snd (dEK hc he)))))) hp.dry,
    (Small.const _ 1).mono fun z => ffK_le _ _ _⟩

/-! ## The source code -/

theorem srcBitG (hc : c.Instant b3 π) {e l p i : κ → ℕ} (he : c.Grain (SM π) e)
    (hl : c.Grain (SM π) l) (hp : c.Grain (SM π) p) (hi : c.Grain (SM π) i)
    (hpb : ∀ z, p z ≤ bnd (π z)) (hib : ∀ z, i z < rr (π z) (p z)) :
    c.Grain (SM π) fun z => srcBit (π z) (e z) (l z) (p z) (i z) := by
  have hcond := gWbit hc (gDm hc he) hp hpb
  have hoff := gWbit hc (gCc hc he) ((gOF hc hp).add hi) fun z => by
    have := of_rr_le (π z) (p z); have := hib z; have := lb_le_bnd (π z); omega
  have hins := insG (fun z => bnd (π z)) (cSm (π := π) bnd_small) (cS hc twoE_small)
    (gFf hc he hp) (gKk hc he hp) hl (gEl hc he) (gDd hc he hp) (gRR hc hp) hi
    (fun z => elK_le_bnd _ _) (fun z => rr_le_bnd _ _)
  exact ⟨(Dry.branch hcond.dry hoff.dry hins.dry).congr fun z => by unfold srcBit; rfl,
    (Small.const _ 1).mono fun z => srcBit_le _ _ _ _ _⟩

theorem srcLetG (hc : c.Instant b3 π) {e l p : κ → ℕ} (he : c.Grain (SM π) e)
    (hl : c.Grain (SM π) l) (hp : c.Grain (SM π) p) (hpb : ∀ z, p z ≤ bnd (π z)) :
    c.Grain (SM π) fun z => srcLet (π z) (e z) (l z) (p z) := by
  have hn := gRR hc hp
  have hc' := inst_scan hc fun z => rr (π z) (p z)
  have hi := chopG hn
  have hbit := srcBitG hc' (grain_lift he) (grain_lift hl) (grain_lift hp) hi (fun d => hpb d.i)
    fun d => d.hj
  have hpow := gTwo hc' hi fun d => d.hj.le.trans (rr_le_bnd _ _)
  exact sumG hn ((cSm (π := π) bnd_small).mono fun z => rr_le_bnd _ _)
    (fun z i => srcBit (π z) (e z) (l z) (p z) i * 2 ^ i) (hbit.mul hpow).dry
    ((cS hc twoE_small).mono fun z => (srcLet_lt _ _ _ _).le.trans
      (Nat.pow_le_pow_right (by norm_num) (rr_le_bnd _ _)))

theorem src_dryL (hc : c.Instant b3 π) {e l : κ → ℕ} (he : c.Grain (SM π) e)
    (hl : c.Grain (SM π) l) : c.Dry (SM π) w fun z => srcCN (π z) (e z) (l z) := by
  have hn := gL hc
  have hc' := inst_scan hc fun z => (Sh (π z)).L
  have hp := chopG hn
  have hpb : ∀ d : During fun z => (Sh (π z)).L, d.j ≤ bnd (π d.i) :=
    fun d => d.hj.le.trans (L_le_bnd _)
  have hlet := srcLetG hc' (grain_lift he) (grain_lift hl) hp hpb
  have hpow := gTwo hc' (gOF hc' hp) fun d => of_le_bnd _ _
  exact (sumG hn ((cSm (π := π) bnd_small).mono fun z => L_le_bnd _)
    (fun z p => srcLet (π z) (e z) (l z) p * 2 ^ of (π z) p) (hlet.mul hpow).dry
    ((cS hc (bnd_small.mul twoE_small)).mono fun z => srcCN_le _ _ _)).dry

/-! ## The destination test -/

theorem branch_aux (n : ℕ) (A B : Prop) [Decidable A] [Decidable B] :
    (if n = 0 then 1 - (if A then 1 else 0) else 1 - (if B then 1 else 0)) =
      (if n = 0 then (if A then 0 else 1) else (if B then 0 else 1)) := by
  split_ifs <;> rfl

theorem dBadG (hc : c.Instant b3 π) {j u p : κ → ℕ} (hj : c.Grain (SM π) j)
    (hu : c.Grain (SM π) u) (hp : c.Grain (SM π) p) (hpb : ∀ z, p z ≤ bnd (π z)) :
    c.Grain (SM π) fun z => dBad (π z) (j z) (u z) (p z) := by
  have hcond := gWbit hc (gDm hc hj) hp hpb
  have hdig := gDig hc hu hp
  have h0 := grain_sub (Grain.wc 1) (gEq hdig (gDig hc (gCc hc hj) hp))
  have h1 := grain_sub (Grain.wc 1) (gEq (((gDot hc (gKk hc hj hp) hdig (gRR hc hp)
    fun _ => rr_le_bnd _ _).add (gFf hc hj hp)).residue (Grain.wc 2)) (Grain.wc 1))
  exact ⟨(Dry.branch hcond.dry h0.dry h1.dry).congr fun z => by unfold dBad; exact branch_aux _ _ _,
    (Small.const _ 1).mono fun z => dBad_le _ _ _ _⟩

theorem dst_dryL (hc : c.Instant b3 π) {j u : κ → ℕ} (hj : c.Grain (SM π) j)
    (hu : c.Grain (SM π) u) : c.Dry (SM π) w fun z => dstWN (π z) (j z) (u z) := by
  have hn := gL hc
  have hc' := inst_scan hc fun z => (Sh (π z)).L
  have hp := chopG hn
  have hpb : ∀ d : During fun z => (Sh (π z)).L, d.j ≤ bnd (π d.i) :=
    fun d => d.hj.le.trans (L_le_bnd _)
  have hb := dBadG hc' (grain_lift hj) (grain_lift hu) hp hpb
  have hs := sumG hn ((cSm (π := π) bnd_small).mono fun z => L_le_bnd _)
    (fun z p => dBad (π z) (j z) (u z) p) hb.dry
    ((cS hc bnd_small).mono fun z => ((sum_le_mul _ 1 _ fun p _ => dBad_le _ _ _ p).trans
      (by rw [mul_one])).trans (L_le_bnd _))
  exact (gEq hs (Grain.wc 0)).dry.congr fun z => by unfold dstWN; rfl

/-! ## The packed local index -/

theorem pkBitG (hc : c.Instant b3 π) {j u p i : κ → ℕ} (hj : c.Grain (SM π) j)
    (hu : c.Grain (SM π) u) (hp : c.Grain (SM π) p) (hi : c.Grain (SM π) i)
    (hib : ∀ z, i z < rr (π z) (p z) - 1) :
    c.Grain (SM π) fun z => pkBit (π z) (j z) (u z) (p z) (i z) := by
  have hpv := Multiscale.PlanStageSpectra.pivG (fun z => bnd (π z)) (cSm (π := π) bnd_small) (cS hc twoE_small)
    (gKk hc hj hp) (gRR hc hp) fun z => rr_le_bnd _ _
  have hpos : c.Grain (SM π) fun z =>
      if i z < Multiscale.PlanStageSpectra.pivN (kkK (π z) (j z) (p z)) (rr (π z) (p z)) then i z else i z + 1 :=
    ⟨(Dry.branch (Grain.cmp hi hpv).dry (hi.add (Grain.wc 1)).dry hi.dry).congr fun z => by
      split_ifs <;> simp_all,
      (cS hc bnd_small).mono fun z => by
        have := of_rr_le (π z) (p z); have := hib z; have := lb_le_bnd (π z); split_ifs <;> omega⟩
  exact (gWbit hc hu ((gOF hc hp).add hpos) fun z => by
    have := of_rr_le (π z) (p z); have := hib z; have := lb_le_bnd (π z); split_ifs <;> omega).congr
    fun z => by unfold pkBit; rfl

theorem pkLetG (hc : c.Instant b3 π) {j u p : κ → ℕ} (hj : c.Grain (SM π) j)
    (hu : c.Grain (SM π) u) (hp : c.Grain (SM π) p) :
    c.Grain (SM π) fun z => pkLet (π z) (j z) (u z) (p z) := by
  have hn := grain_sub (gRR hc hp) (Grain.wc 1)
  have hc' := inst_scan hc fun z => rr (π z) (p z) - 1
  have hi := chopG hn
  have hbit := pkBitG hc' (grain_lift hj) (grain_lift hu) (grain_lift hp) hi fun d => d.hj
  have hex := grain_sub (grain_sub (gEl hc' (grain_lift hj)) (Grain.wc 1))
    ((gDd hc' (grain_lift hj) (grain_lift hp)).add hi)
  have hpow := gTwo hc' hex fun d => by have := elK_le_bnd (π d.i) (j d.i); omega
  exact sumG hn ((cSm (π := π) bnd_small).mono fun z => (Nat.sub_le _ _).trans (rr_le_bnd _ _))
    (fun z i => pkBit (π z) (j z) (u z) (p z) i *
      2 ^ (elK (π z) (j z) - 1 - (ddK (π z) (j z) (p z) + i))) (hbit.mul hpow).dry
    ((cS hc (bnd_small.mul twoE_small)).mono fun z => pkLet_le _ _ _ _)

theorem pk_dryL (hc : c.Instant b3 π) {j u : κ → ℕ} (hj : c.Grain (SM π) j)
    (hu : c.Grain (SM π) u) : c.Dry (SM π) w fun z => pkWN (π z) (j z) (u z) := by
  have hn := gL hc
  have hc' := inst_scan hc fun z => (Sh (π z)).L
  have hp := chopG hn
  have hpb : ∀ d : During fun z => (Sh (π z)).L, d.j ≤ bnd (π d.i) :=
    fun d => d.hj.le.trans (L_le_bnd _)
  have hcond := gWbit hc' (gDm hc' (grain_lift hj)) hp hpb
  have hlet := pkLetG hc' (grain_lift hj) (grain_lift hu) hp
  have hbody : (c.scan fun z => (Sh (π z)).L).Dry (fun d => SM π d.i) w fun d =>
      if wbit (dmK (π d.i) (j d.i)) d.j = 0 then 0 else pkLet (π d.i) (j d.i) (u d.i) d.j :=
    Dry.branch hcond.dry (Dry.wc 0) hlet.dry
  exact (sumG hn ((cSm (π := π) bnd_small).mono fun z => L_le_bnd _)
    (fun z p => if wbit (dmK (π z) (j z)) p = 0 then 0 else pkLet (π z) (j z) (u z) p) hbody
    ((cS hc (bnd_small.mul (bnd_small.mul twoE_small))).mono fun z => pkWN_le _ _ _)).dry

end Gen

end
end Cube.PlanStageTrees


