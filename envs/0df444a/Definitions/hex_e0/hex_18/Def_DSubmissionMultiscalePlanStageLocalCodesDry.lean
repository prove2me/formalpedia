-- Prove2me | Definitions.hex_e0.hex_18.Def_DSubmissionMultiscalePlanStageLocalCodesDry
-- name    : DSubmissionMultiscalePlanStageLocalCodesDry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:33:18.980897+00:00
-- url     : https://prove2.me/theorems/e0187704-632f-5d55-9581-2e26a07f797d
-- title:
--   D module Submission.Multiscale.PlanStageLocalCodesDry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ed.hex_9d.Def_DSubmissionMultiscalePlanStageLocalCodesMath
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false

/-! # D2 helper: `Dry` derivations of the local-label numerics

On any bench `c` with `hc : c.Instant b3 π`: the key table entry fields (`gDm` … `gFf`), the
coset letter bit `insN` (`insG`, after `PlanStageSpectra.corG`), and the three words
`srcCN`, `dstWN`, `pkWN` as nested bit sums over the `L` positions and the letter widths. -/

namespace Multiscale.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.WidthPlan Multiscale.PlannerSpec
open Multiscale.ChartDigits (wbit wbit_lt)
open Multiscale.PlanCanParams (grain_sub grain_lift sumG)
noncomputable section

/-! ## Bounds -/

theorem sum_le_mul (n M : ℕ) (f : ℕ → ℕ) (h : ∀ j < n, f j ≤ M) : ∑ j ∈ range n, f j ≤ n * M :=
  calc ∑ j ∈ range n, f j ≤ ∑ _j ∈ range n, M := sum_le_sum fun j hj => h j (mem_range.1 hj)
    _ = n * M := by simp

theorem term_le (x r o B : ℕ) (hx : x < 2 ^ r) (h : o + r ≤ B) : x * 2 ^ o ≤ 2 ^ B := by
  calc x * 2 ^ o ≤ 2 ^ r * 2 ^ o := Nat.mul_le_mul_right _ hx.le
    _ = 2 ^ (o + r) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) h

theorem lb_le_bnd (k : ℕ) : labelBits k ≤ bnd k := Nat.le_add_right _ _

theorem insN_le (c fc x ell dO rp i : ℕ) : insN c fc x ell dO rp i ≤ 1 := by
  unfold insN; split_ifs
  · have := Nat.mod_lt (c + ∑ i' ∈ range rp, wbit fc i' *
      PlanStageSpectra.sN x ell dO rp (PlanStageSpectra.pivN fc rp) i') (show 2 > 0 by norm_num)
    omega
  · exact PlanStageSpectra.sN_le _ _ _ _ _ _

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
  unfold pkBit; have := wbit_lt u (of k p + (if i < PlanStageSpectra.pivN (kkK k j p) (rr k p) then i else i + 1))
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

/-! ## The coset letter bit -/

section Ins
variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}
variable (Λ : ι → ℕ) (hΛS : Small S Λ) (hΛB : Small b.size fun i => 2 ^ Λ i)
include hΛS hΛB

theorem insG {cc fc x ell dO rp k : ι → ℕ} (hcc : b.Grain S cc) (hfc : b.Grain S fc)
    (hx : b.Grain S x) (hell : b.Grain S ell) (hdO : b.Grain S dO) (hrp : b.Grain S rp)
    (hk : b.Grain S k) (hellΛ : ∀ i, ell i ≤ Λ i) (hrpΛ : ∀ i, rp i ≤ Λ i) :
    b.Grain S fun i => insN (cc i) (fc i) (x i) (ell i) (dO i) (rp i) (k i) := by
  have hl := PlanStageSpectra.lift_Λ Λ hΛS hΛB rp
  have hpv := PlanStageSpectra.pivG Λ hΛS hΛB hfc hrp hrpΛ
  have hj : (b.scan rp).Grain (fun d => S d.i) During.j := chopG hrp
  have hw := PlanStageSpectra.wbitG (fun d : During rp => Λ d.i) hl.1 hl.2 (grain_lift (n := rp) hfc) hj
    (fun d => by have := d.hj; have := hrpΛ d.i; omega)
  have hs := PlanStageSpectra.sG (fun d : During rp => Λ d.i) hl.1 hl.2 (grain_lift (n := rp) hx)
    (grain_lift (n := rp) hell) (grain_lift (n := rp) hdO) (grain_lift (n := rp) hrp)
    (grain_lift (n := rp) hpv) hj (fun d => hellΛ d.i)
  have hsum := sumG hrp (hΛS.mono hrpΛ)
    (fun i j => wbit (fc i) j *
      PlanStageSpectra.sN (x i) (ell i) (dO i) (rp i) (PlanStageSpectra.pivN (fc i) (rp i)) j)
    (hw.mul hs).dry
    ((PlanStageSpectra.smallB_Λ Λ hΛS hΛB).mono fun i => (PlanStageSpectra.sum_bits_le _ _ fun j => by
      have := wbit_lt (fc i) j
      have := PlanStageSpectra.sN_le (x i) (ell i) (dO i) (rp i) (PlanStageSpectra.pivN (fc i) (rp i)) j
      nlinarith).trans (hrpΛ i))
  have hcor := (hcc.add hsum).residue (Grain.wc 2)
  have he := PlanStageSpectra.eqG hk.dry hpv.dry
  have hs2 := PlanStageSpectra.sG Λ hΛS hΛB hx hell hdO hrp hpv hk hellΛ
  exact ((he.mul hcor).add ((grain_sub (Grain.wc 1) he).mul hs2)).congr fun i => by
    unfold insN; split_ifs <;> simp

end Ins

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
  have hpv := PlanStageSpectra.pivG (fun z => bnd (π z)) (cSm (π := π) bnd_small) (cS hc twoE_small)
    (gKk hc hj hp) (gRR hc hp) fun z => rr_le_bnd _ _
  have hpos : c.Grain (SM π) fun z =>
      if i z < PlanStageSpectra.pivN (kkK (π z) (j z) (p z)) (rr (π z) (p z)) then i z else i z + 1 :=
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
end Multiscale.PlanStageTrees


