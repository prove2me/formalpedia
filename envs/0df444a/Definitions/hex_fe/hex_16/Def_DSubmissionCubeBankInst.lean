-- Prove2me | Definitions.hex_fe.hex_16.Def_DSubmissionCubeBankInst
-- name    : DSubmissionCubeBankInst
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:58:24.726294+00:00
-- url     : https://prove2.me/theorems/fe168101-9b09-5e8b-a3cd-d53a3f15b4b3
-- title:
--   D module Submission.Cube.BankInst
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_70.hex_84.Def_DSubmissionCubeBankBill
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_e0.hex_6b.Def_DSubmissionMultiscaleInputsWidth
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_ec.hex_20.Def_DSubmissionAdaptiveNativeWidthRectanglePlansRAM2
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_ab.hex_3e.Def_DSubmissionCubePolicy
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The cube bank, instantiated: the `bank`/`bankOrd`/`bankCalls`/`bankDegree`/`bank_ok` fields

The generic bank theorem `Cube.BankSem.bank_run` at the concrete edge stages
`Cube.EdgeRAM.prep/mix/add/fin` (value functions `prepF/mixF/addF/finF`), the plan
`PlannerSpec.Q k` and the packed bank `TopLevel.packedAt k X b`:
* plan facts (`PlanOK`): `PlannerSpec.complTape_len/complTape_look/parityTape_look`, the gauge
  table and the exponent `e k` by definition, the event tables `PlanEvents.tables`;
* pass algebra (`Closed`): from `EdgeRAM.edge_rows_of`, `EdgeRAM.finish_add_of`,
  `EdgeRAM.finF_rows`, `EdgeRAM.stage_shapes`, with `dR V r l i = r[l][0][i]`,
  `fA u l = (finishV u)[l][0]` on the `W` labels (`0` beyond);
* shapes: `PR = EdgeRAM.RowShape`, `PA = Edge.AccShape`;
* caps: `edgeCap ≤ 54·X^21` (`Multiscale.InputsWidth.boundaryCap_le` at `X = 2^k`), the loop
  and skeleton caps `≤ 30·X^2`, all below `(2^k + 2)^25`;
* stage contracts: `EdgeRAM.prep/mix/add/fin_contract` under `EdgeSetup`, discharged from
  `WidthPlan.eventually_arith`, `banks_cover`, `ms_labelFacts` and the callback hypothesis on
  `BankBill.bankCalls` (`BankBill.allCalls_sub`).

The bill is `BankBill.bankOrd k + price p (BankBill.bankCalls k)` (`BankBill.bill_split`; the
sentinel widths are priced once on top of the bill). `mkBankFields` builds
`PlannerSpec.BankFields` from the three counting bounds. -/

namespace Cube.BankInst
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Filter
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data Rectangular)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveDFT.PreparedRectangleInvoice (price)
open Cube.WidthPlan
open Cube.Policy (beta L d)
open Cube.BankBill
noncomputable section

/-! ## The fields -/

/-- **The cube bank program.** -/
def bank : GenericBatchRAM.BankProgram PlannerSpec.CPlan :=
  BankRAM.bank EdgeRAM.prep EdgeRAM.mix EdgeRAM.add EdgeRAM.fin

/-- **The cap degree.** -/
def bankDegree : ℕ := 25

/-! ## Shapes -/

theorem image_rect (mode : ℕ) (c : ℂ) (P : Tape ℕ) (G : Tape (ℕ × ℕ)) (U : Data) :
    Rectangular U.len P.len G.len (MiddleGaugeReadoutRAM.image mode c P G U) := by
  refine ⟨by simp [MiddleGaugeReadoutRAM.image], fun i hi => ⟨?_, fun j hj => ?_⟩⟩
  · simp [MiddleGaugeReadoutRAM.image, Tape.look_tab, hi]
  · simp [MiddleGaugeReadoutRAM.image, Tape.look_tab, hi, hj]

theorem split_rect (n : ℕ) (X : Data) (W V : ℕ) (hX : Rectangular W n V X) (r : ℕ) (hr : r < n) :
    Rectangular W 1 V ((BankRAM.splitV n X).look r (Tape.empty _)) := by
  obtain ⟨hl, hrow⟩ := hX
  have e : (BankRAM.splitV n X).look r (Tape.empty _) = Tape.tab X.len fun l =>
      Tape.tab 1 fun _ => (X.look l (Tape.empty _)).look r (Tape.empty _) := by
    unfold BankRAM.splitV; rw [Tape.look_tab, if_pos hr]
  rw [e]
  refine ⟨by rw [Tape.len_tab, hl], fun i hi => ⟨?_, fun j hj => ?_⟩⟩
  · rw [Tape.look_tab, if_pos (hl ▸ hi), Tape.len_tab]
  · rw [Tape.look_tab, if_pos (hl ▸ hi), Tape.look_tab, if_pos hj]
    exact (hrow i hi).2 r hr

theorem dR_out (V : ℕ) (r : Data) (l : ℕ) (hl : r.len ≤ l) : BankSem.dR V r l = 0 := by
  funext i
  unfold BankSem.dR
  rw [Tape.look_of_le _ _ hl, BankSem.look_empty, BankSem.look_empty]
  rfl

theorem rowShape_of (k : ℕ) (r : Data) (hr : Rectangular (W k) 1 (2 ^ (2 * (m k + a k) * f k)) r) :
    EdgeRAM.RowShape (shape k) (m k) (f k) (t k) r := by
  unfold EdgeRAM.RowShape EdgeRAM.Vol
  rw [Nat.choose_zero_right, show f k * (2 * (m k + (shape k).auxDim)) = 2 * (m k + a k) * f k by
    unfold WidthPlan.a; ring]
  exact hr

/-! ## Caps -/

theorem shape_d_le (k : ℕ) : (shape k).d ≤ (shape k).L := by
  show max 1 (Nat.sqrt (L k)) ≤ L k
  exact max_le (L_pos k) (Nat.sqrt_le_self _)

theorem poly_le (X : ℕ) (hX : 1 ≤ X) (c j : ℕ) (hc : c ≤ 81) (hj : j ≤ 21) :
    c * X ^ j ≤ (X + 2) ^ 25 :=
  calc c * X ^ j ≤ (X + 2) ^ 4 * X ^ j := by
        apply Nat.mul_le_mul_right
        calc c ≤ 3 ^ 4 := by norm_num; omega
          _ ≤ (X + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (X + 2) ^ 4 * (X + 2) ^ 21 :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) hj).trans
          (Nat.pow_le_pow_left (by omega) 21))
    _ = (X + 2) ^ 25 := by rw [← pow_add]

theorem edgeCap_le (k : ℕ) (hf : 0 < f k) :
    EdgeRAM.edgeCap (banks k) (m k) (f k) (t k) ≤ (2 ^ k + 2) ^ bankDegree := by
  have h1 := f_pos_imp k hf
  have hlow := low_le_k k
  have htl := t_le_low k hf
  have hkX : k < 2 ^ k := Nat.lt_two_pow_self
  have hlowe : f k * (2 * (m k + (shape k).auxDim)) = low k := by unfold low WidthPlan.a; ring
  have hlb : 2 ^ (shape k).labelBits ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by unfold labelBits reserve at h1; omega)
  have hV : 2 ^ (f k * (2 * (m k + (shape k).auxDim))) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by rw [hlowe]; exact hlow)
  have hc : 2 ^ (2 * t k) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hma : 2 * (m k + (shape k).auxDim) ≤ 2 ^ k := by
    have : 2 * (m k + (shape k).auxDim) ≤ low k := by
      rw [← hlowe]; exact Nat.le_mul_of_pos_left _ hf
    omega
  have hcap := Multiscale.InputsWidth.boundaryCap_le (shape k) (r_pos k) (shape_d_le k) (m k) (f k)
    (t k) 0 0 (2 ^ k) hlb hV hc hma
  unfold EdgeRAM.edgeCap bankDegree
  exact hcap.trans (poly_le _ Nat.one_le_two_pow 54 21 (by norm_num) le_rfl)

theorem small_caps (k : ℕ) (hf : 0 < f k) :
    4 * 2 ^ m k + m k + (Schedule.upEdges (m k)).length + 16 ≤ (2 ^ k + 2) ^ bankDegree ∧
    4 * 2 ^ m k + m k + (Schedule.downEdges (m k)).length + 16 ≤ (2 ^ k + 2) ^ bankDegree ∧
    W k + 2 ^ m k + 2 ^ low k + e k + 3 ≤ (2 ^ k + 2) ^ bankDegree := by
  have hc := W_le k hf
  have hW := W_pos k
  have hS : 0 < slots k := slots_pos k
  have hV : 0 < 2 ^ low k := Nat.two_pow_pos _
  have hWS : W k * slots k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_right _ hV) hc
  have hWl : W k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_right _ hS) hWS
  have hSl : 2 ^ m k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_left _ hW) hWS
  have hVl : 2 ^ low k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hW hS)) hc
  have hm : m k < 2 ^ m k := Nat.lt_two_pow_self
  have he : e k < 2 ^ low k := lt_of_le_of_lt (e_le k) Nat.lt_two_pow_self
  have hlen : (Schedule.upEdges (m k)).length ≤ 2 ^ k * 2 ^ k := by
    rw [ScheduleProofs.upEdges_length_proof]
    exact Nat.mul_le_mul (hm.le.trans hSl)
      ((Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans hSl)
  have hlen' : (Schedule.downEdges (m k)).length ≤ 2 ^ k * 2 ^ k := by
    rw [downEdges_length, ← ScheduleProofs.upEdges_length_proof]; exact hlen
  have hX : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hP := poly_le (2 ^ k) hX 30 2 (by norm_num) (by norm_num)
  unfold bankDegree
  generalize (2 : ℕ) ^ k = X at *
  have hXX : X ≤ X ^ 2 := by nlinarith
  have hsq : X * X = X ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## The setup of the edge stages -/

theorem labelFacts (k : ℕ) : Multiscale.Shape.LabelFacts (shape k) :=
  Multiscale.Shape.ms_labelFacts (S := shape k)

theorem setup (k : ℕ) (hf : 0 < f k) (hm : 2 * t k = m k + 1) (h : Handler ChildPort)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : (2 ^ k + 2) ^ bankDegree ≤ cap)
    (hcalls : ∀ u ∈ bankCalls k, AtWidth h u (pr u) cap) :
    EdgeRAM.EdgeSetup (banks k) (m k) (f k) (t k) h pr cap :=
  ⟨hf, hm, m_pos k, (edgeCap_le k hf).trans hcap, fun u hu => hcalls u (allCalls_sub k hu)⟩

/-! ## The pass algebra -/

/-- The accumulator rows: the destination side of the finished accumulator, on the `W` labels. -/
def fA (k : ℕ) (h : Handler ChildPort) (u : Edge.Acc.T) : BankSem.LRow (2 ^ (2 * (m k + a k) * f k)) :=
  fun l => if l < W k then fun x => RectangleBankAccumulationRAM.cell
    (Edge.finishV (banks k) (m k) (f k) (t k) (hL k) h u) l 0 x.val else 0

theorem closed (k : ℕ) (h : Handler ChildPort) {pr : ℕ → ℕ} {cap : ℕ}
    (hE : EdgeRAM.EdgeSetup (banks k) (m k) (f k) (t k) h pr cap) :
    DelayedProofs.Closed
      (LoopProofs.cst (EdgeRAM.prepF (banks k) (m k) (f k) (t k) (hL k) h)
        (EdgeRAM.mixF (banks k) (m k) (f k) (t k) (hL k) h) EdgeRAM.addF
        (EdgeRAM.finF (banks k) (m k) (f k) (t k) (hL k) h) (m k)
        (Edge.plan (banks k) (m k) (f k) (t k) (hL k)))
      (BankSem.dR (2 ^ (2 * (m k + a k) * f k))) (fA k h)
      (fun j r => Design.cubeQuery (a k) (f k) hE.half j • r)
      (EdgeRAM.RowShape (shape k) (m k) (f k) (t k)) (Edge.AccShape (banks k) (m k) (f k) (t k)) := by
  have hsh := EdgeRAM.stage_shapes (hL k) hE
  have hlab := labelFacts k
  refine ⟨fun r u hr hu => ?_, fun u v hu hv => ?_, fun j r hr => ?_, fun j r hr => ?_,
    fun u v hu hv => hsh.2.2.1 u v hu, fun r u hr hu => hsh.2.2.2 r u hr⟩
  · -- fin
    funext l
    by_cases hl : l < W k
    · funext x
      have := congrFun (EdgeRAM.finF_rows (B := banks k) (m := m k) (f := f k) (t := t k) (h := h)
        (hL k) r hr u l hl) x
      simp only [Pi.add_apply, fA, if_pos hl]
      exact this
    · have hr' : r.len ≤ l := by rw [hr.1]; exact not_lt.1 hl
      have hf' : (EdgeRAM.finF (banks k) (m k) (f k) (t k) (hL k) h
          (Edge.plan (banks k) (m k) (f k) (t k) (hL k)) r u).len ≤ l := by
        rw [(hsh.2.2.2 r u hr).1]; exact not_lt.1 hl
      simp only [Pi.add_apply, fA, if_neg hl, add_zero]
      exact (dR_out _ _ _ hf').trans (dR_out _ _ _ hr').symm
  · -- add
    funext l
    by_cases hl : l < W k
    · simp only [Pi.add_apply, fA, if_pos hl]
      exact EdgeRAM.finish_add_of (hL k) hE hlab u v hu hv l hl
    · simp only [Pi.add_apply, fA, if_neg hl, add_zero]
  · -- comp
    funext l
    have h3 : EdgeRAM.mixF (banks k) (m k) (f k) (t k) (hL k) h
        (Edge.plan (banks k) (m k) (f k) (t k) (hL k)) j.val
        (EdgeRAM.prepF (banks k) (m k) (f k) (t k) (hL k) h
          (Edge.plan (banks k) (m k) (f k) (t k) (hL k)) r) =
        Edge.mixV (banks k) (m k) (f k) (t k) (hL k) h j
          (Edge.prepV (banks k) (m k) (f k) (t k) (hL k) h r) :=
      EdgeRAM.mixN_eq (banks k) (m k) (f k) (t k) (hL k) h j _
    show fA k h (EdgeRAM.mixF (banks k) (m k) (f k) (t k) (hL k) h
        (Edge.plan (banks k) (m k) (f k) (t k) (hL k)) j.val
        (EdgeRAM.prepF (banks k) (m k) (f k) (t k) (hL k) h
          (Edge.plan (banks k) (m k) (f k) (t k) (hL k)) r)) l =
      (Design.cubeQuery (a k) (f k) hE.half j • BankSem.dR (2 ^ (2 * (m k + a k) * f k)) r) l
    rw [h3, Pi.smul_apply]
    by_cases hl : l < W k
    · simp only [fA, if_pos hl]
      have h1 := EdgeRAM.edge_rows_of (hL k) hE hlab (banks_cover k) r r hr hr j l hl
      have h2 := EdgeRAM.finF_rows (B := banks k) (m := m k) (f := f k) (t := t k) (h := h)
        (hL k) r hr (Edge.mixV (banks k) (m k) (f k) (t k) (hL k) h j
          (Edge.prepV (banks k) (m k) (f k) (t k) (hL k) h r)) l hl
      funext x
      have h4 : RectangleBankAccumulationRAM.cell r l 0 x.val +
          RectangleBankAccumulationRAM.cell (Edge.finishV (banks k) (m k) (f k) (t k) (hL k) h
            (Edge.mixV (banks k) (m k) (f k) (t k) (hL k) h j
              (Edge.prepV (banks k) (m k) (f k) (t k) (hL k) h r))) l 0 x.val =
          RectangleBankAccumulationRAM.cell r l 0 x.val +
            (Design.cubeQuery (WidthPlan.a k) (f k) hE.half j •
              BankSem.dR (2 ^ (2 * (m k + WidthPlan.a k) * f k)) r l) x :=
        congrFun (h2.symm.trans h1) x
      exact add_left_cancel h4
    · have hr' : r.len ≤ l := by rw [hr.1]; exact not_lt.1 hl
      simp only [fA, if_neg hl]
      rw [dR_out _ _ _ hr', smul_zero]
  · -- mixOK
    exact hsh.2.1 j.val j.isLt _

/-! ## One bank -/

/-- **One cube bank at width `k`**, for every input tape and block. -/
theorem bank_at (k : ℕ) (hf : 0 < f k) (hodd : Odd (m k)) (hm : 2 * t k = m k + 1)
    (h : Handler ChildPort) (pr : ℕ → ℕ) (cap : ℕ) (hcap : (2 ^ k + 2) ^ bankDegree ≤ cap)
    (hcalls : ∀ u ∈ bankCalls k, AtWidth h u (pr u) cap) (X : Tape ℂ) (b : ℕ) :
    ∃ Y : Data, TopLevel.BankWalsh k X b Y ∧
      (bank.run h (PlannerSpec.Q k, TopLevel.packedAt k X b)).OK Y
        (bankOrd k + price pr (bankCalls k)) cap := by
  have hE := setup k hf hm h pr cap hcap hcalls
  obtain ⟨c1, c2, c3⟩ := small_caps k hf
  have hUr : Rectangular (W k) (slots k) (2 ^ low k) (TopLevel.packedAt k X b) :=
    MiddleBankPackingRAM.packed_rectangular _ _ _ _ _ _ _
  have hUl : (TopLevel.packedAt k X b).len = W k := hUr.1
  have hpl : BankSem.PlanOK (m k) (a k) (f k) (PlannerSpec.Q k) :=
    ⟨PlannerSpec.complTape_len _, PlannerSpec.complTape_look _, PlannerSpec.parityTape_look _,
      rfl, rfl⟩
  have hG : (PlannerSpec.Q k).2.2.2.len = 2 ^ (2 * (m k + a k) * f k) :=
    MiddleGaugeTableRAM.table_len _ _
  have hP : (PlannerSpec.Q k).2.2.1.len = 2 ^ m k := PlannerSpec.complTape_len _
  have hI : Rectangular (W k) (PlannerSpec.Q k).2.2.1.len (2 ^ (2 * (m k + a k) * f k))
      (MiddleGaugeReadoutRAM.image 0 1 (PlannerSpec.Q k).2.2.1 (PlannerSpec.Q k).2.2.2
        (TopLevel.packedAt k X b)) := by
    have := image_rect 0 1 (PlannerSpec.Q k).2.2.1 (PlannerSpec.Q k).2.2.2 (TopLevel.packedAt k X b)
    rw [hUl, hG] at this
    exact this
  have hPR0 : ∀ S : Finset (Fin (m k)), EdgeRAM.RowShape (shape k) (m k) (f k) (t k)
      ((BankRAM.splitV (PlannerSpec.Q k).2.2.1.len (MiddleGaugeReadoutRAM.image 0 1
        (PlannerSpec.Q k).2.2.1 (PlannerSpec.Q k).2.2.2 (TopLevel.packedAt k X b))).look
          (Cube.Schedule.mask (m k) S) (Tape.empty _)) := fun S =>
    rowShape_of k _ (split_rect _ _ _ _ hI _ (hP ▸ LoopProofs.mask_lt S))
  have hneg : ∀ r, EdgeRAM.RowShape (shape k) (m k) (f k) (t k) r →
      EdgeRAM.RowShape (shape k) (m k) (f k) (t k) (BankRAM.negV (PlannerSpec.Q k).2.2.2.len r) := by
    intro r hr
    apply rowShape_of
    have := image_rect 0 (0 - 1) (Tape.tab 1 fun _ => 0)
      (Tape.tab (PlannerSpec.Q k).2.2.2.len fun _ => ((0 : ℕ), (0 : ℕ))) r
    simp only [Tape.len_tab] at this
    rw [hr.1] at this
    rw [← hG]
    exact this
  obtain ⟨Y, hY, hok⟩ := BankSem.bank_run (Pl := Edge.Plan) (C := Edge.Cache) (A := Edge.Acc)
    EdgeRAM.prep EdgeRAM.mix EdgeRAM.add EdgeRAM.fin
    (EdgeRAM.prepF (banks k) (m k) (f k) (t k) (hL k) h)
    (EdgeRAM.mixF (banks k) (m k) (f k) (t k) (hL k) h) EdgeRAM.addF
    (EdgeRAM.finF (banks k) (m k) (f k) (t k) (hL k) h) h
    (a k) (f k) hm hodd (PlannerSpec.Q k) (TopLevel.packedAt k X b) cap
    (prepW k + price pr (srcCalls k)) (mixW k + price pr (edgeCalls k)) (addW k)
    (finW k + price pr (dstCalls k)) hpl rfl rfl (fA k h)
    (EdgeRAM.RowShape (shape k) (m k) (f k) (t k)) (Edge.AccShape (banks k) (m k) (f k) (t k))
    (closed k h hE) hPR0 hneg (fun r hr => hr.1.trans hUl.symm)
    (fun l hl r hr => (hUr.2 l (hUl ▸ hl)).2 r hr) (c1.trans hcap) (c2.trans hcap)
    (by rw [hUl]; exact c3.trans hcap)
    (fun r hr => EdgeRAM.prep_contract (hL k) hE r hr)
    (fun j r hr => EdgeRAM.mix_contract (hL k) hE j.val j.isLt _
      (EdgeRAM.cache_len (banks k) (m k) (f k) (t k) (hL k) h r hr))
    (fun u v hu _ => EdgeRAM.add_contract hE u v hu)
    (fun r u hr hu => EdgeRAM.fin_contract (hL k) hE r u hr hu)
  refine ⟨Y, fun l hl r hr u => hY l (hUl.symm ▸ hl) r hr u, Bill.OK.mono hok ?_ le_rfl⟩
  rw [hUl, ← bill_split pr k]
  exact Nat.le_add_right _ _

/-- **`bank_ok`**, in the form of `Cube.TopLevel.Inputs.bank_ok`. -/
theorem bank_ok : ∀ᶠ k : ℕ in atTop, ∀ (h : Handler ChildPort) (p : ℕ → ℕ) (cap : ℕ),
    (2 ^ k + 2) ^ bankDegree ≤ cap → (∀ u ∈ bankCalls k, AtWidth h u (p u) cap) →
    ∀ v : Binary.Bits k → ℂ, ∀ b < groups k, ∃ Y : Data,
      TopLevel.BankWalsh k ((Binary.bits k).tape v) b Y ∧
      (bank.run h (PlannerSpec.Q k, TopLevel.packedAt k ((Binary.bits k).tape v) b)).OK Y
        (bankOrd k + price p (bankCalls k)) cap := by
  filter_upwards [eventually_arith] with k hk h p cap hcap hcalls v b _
  exact bank_at k hk.1 hk.2.1 hk.2.2.1 h p cap hcap hcalls _ b

/-! ## The bank fields -/

/-- **`PlannerSpec.BankFields`** from the counting bounds on `bankCalls`/`bankOrd`. -/
def mkBankFields (widthConst : ℕ)
    (width_le : ∀ᶠ k : ℕ in atTop, ∀ u ∈ bankCalls k, u ≤ widthConst * Policy.Q k * f k)
    (weightConst : ℕ)
    (weight_le : ∀ᶠ k : ℕ in atTop,
      (groups k : ℝ) * ((bankCalls k).map fun u =>
          AdaptiveDFT.AdaptiveRootFreeDriver.scale u / AdaptiveDFT.AdaptiveRootFreeDriver.scale k).sum ≤
        ((Policy.poly k : ℕ) : ℝ) ^ (weightConst * (Policy.d k + 1)) * (2 : ℝ) ^ Policy.beta k)
    (bankK bankC : ℕ)
    (bank_work_le : ∀ᶠ k : ℕ in atTop,
      ((groups k * bankOrd k : ℕ) : ℝ) ≤ TopLevel.ordinaryForm bankK bankC k) :
    PlannerSpec.BankFields where
  bank := bank
  bankOrd := bankOrd
  bankCalls := bankCalls
  bankDegree := bankDegree
  bank_ok := bank_ok
  widthConst := widthConst
  width_le := width_le
  weightConst := weightConst
  weight_le := weight_le
  bankK := bankK
  bankC := bankC
  bank_work_le := bank_work_le

end
end Cube.BankInst


