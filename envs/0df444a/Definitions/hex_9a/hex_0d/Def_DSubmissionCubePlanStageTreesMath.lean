-- Prove2me | Definitions.hex_9a.hex_0d.Def_DSubmissionCubePlanStageTreesMath
-- name    : DSubmissionCubePlanStageTreesMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:37:00.388542+00:00
-- url     : https://prove2.me/theorems/9a0d35ab-8c50-532d-9317-493b7dfff2fc
-- title:
--   D module Submission.Cube.PlanStageTreesMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_13.hex_f9.Def_DSubmissionMultiscalePlanStageTreesMath
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_27.hex_85.Def_DSubmissionCubePlanPortFacts3
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_38.hex_6c.Def_DSubmissionMultiscalePlanCounting
import Definitions.hex_e0.hex_6b.Def_DSubmissionMultiscaleInputsWidth
import Definitions.hex_9f.hex_6b.Def_DSubmissionMultiscalePlanTreeFacts2
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

/-! # D2 helper: numeric forms of the tree tables (work item D2 of `PlannerSpec`)

Cube port of `Multiscale/PlanStageTreesMath.lean` (credit to its authors). Only the declarations
that read the width plan are copied, with
`Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}` replaced by the cube modules (cube
read-backs of the parameter tuple in `Cube/PlanPortFacts3.lean`); cube names in
`Cube.PlanStageTrees` shadow the multiscale ones. The generic declarations (`wbit_low` `wbit_top`
`wbit_of_lt` `digits_lt` `wbit_digits` `wbit_mod` `wbit_div` `letter_bit` `sum_fin_range`
`flipCode_wbit` `flipCode_lt` `flipCode_zero` `labelCode_zero` `countP_eq_sum`
`card_filter_eq_countP` `finTab_look` `finTab_look_ge` `dotN` `dotN_loc` `dotN_lt` `val_add_F`
`map_eq_filterMap_range` `flatMap_map_range` `states_eq` `states_fst_le` `sum_range_ite_lt`
`NodeT` `zN` `zS` `appendT` `appendT_ofList` `encNode` `encLevel` `encLevel_length`
`encLevel_getD` `encLevel_parent` `zip_map_same` `zip_flatMap_zipIdx` `encLevel_succ`
`list_sum_range` `states_length` `getLastD_of_length` `tapeEq` `tapeEq_ofList` `zipIdx_eq_range`)
are imported unchanged from `Multiscale.PlanStageTrees`. -/
set_option autoImplicit false

namespace Cube.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty OAI.PowerSaving.Binary
open Finset
open Cube.WidthPlan Cube.PlannerSpec
open Multiscale (Shape)
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol
  TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
open Multiscale.PlanStageTrees
open Multiscale.ChartDigits (wbit wbit_lt)
noncomputable section

/-! ## Numeric tables read from the bench -/

def rr (k p : ℕ) : ℕ := ((params k).2.1.2.2.2.2).look p 0
def bl (k p : ℕ) : ℕ := ((params k).2.1.2.2.2.1).look p 0
def of (k p : ℕ) : ℕ := ((codes k).1.1).look p 0
def oo (k p : ℕ) : ℕ := ((codes k).1.2).look p 0
def bank (k i s : ℕ) : TBank.T := ((codes k).2.look i (Ty.blank (a TBank))).look s (Ty.blank TBank)
def fc (k i s j : ℕ) : ℕ := (bank k i s).1.look j 0
def fm (k i s j : ℕ) : ℕ := (bank k i s).2.look j 0
def nF (k i s : ℕ) : ℕ := (bank k i s).1.len
def nG (k i s : ℕ) : ℕ := (bank k i s).2.len

theorem rr_eq (k : ℕ) (p : Fin (Sh k).L) : rr k p = (Sh k).r p := Cube.PlanPortFacts3.r_look k p

theorem bl_eq (k : ℕ) (p : Fin (Sh k).L) : bl k p = (Sh k).blk p := Cube.PlanPortFacts3.blk_look k p

theorem of_eq (k : ℕ) (p : Fin (Sh k).L) : of k p = (Sh k).off p := finTab_look _ _ p

theorem oo_eq (k : ℕ) (p : Fin (Sh k).L) : oo k p = (Sh k).outOffset p := finTab_look _ _ p

theorem rr_ge (k p : ℕ) (hp : (Sh k).L ≤ p) : rr k p = 0 := by
  rw [rr, Cube.PlanPortFacts3.params_r, Tape.look_tab]; exact if_neg (Nat.not_lt.2 hp)

theorem r_le_labelBits (k : ℕ) (p : Fin (Sh k).L) : (Sh k).r p ≤ labelBits k :=
  single_le_sum (f := (Sh k).r) (fun _ _ => Nat.zero_le _) (mem_univ p)

theorem rr_le (k p : ℕ) : rr k p ≤ labelBits k := by
  by_cases hp : p < (Sh k).L
  · rw [rr_eq k ⟨p, hp⟩]; exact r_le_labelBits k _
  · rw [rr_ge k p (by omega)]; omega

theorem off_le (k : ℕ) (p : Fin (Sh k).L) : (Sh k).off p ≤ labelBits k :=
  sum_le_sum_of_subset (subset_univ _)

theorem of_le (k p : ℕ) : of k p ≤ labelBits k := by
  by_cases hp : p < (Sh k).L
  · rw [of_eq k ⟨p, hp⟩]; exact off_le k _
  · simp only [of, codes]; rw [finTab_look_ge _ _ _ (by omega)]; omega

theorem oo_le (k p : ℕ) : oo k p ≤ Cube.WidthPlan.a k := by
  by_cases hp : p < (Sh k).L
  · rw [oo_eq k ⟨p, hp⟩]
    have := (Sh k).outOffset_add_le_total ⟨p, hp⟩
    show _ ≤ (Sh k).outTotal + ((Sh k).L - 1); omega
  · simp only [oo, codes]; rw [finTab_look_ge _ _ _ (by omega)]; omega

theorem bank_eq (k i s : ℕ) (hi : i < (Sh k).d) (hs : s ≤ (Sh k).size i) :
    bank k i s = (Multiscale.PlanCanList.ofList 0 (((Bk k).forms i s).map (Sh k).labelCode),
      Multiscale.PlanCanList.ofList 0 (((Bk k).flips i s).map flipCode)) := by
  simp only [bank, codes, Tape.look_tab, hi, ↓reduceIte, show s < (Sh k).size i + 1 by omega]

theorem bank_ge (k i s : ℕ) (h : ¬ (i < (Sh k).d ∧ s ≤ (Sh k).size i)) :
    bank k i s = Ty.blank TBank := by
  simp only [bank, codes, Tape.look_tab]
  by_cases hi : i < (Sh k).d
  · rw [if_pos hi, Tape.look_tab, if_neg (by omega)]
  · rw [if_neg hi]; rfl

theorem fc_eq (k i s j : ℕ) (hi : i < (Sh k).d) (hs : s ≤ (Sh k).size i) :
    fc k i s j = (Sh k).labelCode ((Bk k).formAt i s j) := by
  rw [fc, bank_eq k i s hi hs, Multiscale.PlanCanList.ofList_look, Shape.Banks.formAt]
  by_cases hj : j < ((Bk k).forms i s).length
  · rw [Multiscale.PlanCanList.getD_map _ _ 0 hj]
  · rw [Multiscale.PlanCanList.getD_of_le _ (by simpa using hj), Multiscale.PlanCanList.getD_of_le _ (by omega),
      labelCode_zero]

theorem fm_eq (k i s j : ℕ) (hi : i < (Sh k).d) (hs : s ≤ (Sh k).size i) :
    fm k i s j = flipCode ((Bk k).flipAt i s j) := by
  rw [fm, bank_eq k i s hi hs, Multiscale.PlanCanList.ofList_look, Shape.Banks.flipAt]
  by_cases hj : j < ((Bk k).flips i s).length
  · rw [Multiscale.PlanCanList.getD_map _ _ 0 hj]
  · rw [Multiscale.PlanCanList.getD_of_le _ (by simpa using hj), Multiscale.PlanCanList.getD_of_le _ (by omega),
      flipCode_zero]

theorem nF_eq (k i s : ℕ) (hi : i < (Sh k).d) (hs : s ≤ (Sh k).size i) :
    nF k i s = ((Bk k).forms i s).length := by
  rw [nF, bank_eq k i s hi hs]; simp

theorem nG_eq (k i s : ℕ) (hi : i < (Sh k).d) (hs : s ≤ (Sh k).size i) :
    nG k i s = ((Bk k).flips i s).length := by
  rw [nG, bank_eq k i s hi hs]; simp

theorem fc_lt (k i s j : ℕ) : fc k i s j < W k := by
  by_cases h : i < (Sh k).d ∧ s ≤ (Sh k).size i
  · rw [fc_eq k i s j h.1 h.2]; exact (Sh k).labelCode_lt _
  · rw [fc, bank_ge k i s h]; simp [Ty.blank, Tape.empty, Tape.look, W]

theorem fm_lt (k i s j : ℕ) : fm k i s j < 2 ^ (Sh k).L := by
  by_cases h : i < (Sh k).d ∧ s ≤ (Sh k).size i
  · rw [fm_eq k i s j h.1 h.2]; exact flipCode_lt _
  · rw [fm, bank_ge k i s h]; simp [Ty.blank, Tape.empty, Tape.look]

/-! ## Colours -/

def dig (k u p : ℕ) : ℕ := u / 2 ^ of k p % 2 ^ rr k p
def colN (k i s j φ p y : ℕ) : ℕ := (dotN (dig k (fc k i s j) p) y (rr k p) + wbit (fm k i s φ) p) % 2

theorem dig_code (k : ℕ) (v : (Sh k).Label) (p : Fin (Sh k).L) :
    dig k ((Sh k).labelCode v) p = (bits ((Sh k).r p)).loc (v p) := by
  rw [dig, of_eq, rr_eq]
  conv_rhs => rw [← (Sh k).labelOf_labelCode v]
  exact (RAM.bitsOf_loc _ _).symm

theorem dig_lt (k u p : ℕ) : dig k u p < 2 ^ rr k p := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem colN_lt (k i s j φ p y : ℕ) : colN k i s j φ p y < 2 := Nat.mod_lt _ (by norm_num)

/-- The colour of a letter, from the codes of the bank. -/
theorem colN_eq (k i : ℕ) (c : Shape.BState) (p : Fin (Sh k).L) (y : (Sh k).Letter p)
    (hi : i < (Sh k).d) (hs : c.1 ≤ (Sh k).size i) :
    (Shape.colourAt (Sh k) (Bk k) i c p y).val =
      colN k i c.1 c.2.1 c.2.2 p ((bits ((Sh k).r p)).loc y) := by
  unfold Shape.colourAt colN
  rw [val_add_F, fc_eq k i _ _ hi hs, fm_eq k i _ _ hi hs, dig_code, rr_eq, dotN_loc,
    flipCode_wbit]

/-! ## Red counts and eligibility -/

def redN (k i s j φ u : ℕ) : ℕ :=
  (List.range (Sh k).L).countP fun p => decide (bl k p = i ∧ colN k i s j φ p (dig k u p) = 0)

def sizeN (k i : ℕ) : ℕ := (List.range (Sh k).L).countP fun p => decide (bl k p = i)

/-- `srcOK` (`src = true`) and `dstOK` (`src = false`) from the codes. -/
def okN (src : Bool) (k i : ℕ) (c : Shape.BState) (u : ℕ) : Bool :=
  decide (redN k i c.1 c.2.1 c.2.2 u = (if src then c.1 else 0) + (sizeN k i - c.1) / 2)

theorem sizeN_eq (k i : ℕ) : sizeN k i = (Sh k).size i := by
  unfold sizeN Shape.size Shape.block
  rw [card_filter_eq_countP]
  exact List.countP_congr fun n hn => by
    have hn' : n < (Sh k).L := List.mem_range.1 hn
    rw [dif_pos hn', bl_eq k ⟨n, hn'⟩]

theorem redN_eq (k i : ℕ) (c : Shape.BState) (v : (Sh k).Label)
    (hi : i < (Sh k).d) (hs : c.1 ≤ (Sh k).size i) :
    Shape.redCount (Sh k) (Bk k) i c v = redN k i c.1 c.2.1 c.2.2 ((Sh k).labelCode v) := by
  unfold Shape.redCount Shape.block redN
  rw [filter_filter, card_filter_eq_countP]
  refine List.countP_congr fun n hn => ?_
  have hn' : n < (Sh k).L := List.mem_range.1 hn
  have e := colN_eq k i c ⟨n, hn'⟩ (v ⟨n, hn'⟩) hi hs
  have e2 := dig_code k v ⟨n, hn'⟩
  simp only at e e2
  rw [dif_pos hn', bl_eq k ⟨n, hn'⟩, e2, ← e]
  simp only [ZMod.val_eq_zero]

theorem srcOK_eq (k i : ℕ) (c : Shape.BState) (v : (Sh k).Label)
    (hi : i < (Sh k).d) (hs : c.1 ≤ (Sh k).size i) :
    Shape.srcOK (Sh k) (Bk k) i c v = okN true k i c ((Sh k).labelCode v) := by
  unfold Shape.srcOK okN Shape.target
  rw [redN_eq k i c v hi hs, sizeN_eq]
  exact Bool.eq_iff_iff.2 (by simp [beq_iff_eq])

theorem dstOK_eq (k i : ℕ) (c : Shape.BState) (v : (Sh k).Label)
    (hi : i < (Sh k).d) (hs : c.1 ≤ (Sh k).size i) :
    Shape.dstOK (Sh k) (Bk k) i c v = okN false k i c ((Sh k).labelCode v) := by
  unfold Shape.dstOK okN Shape.target
  rw [redN_eq k i c v hi hs, sizeN_eq]
  exact Bool.eq_iff_iff.2 (by simp [beq_iff_eq])

/-! ## Flags -/

theorem oo_sum (k p : ℕ) (hp : p < (Sh k).L) : oo k p = ∑ q ∈ range p, (2 ^ rr k q - 1) := by
  rw [oo_eq k ⟨p, hp⟩]
  unfold Shape.outOffset
  rw [Finset.sum_filter, sum_fin_range, ← sum_range_ite_lt _ p (Sh k).L hp.le]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.1 hn
  rw [dif_pos hn', rr_eq k ⟨n, hn'⟩]
  simp [Fin.mk_lt_mk]

theorem outTotal_sum (k : ℕ) : (Sh k).outTotal = ∑ q ∈ range (Sh k).L, (2 ^ rr k q - 1) := by
  unfold Shape.outTotal
  rw [sum_fin_range]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.1 hn
  rw [dif_pos hn', rr_eq k ⟨n, hn'⟩]

/-- The out-slot position of an out-slot index `x` (`L` if none). -/
def posN (k x : ℕ) : ℕ :=
  ((List.range (Sh k).L).find? fun p => decide (x < oo k p + (2 ^ rr k p - 1))).getD (Sh k).L

theorem posN_spec (k x : ℕ) (hx : x < (Sh k).outTotal) :
    posN k x < (Sh k).L ∧ oo k (posN k x) ≤ x ∧ x < oo k (posN k x) + (2 ^ rr k (posN k x) - 1) := by
  have hL : 0 < (Sh k).L := (Sh k).p₀.pos
  have hlast : oo k ((Sh k).L - 1) + (2 ^ rr k ((Sh k).L - 1) - 1) = (Sh k).outTotal := by
    rw [oo_sum k _ (by omega), outTotal_sum, ← sum_range_succ, Nat.sub_add_cancel hL]
  have h : ∃ p, p < (Sh k).L ∧ x < oo k p + (2 ^ rr k p - 1) := ⟨(Sh k).L - 1, by omega, by omega⟩
  have hN : Nat.find h < (Sh k).L := (Nat.find_spec h).1
  have e : posN k x = Nat.find h := by
    unfold posN
    have := Multiscale.PlanCanParams.find?_getD_eq h (Sh k).L hN
    rw [← this]
    congr 1
    refine List.find?_congr fun p hp => ?_
    have := List.mem_range.1 hp
    simp [this]
  rw [e]
  refine ⟨hN, ?_, (Nat.find_spec h).2⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0, oo_sum k 0 hL]; simp
  · have hmin := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    simp only [not_and, not_lt] at hmin
    have h1 := hmin (by omega)
    rw [oo_sum k _ (by omega)] at h1
    rw [oo_sum k _ hN]
    have : ∑ q ∈ range (Nat.find h), (2 ^ rr k q - 1) =
        ∑ q ∈ range (Nat.find h - 1), (2 ^ rr k q - 1) + (2 ^ rr k (Nat.find h - 1) - 1) := by
      rw [← sum_range_succ, Nat.sub_add_cancel h0]
    omega

def xN (k q : ℕ) : ℕ := q % (m k + Cube.WidthPlan.a k) - m k - ((Sh k).L - 1)
def pN (k q : ℕ) : ℕ := posN k (xN k q)

/-- The flag of column `q` for the node `(u, (s, j, φ))` expanded in block `i`. -/
def flagN (k want i s j φ u q : ℕ) : ℕ :=
  if m k ≤ q % (m k + Cube.WidthPlan.a k) ∧ (Sh k).L - 1 ≤ q % (m k + Cube.WidthPlan.a k) - m k then
    (if bl k (pN k q) = i ∧ (colN k i s j φ (pN k q) (dig k u (pN k q)) +
      dotN (dig k (fc k i s j) (pN k q)) (xN k q - oo k (pN k q) + 1) (rr k (pN k q))) % 2 = want
      then 1 else 0)
  else 0

theorem flag_eq (k : ℕ) (want : F) (i : ℕ) (c : Shape.BState) (v : (Sh k).Label) (q : ℕ)
    (hi : i < (Sh k).d) (hs : c.1 ≤ (Sh k).size i) :
    Shape.flag (Sh k) (Bk k) (m k) want i c v q =
      flagN k want.val i c.1 c.2.1 c.2.2 ((Sh k).labelCode v) q := by
  have hH : (Sh k).H (m k) = m k + Cube.WidthPlan.a k := rfl
  have hm := m_pos k
  have hlt : q % (m k + Cube.WidthPlan.a k) < m k + Cube.WidthPlan.a k := Nat.mod_lt _ (by omega)
  unfold flagN
  by_cases h1 : m k ≤ q % (m k + Cube.WidthPlan.a k)
  swap
  · rw [Shape.flag_query _ _ _ _ _ _ _ _ (by rw [hH]; omega), if_neg (by tauto)]
  have hx : q % (m k + Cube.WidthPlan.a k) - m k < (Sh k).auxDim := by
    show _ < Cube.WidthPlan.a k; omega
  rw [Shape.flag_aux (Sh k) (Bk k) (m k) want i c v q ⟨_, hx⟩ (by rw [hH]; simp only; omega)]
  by_cases h2 : (Sh k).L - 1 ≤ q % (m k + Cube.WidthPlan.a k) - m k
  swap
  · rw [if_neg (by tauto)]
    rcases hsym : (Sh k).auxIndex.symm ⟨_, hx⟩ with ⟨p, y⟩ | ⟨p, hp⟩
    · exfalso
      have := congrArg Fin.val ((Equiv.symm_apply_eq _).1 hsym)
      rw [Shape.auxIndex_out (Sh k) p y.1 y.2] at this
      simp only at this
      omega
    · rfl
  rw [if_pos ⟨h1, h2⟩]
  have hX : xN k q < (Sh k).outTotal := by
    unfold xN; unfold Shape.auxDim at hx; omega
  obtain ⟨hpL, hp1, hp2⟩ := posN_spec k (xN k q) hX
  have hp1' : oo k (pN k q) ≤ xN k q := hp1
  have hxN : xN k q + ((Sh k).L - 1) = q % (m k + Cube.WidthPlan.a k) - m k := by unfold xN; omega
  let P : Fin (Sh k).L := ⟨pN k q, hpL⟩
  have hr : rr k (pN k q) = (Sh k).r P := rr_eq k P
  have hyc2 : xN k q - oo k (pN k q) + 1 < 2 ^ (Sh k).r P := by
    rw [← hr]; have := Nat.one_le_two_pow (n := rr k (pN k q)); unfold pN at *; omega
  let yl : (Sh k).Letter P := RAM.bitsOf ((Sh k).r P) (xN k q - oo k (pN k q) + 1)
  have hyl : (bits ((Sh k).r P)).loc yl = xN k q - oo k (pN k q) + 1 := by
    rw [RAM.bitsOf_loc, Nat.mod_eq_of_lt hyc2]
  have hy0 : yl ≠ 0 := by
    intro h; rw [h] at hyl; simp [bits_loc] at hyl
  have hsym : (Sh k).auxIndex.symm ⟨_, hx⟩ = .inl ⟨P, ⟨yl, hy0⟩⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [Shape.auxIndex_out, hyl, ← oo_eq k P]
    show q % (m k + Cube.WidthPlan.a k) - m k =
      (Sh k).L - 1 + (oo k (pN k q) + (xN k q - oo k (pN k q) + 1 - 1))
    omega
  rw [hsym]
  have hcol : (Shape.colourAt (Sh k) (Bk k) i c P (v P + yl)).val =
      (colN k i c.1 c.2.1 c.2.2 (pN k q) (dig k ((Sh k).labelCode v) (pN k q)) +
        dotN (dig k (fc k i c.1 c.2.1) (pN k q)) (xN k q - oo k (pN k q) + 1) (rr k (pN k q))) % 2 := by
    have e1 : Shape.colourAt (Sh k) (Bk k) i c P (v P + yl) =
        Shape.colourAt (Sh k) (Bk k) i c P (v P) + Binary.dot ((Bk k).formAt i c.1 c.2.1 P) yl := by
      unfold Shape.colourAt; rw [dot_add_right]; ring
    have e2 := colN_eq k i c P (v P) hi hs
    have e3 := dig_code k v P
    have e4 := dig_code k ((Bk k).formAt i c.1 c.2.1) P
    rw [← fc_eq k i _ _ hi hs] at e4
    simp only [P] at e2 e3 e4 hr
    rw [e1, val_add_F, e2, ← e3, ← dotN_loc, hyl, ← e4, ← hr]
  have hb := bl_eq k P
  simp only [P] at hb hcol
  simp only
  rw [hb]
  by_cases hb2 : (Sh k).blk P = i
  · by_cases hc2 : Shape.colourAt (Sh k) (Bk k) i c P (v P + yl) = want
    · rw [if_pos ⟨hb2, hc2⟩, if_pos ⟨hb2, by rw [← hcol, hc2]⟩]
    · rw [if_neg (by tauto), if_neg]
      rintro ⟨-, h⟩
      exact hc2 (ZMod.val_injective _ (by rw [hcol, h]))
  · rw [if_neg (by tauto), if_neg (by tauto)]

theorem flags_eq (k : ℕ) (want : F) (i : ℕ) (c : Shape.BState) (v : (Sh k).Label)
    (hi : i < (Sh k).d) (hs : c.1 ≤ (Sh k).size i) :
    Shape.flags (Sh k) (Bk k) (m k) want i c v =
      Tape.tab (2 * (m k + Cube.WidthPlan.a k)) (flagN k want.val i c.1 c.2.1 c.2.2 ((Sh k).labelCode v)) :=
  Multiscale.PlanCanList.tab_congr fun q _ => flag_eq k want i c v q hi hs

/-! ## The tables at width `k` -/

def okF : Bool → (k : ℕ) → ℕ → Shape.BState → (Sh k).Label → Bool
  | true, k => Shape.srcOK (Sh k) (Bk k)
  | false, k => Shape.dstOK (Sh k) (Bk k)

theorem okF_eq (src : Bool) (k i : ℕ) (c : Shape.BState) (v : (Sh k).Label)
    (hi : i < (Sh k).d) (hs : c.1 ≤ (Sh k).size i) :
    okF src k i c v = okN src k i c ((Sh k).labelCode v) := by
  cases src
  · exact dstOK_eq k i c v hi hs
  · exact srcOK_eq k i c v hi hs

/-- The state tapes of all blocks. -/
def StT (k : ℕ) : Tape (Tape TState.T) :=
  Tape.tab (Sh k).d fun i => Multiscale.PlanCanList.ofList zS (Shape.states (Sh k) (Bk k) i)

/-- All levels `0..d` of the ingress (`true`) or egress (`false`) tree, encoded. -/
def LvT (src : Bool) (k : ℕ) : Tape (Tape NodeT.T) :=
  Tape.tab ((Sh k).d + 1) fun n => Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) n)

/-- Level `n` read from the table. -/
def lvl (src : Bool) (k n : ℕ) : Tape NodeT.T := (LvT src k).look n (Ty.blank (a NodeT))

theorem lvl_eq (src : Bool) (k n : ℕ) (hn : n ≤ (Sh k).d) :
    lvl src k n = Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) n) := by
  simp only [lvl, LvT, Tape.look_tab, show n < (Sh k).d + 1 by omega, ↓reduceIte]

/-- Level 0: every label code with parent `0` and no states. -/
theorem level0_eq (src : Bool) (k : ℕ) :
    Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) 0) =
      Tape.tab (W k) fun u => (u, 0, Tape.tab 0 fun _ => zS) := by
  unfold encLevel Shape.level Shape.labels
  rw [List.map_map, List.map_map, Multiscale.PlanCanList.ofList_map_range]
  refine Multiscale.PlanCanList.tab_congr fun u hu => ?_
  simp only [Function.comp, encNode, Multiscale.PlanCanList.ofList_nil]
  rw [(Sh k).labelCode_labelOf u hu]

/-- One level step, as the filtered product range the RAM computes. -/
theorem lvl_step (src : Bool) (k j : ℕ) (hj : j < (Sh k).d) :
    Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) (j+1)) =
      Multiscale.PlanCanList.ofList zN
        (((List.range ((Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) j)).len *
            ((StT k).look j (Ty.blank (a TState))).len)).filter fun r =>
          okN src k j (((StT k).look j (Ty.blank (a TState))).look
              (r % ((StT k).look j (Ty.blank (a TState))).len) zS)
            ((Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) j)).look
              (r / ((StT k).look j (Ty.blank (a TState))).len) zN).1).map fun r =>
          let X := Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) j)
          let st := (StT k).look j (Ty.blank (a TState))
          ((X.look (r / st.len) zN).1, r / st.len,
            appendT (X.look (r / st.len) zN).2.2 (st.look (r % st.len) zS))) := by
  have hst : (StT k).look j (Ty.blank (a TState)) =
      Multiscale.PlanCanList.ofList zS (Shape.states (Sh k) (Bk k) j) := by
    simp only [StT, Tape.look_tab, hj, ↓reduceIte]
  rw [hst, encLevel_succ]
  simp only [Multiscale.PlanCanList.ofList_len, Multiscale.PlanCanList.ofList_look]
  congr 1
  rw [encLevel_length]
  have hM : ∀ r ∈ List.range ((Shape.level (Sh k) (Bk k) (okF src k) j).length *
      (Shape.states (Sh k) (Bk k) j).length),
      r / (Shape.states (Sh k) (Bk k) j).length < (Shape.level (Sh k) (Bk k) (okF src k) j).length ∧
      r % (Shape.states (Sh k) (Bk k) j).length < (Shape.states (Sh k) (Bk k) j).length := by
    intro r hr
    have hr := List.mem_range.1 hr
    have hM0 : 0 < (Shape.states (Sh k) (Bk k) j).length := by
      rcases Nat.eq_zero_or_pos (Shape.states (Sh k) (Bk k) j).length with h0 | h0
      · rw [h0] at hr; simp at hr
      · exact h0
    exact ⟨(Nat.div_lt_iff_lt_mul hM0).2 hr, Nat.mod_lt _ hM0⟩
  refine congrArg _ (List.filter_congr fun r hr => ?_)
  obtain ⟨h1, h2⟩ := hM r hr
  have hmem : (Shape.states (Sh k) (Bk k) j).getD (r % (Shape.states (Sh k) (Bk k) j).length) (0,0,0) ∈
      Shape.states (Sh k) (Bk k) j := by
    rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem h2
  rw [okF_eq src k j _ _ hj (states_fst_le _ _ _ _ hmem), (encLevel_getD _ _ _ j _ h1).1]
  rfl

/-! ## Descriptors, folds, leaves and the directory from the level table -/

/-- Facts about a node of level `i+1` of a tree: its last state is a state of block `i`. -/
theorem node_last (src : Bool) (k i e : ℕ) (he : e < (Shape.level (Sh k) (Bk k) (okF src k) (i+1)).length) :
    let n := (Shape.level (Sh k) (Bk k) (okF src k) (i+1)).getD e ((Sh k).labelOf 0, [])
    n.2.getLastD (0,0,0) = (Multiscale.PlanCanList.ofList zS n.2).look i zS ∧
      ((Multiscale.PlanCanList.ofList zS n.2).look i zS).1 ≤ (Sh k).size i := by
  intro n
  have hn : (n.1, n.2) ∈ Shape.level (Sh k) (Bk k) (okF src k) (i+1) :=
    Shape.getD_mem_level _ _ _ _ _ he
  obtain ⟨hl, hall⟩ := (Shape.mem_level _ _ _ _ _ _).1 hn
  rw [Multiscale.PlanCanList.ofList_look, getLastD_of_length _ _ i hl]
  exact ⟨rfl, states_fst_le _ _ _ _ (hall i (by omega)).1⟩

theorem ingress_eq (k i : ℕ) (hi : i < (Sh k).d) :
    (Sh k).ingressLevel (Bk k) (m k) i = Tape.tab (lvl true k (i+1)).len fun e =>
      (((lvl true k (i+1)).look e zN).2.1, Tape.tab (2 * (m k + Cube.WidthPlan.a k))
        (flagN k 1 i (((lvl true k (i+1)).look e zN).2.2.look i zS).1
          (((lvl true k (i+1)).look e zN).2.2.look i zS).2.1
          (((lvl true k (i+1)).look e zN).2.2.look i zS).2.2 ((lvl true k (i+1)).look e zN).1)) := by
  rw [lvl_eq true k (i+1) (by omega)]
  unfold Shape.ingressLevel
  rw [show Shape.srcOK (Sh k) (Bk k) = okF true k from rfl]
  try simp only [Multiscale.PlanCanList.ofList_len]
  rw [encLevel_length]
  refine Multiscale.PlanCanList.tab_congr fun e he => ?_
  rw [Multiscale.PlanCanList.ofList_look]
  obtain ⟨g1, g2⟩ := encLevel_getD (Sh k) (Bk k) (okF true k) (i+1) e he
  obtain ⟨h1, h2⟩ := node_last true k i e he
  rw [encLevel_parent _ _ _ i e he, g1, g2]
  try simp only at h1 h2
  rw [h1, flags_eq k 1 i _ _ hi h2]
  rfl

theorem egress_eq (k i : ℕ) (hi : i < (Sh k).d) :
    (Sh k).egressLevel (Bk k) (m k) i = Tape.tab (lvl false k (i+1)).len fun e =>
      (e, Tape.tab (2 * (m k + Cube.WidthPlan.a k))
        (flagN k 0 i (((lvl false k (i+1)).look e zN).2.2.look i zS).1
          (((lvl false k (i+1)).look e zN).2.2.look i zS).2.1
          (((lvl false k (i+1)).look e zN).2.2.look i zS).2.2 ((lvl false k (i+1)).look e zN).1)) := by
  rw [lvl_eq false k (i+1) (by omega)]
  unfold Shape.egressLevel
  rw [show Shape.dstOK (Sh k) (Bk k) = okF false k from rfl]
  try simp only [Multiscale.PlanCanList.ofList_len]
  rw [encLevel_length]
  refine Multiscale.PlanCanList.tab_congr fun e he => ?_
  rw [Multiscale.PlanCanList.ofList_look]
  obtain ⟨g1, g2⟩ := encLevel_getD (Sh k) (Bk k) (okF false k) (i+1) e he
  obtain ⟨h1, h2⟩ := node_last false k i e he
  rw [g1, g2]
  try simp only at h1 h2
  rw [h1, flags_eq k 0 i _ _ hi h2]
  rfl

theorem fold_eq (k i : ℕ) (hi : i < (Sh k).d) :
    (Sh k).egressFold (Bk k) i = Tape.tab (lvl false k i).len fun e =>
      Multiscale.PlanCanList.ofList (0, 0) (((List.range (lvl false k (i+1)).len).filter fun c =>
        decide (((lvl false k (i+1)).look c zN).2.1 = e)).map fun c => (0, c)) := by
  rw [lvl_eq false k i (by omega), lvl_eq false k (i+1) (by omega)]
  unfold Shape.egressFold
  rw [show Shape.dstOK (Sh k) (Bk k) = okF false k from rfl]
  simp only [Multiscale.PlanCanList.ofList_len]
  rw [encLevel_length, encLevel_length]
  refine Multiscale.PlanCanList.tab_congr fun e he => ?_
  rw [Shape.parents_length]
  have hk : ((List.range (Shape.level (Sh k) (Bk k) (okF false k) (i + 1)).length).filter fun c =>
      (Shape.parents (Sh k) (Bk k) (okF false k) i).getD c 0 == e) =
      (List.range (Shape.level (Sh k) (Bk k) (okF false k) (i + 1)).length).filter fun c =>
        decide (((Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF false k) (i + 1))).look c zN).2.1 = e) :=
    List.filter_congr fun c hc => by
      rw [Multiscale.PlanCanList.ofList_look, encLevel_parent _ _ _ i c (List.mem_range.1 hc)]
      exact Bool.eq_iff_iff.2 (by simp [beq_iff_eq])
  rw [hk]
  unfold Multiscale.PlanCanList.ofList
  rw [List.length_map]
  exact Multiscale.PlanCanList.tab_congr fun j hj => (Multiscale.PlanCanList.getD_map _ _ 0 hj).symm

/-- The leaf index of the label with code `lc` and states `ks`. -/
def leafN (k lc : ℕ) (ks : Tape TState.T) : ℕ :=
  (Multiscale.PlanCanList.optEnc ((List.range (lvl true k (Sh k).d).len).find? fun j =>
    decide (((lvl true k (Sh k).d).look j zN).1 = lc) &&
      tapeEq ((lvl true k (Sh k).d).look j zN).2.2 ks)).2

theorem leaf_eq (k : ℕ) (σ : (Sh k).Key) (v : (Sh k).Label) :
    (Sh k).leafIndex (Bk k) σ v =
      leafN k ((Sh k).labelCode v) (Multiscale.PlanCanList.ofList zS ((Sh k).keyStates σ)) := by
  classical
  unfold leafN
  rw [lvl_eq true k _ le_rfl]
  try simp only [Multiscale.PlanCanList.ofList_len]
  rw [encLevel_length]
  set lv := Shape.level (Sh k) (Bk k) (okF true k) (Sh k).d
  have hP : ∀ j ∈ List.range lv.length,
      (decide (((Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF true k) (Sh k).d)).look j zN).1 =
          (Sh k).labelCode v) &&
        tapeEq ((Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF true k) (Sh k).d)).look j zN).2.2
          (Multiscale.PlanCanList.ofList zS ((Sh k).keyStates σ))) =
      (lv.getD j ((Sh k).labelOf 0, []) == (v, (Sh k).keyStates σ)) := by
    intro j hj
    obtain ⟨g1, g2⟩ := encLevel_getD (Sh k) (Bk k) (okF true k) _ j (List.mem_range.1 hj)
    rw [Multiscale.PlanCanList.ofList_look, g1, g2, tapeEq_ofList]
    refine Bool.eq_iff_iff.2 ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← (Sh k).labelOf_labelCode (lv.getD j _).1, h1, (Sh k).labelOf_labelCode], h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], h2⟩
  rw [List.find?_congr hP]
  unfold Shape.leafIndex
  rw [show Shape.srcOK (Sh k) (Bk k) = okF true k from rfl]
  simp only
  by_cases hm : (v, (Sh k).keyStates σ) ∈ lv
  · rw [if_pos hm, Multiscale.PlanCanList.idxOf_eq_find?_range _ _ ((Sh k).labelOf 0, [])]
    cases h : (List.range lv.length).find? fun j => lv.getD j ((Sh k).labelOf 0, []) == (v, (Sh k).keyStates σ)
    · exfalso
      obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hm
      have := List.find?_eq_none.1 h j (List.mem_range.2 hj)
      rw [List.getD_eq_getElem _ _ hj, hj'] at this
      simp at this
    · rfl
  · rw [if_neg hm]
    have h : ((List.range lv.length).find? fun j =>
        lv.getD j ((Sh k).labelOf 0, []) == (v, (Sh k).keyStates σ)) = none :=
      List.find?_eq_none.2 fun j hj => by
        have hj := List.mem_range.1 hj
        rw [List.getD_eq_getElem _ _ hj]
        intro h'
        exact hm (by rw [← beq_iff_eq.1 h']; exact List.getElem_mem hj)
    rw [h]; rfl

theorem key_states_look (k j : ℕ) (hj : j < nK k) :
    ((keyTab k).1.look j (Ty.blank KeyEnc)).2.1 = Multiscale.PlanCanList.ofList zS ((Sh k).keyStates (key k j)) := by
  have e : (keyTab k).1 = Tape.tab (nK k) fun e => keyEnc k (key k e) := rfl
  rw [e, Tape.look_tab, if_pos hj]
  rfl

/-- The free directory from the egress leaves, parametric in the `Dst` test `dst` and the
packed local index `pk` of a label code (both per key index). -/
def dirN (k : ℕ) (dst : ℕ → ℕ → Bool) (pk : ℕ → ℕ → ℕ) : Tape (Tape (ℕ × ℕ)) :=
  Tape.tab (lvl false k (Sh k).d).len fun e =>
    Multiscale.PlanCanList.ofList (0, 0) (((List.range (nK k)).filter fun j =>
      tapeEq ((keyTab k).1.look j (Ty.blank KeyEnc)).2.1 ((lvl false k (Sh k).d).look e zN).2.2 &&
        dst j ((lvl false k (Sh k).d).look e zN).1).map fun j =>
      (j, pk j ((lvl false k (Sh k).d).look e zN).1))

open Classical in
theorem dir_eq (k : ℕ) (dst : ℕ → ℕ → Bool) (pk : ℕ → ℕ → ℕ)
    (hdst : ∀ j < nK k, ∀ v : (Sh k).Label, dst j ((Sh k).labelCode v) = decide ((Bk k).Dst (key k j) v))
    (hpk : ∀ j < nK k, ∀ v : (Sh k).Label, (Bk k).Dst (key k j) v →
      pk j ((Sh k).labelCode v) =
        AdaptiveDFT.FlatLabelConvolutionRAM.pack ((Sh k).ell (key k j)) ((Sh k).localOf (Bk k) (key k j) v)) :
    (Sh k).freeDirectory (Bk k) = dirN k dst pk := by
  unfold dirN
  rw [lvl_eq false k _ le_rfl]
  unfold Shape.freeDirectory
  rw [show Shape.dstOK (Sh k) (Bk k) = okF false k from rfl]
  try simp only [Multiscale.PlanCanList.ofList_len]
  rw [encLevel_length]
  refine Multiscale.PlanCanList.tab_congr fun e he => ?_
  rw [Multiscale.PlanCanList.ofList_look]
  obtain ⟨g1, g2⟩ := encLevel_getD (Sh k) (Bk k) (okF false k) _ e he
  rw [g1, g2]
  show Multiscale.PlanCanList.ofList (0, 0) _ = _
  rw [zipIdx_eq_range _ ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩, List.filterMap_map,
    Multiscale.PlanCanList.map_filter_eq_filterMap]
  refine congrArg _ (List.filterMap_congr fun j hj => ?_)
  have hj : j < nK k := List.mem_range.1 hj
  have hk1 := key_states_look k j hj
  set n := (Shape.level (Sh k) (Bk k) (okF false k) (Sh k).d).getD e ((Sh k).labelOf 0, [])
  have hk2 : tapeEq ((keyTab k).1.look j (Ty.blank KeyEnc)).2.1 (Multiscale.PlanCanList.ofList zS n.2) =
      decide ((Sh k).keyStates (key k j) = n.2) := by rw [hk1, tapeEq_ofList]
  have hk3 := hdst j hj n.1
  have hkey : ((Sh k).keyList (Bk k)).getD j ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩ = key k j := rfl
  simp only [Function.comp]
  rw [show ((Sh k).keyList (Bk k)).getD j _ = key k j from hkey]
  rw [hk2, hk3]
  by_cases h1 : (Sh k).keyStates (key k j) = n.2
  · by_cases h2 : (Bk k).Dst (key k j) n.1
    · rw [if_pos ⟨h1, h2⟩, if_pos (by simp [h1, h2]), hpk j hj _ h2]
    · rw [if_neg (fun h => h2 h.2), decide_eq_false h2, Bool.and_false]; rfl
  · rw [if_neg (fun h => h1 h.1), decide_eq_false h1, Bool.false_and]; rfl

end
end Cube.PlanStageTrees


