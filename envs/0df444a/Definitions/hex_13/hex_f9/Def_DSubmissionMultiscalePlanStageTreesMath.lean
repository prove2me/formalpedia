-- Prove2me | Definitions.hex_13.hex_f9.Def_DSubmissionMultiscalePlanStageTreesMath
-- name    : DSubmissionMultiscalePlanStageTreesMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:23:23.005222+00:00
-- url     : https://prove2.me/theorems/13f9adf6-6790-5e05-b86e-75d14fecf9f8
-- title:
--   D module Submission.Multiscale.PlanStageTreesMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_38.hex_6c.Def_DSubmissionMultiscalePlanCounting
import Definitions.hex_e0.hex_6b.Def_DSubmissionMultiscaleInputsWidth
import Definitions.hex_9f.hex_6b.Def_DSubmissionMultiscalePlanTreeFacts2
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler


/-! # D2 helper: numeric forms of the tree tables (work item D2 of `PlannerSpec`) -/
set_option autoImplicit false

namespace Multiscale.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty OAI.PowerSaving.Binary
open Finset
open Multiscale.WidthPlan Multiscale.PlannerSpec
open Multiscale.ChartDigits (wbit wbit_lt)
noncomputable section

/-! ## Bits (copied from `PlanStageEndsMath`, work item B1) -/

theorem wbit_low (x y b c : ℕ) (hb : b < c) : wbit (x + 2 ^ c * y) b = wbit x b := by
  unfold wbit
  have : 2 ^ c * y = 2 ^ b * (2 * (2 ^ (c - b - 1) * y)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]; congr 2; omega
  rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.add_mul_mod_self_left]

theorem wbit_top (x y b : ℕ) (hx : x < 2 ^ b) : wbit (x + 2 ^ b * y) b = y % 2 := by
  unfold wbit
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hx, zero_add]

theorem wbit_of_lt (x b : ℕ) (hx : x < 2 ^ b) : wbit x b = 0 := by
  unfold wbit; rw [Nat.div_eq_of_lt hx]

theorem digits_lt (c : ℕ → ℕ) (hc : ∀ n, c n < 2) (N : ℕ) :
    ∑ n ∈ range N, c n * 2 ^ n < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    have := hc N
    have : c N * 2 ^ N ≤ 1 * 2 ^ N := Nat.mul_le_mul_right _ (by omega)
    omega

theorem wbit_digits (c : ℕ → ℕ) (hc : ∀ n, c n < 2) (N q : ℕ) :
    wbit (∑ n ∈ range N, c n * 2 ^ n) q = if q < N then c q else 0 := by
  induction N with
  | zero => simp [wbit]
  | succ N ih =>
    rw [sum_range_succ, mul_comm (c N)]
    rcases lt_trichotomy q N with h | h | h
    · rw [wbit_low _ _ _ _ h, ih, if_pos h, if_pos (by omega)]
    · subst h
      rw [wbit_top _ _ _ (digits_lt c hc q), if_pos (by omega), Nat.mod_eq_of_lt (hc q)]
    · rw [if_neg (by omega)]
      apply wbit_of_lt
      have h1 := digits_lt c hc N
      have h2 : 2 ^ N * c N ≤ 2 ^ N * 1 := Nat.mul_le_mul_left _ (by have := hc N; omega)
      have h3 : 2 ^ (N + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at h3
      omega

theorem wbit_mod (x r b : ℕ) (hb : b < r) : wbit (x % 2 ^ r) b = wbit x b := by
  conv_rhs => rw [← Nat.mod_add_div x (2 ^ r)]
  rw [wbit_low _ _ _ _ hb]

theorem wbit_div (x o b : ℕ) : wbit (x / 2 ^ o) b = wbit x (o + b) := by
  unfold wbit; rw [Nat.div_div_eq_div_mul, ← pow_add]

theorem letter_bit (r : ℕ) (y : Bits r) (b : Fin r) : wbit ((bits r).loc y) b.val = (y b).val :=
  bits_div r y b

/-- Sums over `Fin L` as sums over `range L`. -/
theorem sum_fin_range {L : ℕ} (g : Fin L → ℕ) :
    ∑ p : Fin L, g p = ∑ n ∈ range L, (if h : n < L then g ⟨n, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun n => if h : n < L then g ⟨n, h⟩ else 0)]
  exact sum_congr rfl fun p _ => by simp [p.isLt]

theorem flipCode_wbit {L : ℕ} (φ : Fin L → F) (q : Fin L) :
    wbit (flipCode φ) q.val = (φ q).val := by
  unfold flipCode
  rw [sum_fin_range, show (∑ n ∈ range L, if h : n < L then (φ ⟨n, h⟩).val * 2 ^ (⟨n, h⟩ : Fin L).val
      else 0) = ∑ n ∈ range L, (if h : n < L then (φ ⟨n, h⟩).val else 0) * 2 ^ n from
    sum_congr rfl fun n _ => by split_ifs <;> simp]
  rw [wbit_digits _ (fun n => by split_ifs; exacts [ZMod.val_lt _, by norm_num]), if_pos q.isLt]
  simp [q.isLt]

theorem flipCode_lt {L : ℕ} (φ : Fin L → F) : flipCode φ < 2 ^ L := by
  unfold flipCode
  rw [sum_fin_range, show (∑ n ∈ range L, if h : n < L then (φ ⟨n, h⟩).val * 2 ^ (⟨n, h⟩ : Fin L).val
      else 0) = ∑ n ∈ range L, (if h : n < L then (φ ⟨n, h⟩).val else 0) * 2 ^ n from
    sum_congr rfl fun n _ => by split_ifs <;> simp]
  exact digits_lt _ (fun n => by split_ifs; exacts [ZMod.val_lt _, by norm_num]) L

theorem flipCode_zero {L : ℕ} : flipCode (0 : Fin L → F) = 0 := by simp [flipCode]

theorem labelCode_zero (S : Shape) : S.labelCode 0 = 0 := by
  simp [Shape.labelCode, bits_loc]

theorem countP_eq_sum (q : ℕ → Bool) (N : ℕ) :
    (List.range N).countP q = ∑ n ∈ range N, if q n then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [PlanCanList.countP_range_succ, ih, sum_range_succ]

/-- Cardinality of a filter over `Fin L` as a count over `range L`. -/
theorem card_filter_eq_countP {L : ℕ} (P : Fin L → Prop) [DecidablePred P] :
    (univ.filter P).card = (List.range L).countP fun n => if h : n < L then decide (P ⟨n, h⟩) else false := by
  rw [countP_eq_sum, card_filter, sum_fin_range]
  exact sum_congr rfl fun n _ => by split_ifs <;> simp_all

/-! ## Numeric tables read from the bench -/

def rr (k p : ℕ) : ℕ := ((PlanCanParams.params k).2.1.2.2.2.2).look p 0
def bl (k p : ℕ) : ℕ := ((PlanCanParams.params k).2.1.2.2.2.1).look p 0
def of (k p : ℕ) : ℕ := ((codes k).1.1).look p 0
def oo (k p : ℕ) : ℕ := ((codes k).1.2).look p 0
def bank (k i s : ℕ) : TBank.T := ((codes k).2.look i (Ty.blank (a TBank))).look s (Ty.blank TBank)
def fc (k i s j : ℕ) : ℕ := (bank k i s).1.look j 0
def fm (k i s j : ℕ) : ℕ := (bank k i s).2.look j 0
def nF (k i s : ℕ) : ℕ := (bank k i s).1.len
def nG (k i s : ℕ) : ℕ := (bank k i s).2.len

theorem finTab_look (n : ℕ) (g : Fin n → ℕ) (p : Fin n) : (finTab n g).look p 0 = g p := by
  simp [finTab, Tape.look_tab, p.isLt]

theorem finTab_look_ge (n : ℕ) (g : Fin n → ℕ) (p : ℕ) (hp : n ≤ p) : (finTab n g).look p 0 = 0 := by
  simp [finTab, Tape.look_tab]; omega

theorem rr_eq (k : ℕ) (p : Fin (Sh k).L) : rr k p = (Sh k).r p := PlanCanParams.r_look k p

theorem bl_eq (k : ℕ) (p : Fin (Sh k).L) : bl k p = (Sh k).blk p := PlanCanParams.blk_look k p

theorem of_eq (k : ℕ) (p : Fin (Sh k).L) : of k p = (Sh k).off p := finTab_look _ _ p

theorem oo_eq (k : ℕ) (p : Fin (Sh k).L) : oo k p = (Sh k).outOffset p := finTab_look _ _ p

theorem rr_ge (k p : ℕ) (hp : (Sh k).L ≤ p) : rr k p = 0 := by
  rw [rr, PlanCanParams.params_r, Tape.look_tab]; exact if_neg (Nat.not_lt.2 hp)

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

theorem oo_le (k p : ℕ) : oo k p ≤ WidthPlan.a k := by
  by_cases hp : p < (Sh k).L
  · rw [oo_eq k ⟨p, hp⟩]
    have := (Sh k).outOffset_add_le_total ⟨p, hp⟩
    show _ ≤ (Sh k).outTotal + ((Sh k).L - 1); omega
  · simp only [oo, codes]; rw [finTab_look_ge _ _ _ (by omega)]; omega

theorem bank_eq (k i s : ℕ) (hi : i < (Sh k).d) (hs : s ≤ (Sh k).size i) :
    bank k i s = (PlanCanList.ofList 0 (((Bk k).forms i s).map (Sh k).labelCode),
      PlanCanList.ofList 0 (((Bk k).flips i s).map flipCode)) := by
  simp only [bank, codes, Tape.look_tab, hi, ↓reduceIte, show s < (Sh k).size i + 1 by omega]

theorem bank_ge (k i s : ℕ) (h : ¬ (i < (Sh k).d ∧ s ≤ (Sh k).size i)) :
    bank k i s = Ty.blank TBank := by
  simp only [bank, codes, Tape.look_tab]
  by_cases hi : i < (Sh k).d
  · rw [if_pos hi, Tape.look_tab, if_neg (by omega)]
  · rw [if_neg hi]; rfl

theorem fc_eq (k i s j : ℕ) (hi : i < (Sh k).d) (hs : s ≤ (Sh k).size i) :
    fc k i s j = (Sh k).labelCode ((Bk k).formAt i s j) := by
  rw [fc, bank_eq k i s hi hs, PlanCanList.ofList_look, Shape.Banks.formAt]
  by_cases hj : j < ((Bk k).forms i s).length
  · rw [PlanCanList.getD_map _ _ 0 hj]
  · rw [PlanCanList.getD_of_le _ (by simpa using hj), PlanCanList.getD_of_le _ (by omega),
      labelCode_zero]

theorem fm_eq (k i s j : ℕ) (hi : i < (Sh k).d) (hs : s ≤ (Sh k).size i) :
    fm k i s j = flipCode ((Bk k).flipAt i s j) := by
  rw [fm, bank_eq k i s hi hs, PlanCanList.ofList_look, Shape.Banks.flipAt]
  by_cases hj : j < ((Bk k).flips i s).length
  · rw [PlanCanList.getD_map _ _ 0 hj]
  · rw [PlanCanList.getD_of_le _ (by simpa using hj), PlanCanList.getD_of_le _ (by omega),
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
def dotN (x y r : ℕ) : ℕ := (∑ b ∈ range r, wbit x b * wbit y b) % 2
def colN (k i s j φ p y : ℕ) : ℕ := (dotN (dig k (fc k i s j) p) y (rr k p) + wbit (fm k i s φ) p) % 2

theorem dig_code (k : ℕ) (v : (Sh k).Label) (p : Fin (Sh k).L) :
    dig k ((Sh k).labelCode v) p = (bits ((Sh k).r p)).loc (v p) := by
  rw [dig, of_eq, rr_eq]
  conv_rhs => rw [← (Sh k).labelOf_labelCode v]
  exact (RAM.bitsOf_loc _ _).symm

theorem dotN_loc (r : ℕ) (x y : Bits r) :
    dotN ((bits r).loc x) ((bits r).loc y) r = (Binary.dot x y).val := by
  unfold dotN Binary.dot
  have h := ChartDigits.val_lin (univ : Finset (Fin r)) (fun i => (x i).val) y
  have e : ∑ i : Fin r, x i * y i = ∑ i : Fin r, (((x i).val : ℕ) : F) * y i :=
    sum_congr rfl fun i _ => by rw [ZMod.natCast_zmod_val]
  rw [e, h, ← Fin.sum_univ_eq_sum_range (fun b => wbit ((bits r).loc x) b * wbit ((bits r).loc y) b)]
  congr 1
  exact sum_congr rfl fun i _ => by rw [letter_bit, letter_bit]

theorem dig_lt (k u p : ℕ) : dig k u p < 2 ^ rr k p := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem dotN_lt (x y r : ℕ) : dotN x y r < 2 := Nat.mod_lt _ (by norm_num)

theorem colN_lt (k i s j φ p y : ℕ) : colN k i s j φ p y < 2 := Nat.mod_lt _ (by norm_num)

theorem val_add_F (x y : F) : (x + y).val = (x.val + y.val) % 2 := ZMod.val_add x y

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

/-! ## Block states as a filtered product range -/

theorem map_eq_filterMap_range (N M : ℕ) (hNM : N ≤ M) {β : Type*} (g : ℕ → β) :
    (List.range N).map g = (List.range M).filterMap fun j => if j < N then some (g j) else none := by
  obtain ⟨e, rfl⟩ : ∃ e, M = N + e := ⟨M - N, by omega⟩
  rw [List.range_add, List.filterMap_append, List.filterMap_map]
  have h2 : (List.range e).filterMap ((fun j => if j < N then some (g j) else none) ∘ (N + ·)) = [] :=
    List.filterMap_eq_nil_iff.2 fun j _ => by simp
  rw [h2, List.append_nil]
  refine (List.filterMap_eq_map_iff_forall_eq_some.2 fun j hj => ?_).symm
  rw [if_pos (List.mem_range.1 hj)]

theorem flatMap_map_range (F G s : ℕ) :
    (List.range F).flatMap (fun k => (List.range G).map fun φ => (s, k, φ)) =
      (List.range (F * G)).map fun j => (s, j / G, j % G) := by
  have h := PlanCanList.flatMap_filterMap_range (List.range F) 0 G fun k φ => some (s, k, φ)
  simp only [List.length_range] at h
  have e0 : (fun k : ℕ => (List.range G).map fun φ : ℕ => (s, k, φ)) =
      fun k : ℕ => (List.range G).filterMap fun φ : ℕ => some (s, k, φ) :=
    funext fun k => (List.filterMap_eq_map_iff_forall_eq_some.2 fun _ _ => rfl).symm
  rw [e0, h, ← List.filterMap_eq_map_iff_forall_eq_some.2 fun _ _ => rfl]
  refine List.filterMap_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  have : j / G < F := by
    rcases Nat.eq_zero_or_pos G with h0 | h0
    · subst h0; simp at hj
    · exact (Nat.div_lt_iff_lt_mul h0).2 hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_range this]

/-- **States as a filtered product range.** `M` bounds every `|forms|·|flips|`. -/
theorem states_eq (S : Shape) (B : S.Banks) (i M : ℕ)
    (hM : ∀ s, s < S.size i + 1 → (B.forms i s).length * (B.flips i s).length ≤ M) :
    Shape.states S B i = ((List.range ((S.size i + 1) * M)).filter fun j =>
        decide (j % M < (B.forms i (j / M)).length * (B.flips i (j / M)).length)).map fun j =>
      (j / M, j % M / (B.flips i (j / M)).length, j % M % (B.flips i (j / M)).length) := by
  unfold Shape.states
  have e1 : ∀ s ∈ List.range (S.size i + 1),
      ((List.range (B.forms i s).length).flatMap fun k =>
        (List.range (B.flips i s).length).map fun φ => (s, k, φ)) =
      (List.range M).filterMap fun j => if j < (B.forms i s).length * (B.flips i s).length then
        some (s, j / (B.flips i s).length, j % (B.flips i s).length) else none := by
    intro s hs
    rw [flatMap_map_range]
    exact map_eq_filterMap_range _ _ (hM s (List.mem_range.1 hs)) _
  rw [List.flatMap_congr e1, PlanCanList.flatMap_filterMap_range _ 0, List.length_range,
    PlanCanList.map_filter_eq_filterMap]
  refine List.filterMap_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0; simp at hj
    · exact h0
  have : j / M < S.size i + 1 := (Nat.div_lt_iff_lt_mul hM0).2 hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_range this, Option.getD_some]
  by_cases h : j % M < (B.forms i (j / M)).length * (B.flips i (j / M)).length
  · simp [h]
  · simp [h]

theorem states_fst_le (S : Shape) (B : S.Banks) (i : ℕ) (c : Shape.BState)
    (hc : c ∈ Shape.states S B i) : c.1 ≤ S.size i := by
  unfold Shape.states at hc
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hc
  obtain ⟨s, hs, _, _, _, _, rfl⟩ := hc
  simp; omega

/-! ## Flags -/

theorem sum_range_ite_lt (g : ℕ → ℕ) (p L : ℕ) (hp : p ≤ L) :
    ∑ n ∈ range L, (if n < p then g n else 0) = ∑ n ∈ range p, g n := by
  rw [← Finset.sum_filter]
  congr 1
  ext n; simp only [mem_filter, mem_range]; omega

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
    have := PlanCanParams.find?_getD_eq h (Sh k).L hN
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

def xN (k q : ℕ) : ℕ := q % (m k + WidthPlan.a k) - m k - ((Sh k).L - 1)
def pN (k q : ℕ) : ℕ := posN k (xN k q)

/-- The flag of column `q` for the node `(u, (s, j, φ))` expanded in block `i`. -/
def flagN (k want i s j φ u q : ℕ) : ℕ :=
  if m k ≤ q % (m k + WidthPlan.a k) ∧ (Sh k).L - 1 ≤ q % (m k + WidthPlan.a k) - m k then
    (if bl k (pN k q) = i ∧ (colN k i s j φ (pN k q) (dig k u (pN k q)) +
      dotN (dig k (fc k i s j) (pN k q)) (xN k q - oo k (pN k q) + 1) (rr k (pN k q))) % 2 = want
      then 1 else 0)
  else 0

theorem flag_eq (k : ℕ) (want : F) (i : ℕ) (c : Shape.BState) (v : (Sh k).Label) (q : ℕ)
    (hi : i < (Sh k).d) (hs : c.1 ≤ (Sh k).size i) :
    Shape.flag (Sh k) (Bk k) (m k) want i c v q =
      flagN k want.val i c.1 c.2.1 c.2.2 ((Sh k).labelCode v) q := by
  have hH : (Sh k).H (m k) = m k + WidthPlan.a k := rfl
  have hm := m_pos k
  have hlt : q % (m k + WidthPlan.a k) < m k + WidthPlan.a k := Nat.mod_lt _ (by omega)
  unfold flagN
  by_cases h1 : m k ≤ q % (m k + WidthPlan.a k)
  swap
  · rw [Shape.flag_query _ _ _ _ _ _ _ _ (by rw [hH]; omega), if_neg (by tauto)]
  have hx : q % (m k + WidthPlan.a k) - m k < (Sh k).auxDim := by
    show _ < WidthPlan.a k; omega
  rw [Shape.flag_aux (Sh k) (Bk k) (m k) want i c v q ⟨_, hx⟩ (by rw [hH]; simp only; omega)]
  by_cases h2 : (Sh k).L - 1 ≤ q % (m k + WidthPlan.a k) - m k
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
  have hxN : xN k q + ((Sh k).L - 1) = q % (m k + WidthPlan.a k) - m k := by unfold xN; omega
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
    show q % (m k + WidthPlan.a k) - m k =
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
      Tape.tab (2 * (m k + WidthPlan.a k)) (flagN k want.val i c.1 c.2.1 c.2.2 ((Sh k).labelCode v)) :=
  PlanCanList.tab_congr fun q _ => flag_eq k want i c v q hi hs

/-! ## Encoded tree levels -/

/-- An encoded node: `(label code, parent index, block states)`. -/
abbrev NodeT : Ty := p w (p w (a TState))

abbrev zN : NodeT.T := Ty.blank NodeT
abbrev zS : TState.T := Ty.blank TState

/-- Append one state to a state tape (the shape the RAM writes). -/
def appendT (X : Tape TState.T) (x : TState.T) : Tape TState.T :=
  Tape.tab (X.len + 1) fun e => if (if e < X.len then 1 else 0) = 0 then x else X.look e zS

theorem appendT_ofList (cs : List Shape.BState) (x : Shape.BState) :
    appendT (PlanCanList.ofList zS cs) x = PlanCanList.ofList zS (cs ++ [x]) :=
  (PlanCanList.ofList_concat zS cs x).symm

section Levels
variable (S : Shape) (B : S.Banks) (ok : ℕ → Shape.BState → S.Label → Bool)

def encNode (n : S.Node) (e : ℕ) : NodeT.T := (S.labelCode n.1, e, PlanCanList.ofList zS n.2)

def encLevel : ℕ → List NodeT.T
  | 0 => (S.level B ok 0).map fun n => encNode S n 0
  | i+1 => ((S.level B ok (i+1)).zip (S.parents B ok i)).map fun ne => encNode S ne.1 ne.2

theorem encLevel_length (n : ℕ) : (encLevel S B ok n).length = (S.level B ok n).length := by
  cases n with
  | zero => simp [encLevel]
  | succ i => simp [encLevel, Shape.parents_length]

theorem encLevel_getD (n e : ℕ) (he : e < (S.level B ok n).length) :
    ((encLevel S B ok n).getD e zN).1 = S.labelCode ((S.level B ok n).getD e (S.labelOf 0, [])).1 ∧
    ((encLevel S B ok n).getD e zN).2.2 =
      PlanCanList.ofList zS ((S.level B ok n).getD e (S.labelOf 0, [])).2 := by
  have he' : e < (encLevel S B ok n).length := by rwa [encLevel_length]
  rw [List.getD_eq_getElem _ _ he', List.getD_eq_getElem _ _ he]
  cases n with
  | zero => simp [encLevel, encNode]
  | succ i => simp [encLevel, encNode]

theorem encLevel_parent (i e : ℕ) (he : e < (S.level B ok (i+1)).length) :
    ((encLevel S B ok (i+1)).getD e zN).2.1 = (S.parents B ok i).getD e 0 := by
  have he' : e < (encLevel S B ok (i+1)).length := by rwa [encLevel_length]
  have hp : e < (S.parents B ok i).length := by rwa [Shape.parents_length]
  rw [List.getD_eq_getElem _ _ he', List.getD_eq_getElem _ _ hp]
  simp [encLevel, encNode]

theorem zip_map_same {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map fun a => (f a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem zip_flatMap_zipIdx {α β γ : Type*} (l : List α) (k : ℕ) (f : α → List β) (h : α → β → γ) :
    (l.flatMap fun a => (f a).map (h a)).zip ((l.zipIdx k).flatMap fun x => (f x.1).map fun _ => x.2) =
      (l.zipIdx k).flatMap fun x => (f x.1).map fun b => (h x.1 b, x.2) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.zip_append (by simp), ih]
    congr 1
    rw [← zip_map_same]

theorem encLevel_succ (i : ℕ) :
    encLevel S B ok (i+1) =
      ((List.range ((encLevel S B ok i).length * (Shape.states S B i).length)).filter fun j =>
        ok i ((Shape.states S B i).getD (j % (Shape.states S B i).length) (0,0,0))
          ((S.level B ok i).getD (j / (Shape.states S B i).length) (S.labelOf 0, [])).1).map fun j =>
        (((encLevel S B ok i).getD (j / (Shape.states S B i).length) zN).1,
          j / (Shape.states S B i).length,
          appendT ((encLevel S B ok i).getD (j / (Shape.states S B i).length) zN).2.2
            ((Shape.states S B i).getD (j % (Shape.states S B i).length) (0,0,0))) := by
  set st := Shape.states S B i
  set M := st.length
  set lv := S.level B ok i
  have hz : (S.level B ok (i+1)).zip (S.parents B ok i) =
      (lv.zipIdx).flatMap fun x => (st.filter fun c => ok i c x.1.1).map fun c =>
        ((x.1.1, x.1.2 ++ [c]), x.2) :=
    zip_flatMap_zipIdx lv 0 (fun n => st.filter fun c => ok i c n.1) (fun n c => (n.1, n.2 ++ [c]))
  have e1 : ∀ x : S.Node × ℕ, ((st.filter fun c => ok i c x.1.1).map fun c =>
        ((x.1.1, x.1.2 ++ [c]), x.2)).map (fun ne => encNode S ne.1 ne.2) =
      ((List.range M).filter fun j => ok i (st.getD j (0,0,0)) x.1.1).map fun j =>
        encNode S (x.1.1, x.1.2 ++ [st.getD j (0,0,0)]) x.2 := by
    intro x
    rw [PlanCanList.filter_eq_filter_range st (0,0,0), List.map_map, List.map_map]
    rfl
  show (((S.level B ok (i+1)).zip (S.parents B ok i)).map fun ne => encNode S ne.1 ne.2) = _
  rw [hz, List.map_flatMap, List.flatMap_congr (fun x _ => e1 x),
    PlanCanList.flatMap_filter_map_range _ ((S.labelOf 0, []), 0) M, List.length_zipIdx,
    encLevel_length]
  have hlen : ∀ j ∈ List.range (lv.length * M), j / M < lv.length := fun j hj => by
    have hj := List.mem_range.1 hj
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · rw [h0] at hj; simp at hj
      · exact h0
    exact (Nat.div_lt_iff_lt_mul hM).2 hj
  have hzi : ∀ j ∈ List.range (lv.length * M),
      lv.zipIdx.getD (j / M) ((S.labelOf 0, []), 0) = (lv.getD (j / M) (S.labelOf 0, []), j / M) := by
    intro j hj
    have h := hlen j hj
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_zipIdx]
    simp
  rw [List.filter_congr fun j hj => by rw [hzi j hj]]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_of_mem_filter hj
  obtain ⟨g1, g2⟩ := encLevel_getD S B ok i (j / M) (hlen j hj')
  rw [hzi j hj', g1, g2, appendT_ofList]
  rfl

end Levels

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
  Tape.tab (Sh k).d fun i => PlanCanList.ofList zS (Shape.states (Sh k) (Bk k) i)

/-- All levels `0..d` of the ingress (`true`) or egress (`false`) tree, encoded. -/
def LvT (src : Bool) (k : ℕ) : Tape (Tape NodeT.T) :=
  Tape.tab ((Sh k).d + 1) fun n => PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) n)

/-- Level `n` read from the table. -/
def lvl (src : Bool) (k n : ℕ) : Tape NodeT.T := (LvT src k).look n (Ty.blank (a NodeT))

theorem lvl_eq (src : Bool) (k n : ℕ) (hn : n ≤ (Sh k).d) :
    lvl src k n = PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) n) := by
  simp only [lvl, LvT, Tape.look_tab, show n < (Sh k).d + 1 by omega, ↓reduceIte]

theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ s ∈ range n, f s := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem states_length (S : Shape) (B : S.Banks) (i : ℕ) :
    (Shape.states S B i).length =
      ∑ s ∈ range (S.size i + 1), (B.forms i s).length * (B.flips i s).length := by
  unfold Shape.states
  rw [List.length_flatMap, list_sum_range]
  exact sum_congr rfl fun s _ => by rw [flatMap_map_range]; simp

/-- Level 0: every label code with parent `0` and no states. -/
theorem level0_eq (src : Bool) (k : ℕ) :
    PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) 0) =
      Tape.tab (W k) fun u => (u, 0, Tape.tab 0 fun _ => zS) := by
  unfold encLevel Shape.level Shape.labels
  rw [List.map_map, List.map_map, PlanCanList.ofList_map_range]
  refine PlanCanList.tab_congr fun u hu => ?_
  simp only [Function.comp, encNode, PlanCanList.ofList_nil]
  rw [(Sh k).labelCode_labelOf u hu]

/-- One level step, as the filtered product range the RAM computes. -/
theorem lvl_step (src : Bool) (k j : ℕ) (hj : j < (Sh k).d) :
    PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) (j+1)) =
      PlanCanList.ofList zN
        (((List.range ((PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) j)).len *
            ((StT k).look j (Ty.blank (a TState))).len)).filter fun r =>
          okN src k j (((StT k).look j (Ty.blank (a TState))).look
              (r % ((StT k).look j (Ty.blank (a TState))).len) zS)
            ((PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) j)).look
              (r / ((StT k).look j (Ty.blank (a TState))).len) zN).1).map fun r =>
          let X := PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) j)
          let st := (StT k).look j (Ty.blank (a TState))
          ((X.look (r / st.len) zN).1, r / st.len,
            appendT (X.look (r / st.len) zN).2.2 (st.look (r % st.len) zS))) := by
  have hst : (StT k).look j (Ty.blank (a TState)) =
      PlanCanList.ofList zS (Shape.states (Sh k) (Bk k) j) := by
    simp only [StT, Tape.look_tab, hj, ↓reduceIte]
  rw [hst, encLevel_succ]
  simp only [PlanCanList.ofList_len, PlanCanList.ofList_look]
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

theorem getLastD_of_length {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length = i + 1) :
    l.getLastD d = l.getD i d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, h, List.getD_eq_getElem?_getD]
  rfl

/-- Facts about a node of level `i+1` of a tree: its last state is a state of block `i`. -/
theorem node_last (src : Bool) (k i e : ℕ) (he : e < (Shape.level (Sh k) (Bk k) (okF src k) (i+1)).length) :
    let n := (Shape.level (Sh k) (Bk k) (okF src k) (i+1)).getD e ((Sh k).labelOf 0, [])
    n.2.getLastD (0,0,0) = (PlanCanList.ofList zS n.2).look i zS ∧
      ((PlanCanList.ofList zS n.2).look i zS).1 ≤ (Sh k).size i := by
  intro n
  have hn : (n.1, n.2) ∈ Shape.level (Sh k) (Bk k) (okF src k) (i+1) :=
    Shape.getD_mem_level _ _ _ _ _ he
  obtain ⟨hl, hall⟩ := (Shape.mem_level _ _ _ _ _ _).1 hn
  rw [PlanCanList.ofList_look, getLastD_of_length _ _ i hl]
  exact ⟨rfl, states_fst_le _ _ _ _ (hall i (by omega)).1⟩

theorem ingress_eq (k i : ℕ) (hi : i < (Sh k).d) :
    (Sh k).ingressLevel (Bk k) (m k) i = Tape.tab (lvl true k (i+1)).len fun e =>
      (((lvl true k (i+1)).look e zN).2.1, Tape.tab (2 * (m k + WidthPlan.a k))
        (flagN k 1 i (((lvl true k (i+1)).look e zN).2.2.look i zS).1
          (((lvl true k (i+1)).look e zN).2.2.look i zS).2.1
          (((lvl true k (i+1)).look e zN).2.2.look i zS).2.2 ((lvl true k (i+1)).look e zN).1)) := by
  rw [lvl_eq true k (i+1) (by omega)]
  unfold Shape.ingressLevel
  rw [show Shape.srcOK (Sh k) (Bk k) = okF true k from rfl]
  try simp only [PlanCanList.ofList_len]
  rw [encLevel_length]
  refine PlanCanList.tab_congr fun e he => ?_
  rw [PlanCanList.ofList_look]
  obtain ⟨g1, g2⟩ := encLevel_getD (Sh k) (Bk k) (okF true k) (i+1) e he
  obtain ⟨h1, h2⟩ := node_last true k i e he
  rw [encLevel_parent _ _ _ i e he, g1, g2]
  try simp only at h1 h2
  rw [h1, flags_eq k 1 i _ _ hi h2]
  rfl

theorem egress_eq (k i : ℕ) (hi : i < (Sh k).d) :
    (Sh k).egressLevel (Bk k) (m k) i = Tape.tab (lvl false k (i+1)).len fun e =>
      (e, Tape.tab (2 * (m k + WidthPlan.a k))
        (flagN k 0 i (((lvl false k (i+1)).look e zN).2.2.look i zS).1
          (((lvl false k (i+1)).look e zN).2.2.look i zS).2.1
          (((lvl false k (i+1)).look e zN).2.2.look i zS).2.2 ((lvl false k (i+1)).look e zN).1)) := by
  rw [lvl_eq false k (i+1) (by omega)]
  unfold Shape.egressLevel
  rw [show Shape.dstOK (Sh k) (Bk k) = okF false k from rfl]
  try simp only [PlanCanList.ofList_len]
  rw [encLevel_length]
  refine PlanCanList.tab_congr fun e he => ?_
  rw [PlanCanList.ofList_look]
  obtain ⟨g1, g2⟩ := encLevel_getD (Sh k) (Bk k) (okF false k) (i+1) e he
  obtain ⟨h1, h2⟩ := node_last false k i e he
  rw [g1, g2]
  try simp only at h1 h2
  rw [h1, flags_eq k 0 i _ _ hi h2]
  rfl

theorem fold_eq (k i : ℕ) (hi : i < (Sh k).d) :
    (Sh k).egressFold (Bk k) i = Tape.tab (lvl false k i).len fun e =>
      PlanCanList.ofList (0, 0) (((List.range (lvl false k (i+1)).len).filter fun c =>
        decide (((lvl false k (i+1)).look c zN).2.1 = e)).map fun c => (0, c)) := by
  rw [lvl_eq false k i (by omega), lvl_eq false k (i+1) (by omega)]
  unfold Shape.egressFold
  rw [show Shape.dstOK (Sh k) (Bk k) = okF false k from rfl]
  simp only [PlanCanList.ofList_len]
  rw [encLevel_length, encLevel_length]
  refine PlanCanList.tab_congr fun e he => ?_
  rw [Shape.parents_length]
  have hk : ((List.range (Shape.level (Sh k) (Bk k) (okF false k) (i + 1)).length).filter fun c =>
      (Shape.parents (Sh k) (Bk k) (okF false k) i).getD c 0 == e) =
      (List.range (Shape.level (Sh k) (Bk k) (okF false k) (i + 1)).length).filter fun c =>
        decide (((PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF false k) (i + 1))).look c zN).2.1 = e) :=
    List.filter_congr fun c hc => by
      rw [PlanCanList.ofList_look, encLevel_parent _ _ _ i c (List.mem_range.1 hc)]
      exact Bool.eq_iff_iff.2 (by simp [beq_iff_eq])
  rw [hk]
  unfold PlanCanList.ofList
  rw [List.length_map]
  exact PlanCanList.tab_congr fun j hj => (PlanCanList.getD_map _ _ 0 hj).symm

/-- Equality of two state tapes, as the RAM tests it. -/
def tapeEq (X Y : Tape TState.T) : Bool :=
  decide (X.len = Y.len) && decide ((List.range X.len).countP (fun j => !decide (X.look j zS = Y.look j zS)) = 0)

theorem tapeEq_ofList (l l' : List Shape.BState) :
    tapeEq (PlanCanList.ofList zS l) (PlanCanList.ofList zS l') = decide (l = l') := by
  refine Bool.eq_iff_iff.2 ?_
  simp only [tapeEq, PlanCanList.ofList_len, PlanCanList.ofList_look, Bool.and_eq_true,
    decide_eq_true_eq, List.countP_eq_zero, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not,
    not_not]
  constructor
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (of_decide_eq_true hl) fun j h1 h2 => ?_
    have := h j h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  · rintro rfl; exact ⟨decide_eq_true rfl, fun _ _ => rfl⟩

/-- The leaf index of the label with code `lc` and states `ks`. -/
def leafN (k lc : ℕ) (ks : Tape TState.T) : ℕ :=
  (PlanCanList.optEnc ((List.range (lvl true k (Sh k).d).len).find? fun j =>
    decide (((lvl true k (Sh k).d).look j zN).1 = lc) &&
      tapeEq ((lvl true k (Sh k).d).look j zN).2.2 ks)).2

theorem leaf_eq (k : ℕ) (σ : (Sh k).Key) (v : (Sh k).Label) :
    (Sh k).leafIndex (Bk k) σ v =
      leafN k ((Sh k).labelCode v) (PlanCanList.ofList zS ((Sh k).keyStates σ)) := by
  classical
  unfold leafN
  rw [lvl_eq true k _ le_rfl]
  try simp only [PlanCanList.ofList_len]
  rw [encLevel_length]
  set lv := Shape.level (Sh k) (Bk k) (okF true k) (Sh k).d
  have hP : ∀ j ∈ List.range lv.length,
      (decide (((PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF true k) (Sh k).d)).look j zN).1 =
          (Sh k).labelCode v) &&
        tapeEq ((PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF true k) (Sh k).d)).look j zN).2.2
          (PlanCanList.ofList zS ((Sh k).keyStates σ))) =
      (lv.getD j ((Sh k).labelOf 0, []) == (v, (Sh k).keyStates σ)) := by
    intro j hj
    obtain ⟨g1, g2⟩ := encLevel_getD (Sh k) (Bk k) (okF true k) _ j (List.mem_range.1 hj)
    rw [PlanCanList.ofList_look, g1, g2, tapeEq_ofList]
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
  · rw [if_pos hm, PlanCanList.idxOf_eq_find?_range _ _ ((Sh k).labelOf 0, [])]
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
    ((keyTab k).1.look j (Ty.blank KeyEnc)).2.1 = PlanCanList.ofList zS ((Sh k).keyStates (key k j)) := by
  have e : (keyTab k).1 = Tape.tab (nK k) fun e => keyEnc k (key k e) := rfl
  rw [e, Tape.look_tab, if_pos hj]
  rfl

/-- The free directory from the egress leaves, parametric in the `Dst` test `dst` and the
packed local index `pk` of a label code (both per key index). -/
def dirN (k : ℕ) (dst : ℕ → ℕ → Bool) (pk : ℕ → ℕ → ℕ) : Tape (Tape (ℕ × ℕ)) :=
  Tape.tab (lvl false k (Sh k).d).len fun e =>
    PlanCanList.ofList (0, 0) (((List.range (nK k)).filter fun j =>
      tapeEq ((keyTab k).1.look j (Ty.blank KeyEnc)).2.1 ((lvl false k (Sh k).d).look e zN).2.2 &&
        dst j ((lvl false k (Sh k).d).look e zN).1).map fun j =>
      (j, pk j ((lvl false k (Sh k).d).look e zN).1))

theorem zipIdx_eq_range {α : Type*} (l : List α) (d : α) :
    l.zipIdx = (List.range l.length).map fun j => (l.getD j d, j) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, zero_add]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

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
  try simp only [PlanCanList.ofList_len]
  rw [encLevel_length]
  refine PlanCanList.tab_congr fun e he => ?_
  rw [PlanCanList.ofList_look]
  obtain ⟨g1, g2⟩ := encLevel_getD (Sh k) (Bk k) (okF false k) _ e he
  rw [g1, g2]
  show PlanCanList.ofList (0, 0) _ = _
  rw [zipIdx_eq_range _ ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩, List.filterMap_map,
    PlanCanList.map_filter_eq_filterMap]
  refine congrArg _ (List.filterMap_congr fun j hj => ?_)
  have hj : j < nK k := List.mem_range.1 hj
  have hk1 := key_states_look k j hj
  set n := (Shape.level (Sh k) (Bk k) (okF false k) (Sh k).d).getD e ((Sh k).labelOf 0, [])
  have hk2 : tapeEq ((keyTab k).1.look j (Ty.blank KeyEnc)).2.1 (PlanCanList.ofList zS n.2) =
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
end Multiscale.PlanStageTrees


