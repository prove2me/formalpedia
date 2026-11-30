-- Prove2me | Definitions.hex_90.hex_56.Def_CB_147
-- name    : CB_147
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:10:08.801195+00:00
-- url     : https://prove2.me/theorems/90565217-1819-5f22-9fb7-4b55a49f1414
-- title:
--   Coordinating Boundaries library, part 147
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.DRV.Defs`, `Solutions.DRV.Bridge`, `Solutions.DRV.Math`, `Solutions.DRV.Count`, `Solutions.DRV.Stage`, `Solutions.DRV.PolyA`, `Solutions.DRV.PolyB`, `Solutions.DRV.PolyC`, `Solutions.DRV.PolyD`, `Solutions.DRV.Main`, `Stub:CoordBoundaries.Throughput.M2.exists_stage` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_210`, `Definitions.Def_CB_60`, `Definitions.Def_CB_91`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_8d.hex_18.Def_CB_210
import Definitions.hex_ab.hex_19.Def_CB_60
import Definitions.hex_5e.hex_b2.Def_CB_91

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.DRV
open Alg Smp M1 M2
abbrev DIn := (ℕ × ℕ × ℕ × ℕ) × PartL × List (List ℕ) × LInst
noncomputable def slp : (ℕ × ℕ × ℕ × ℕ) × PartL × List (List ℕ) × List (List (List ℕ)) × LInst →
    Option OutL := Classical.choose exists_stageLP
noncomputable def slpF (x : DIn) (H : List (List (List ℕ))) : Option OutL :=
  slp (x.1, x.2.1, x.2.2.1, H, x.2.2.2)
def lenX (x : DIn) : ℕ := x.2.1.2.length
def nX (x : DIn) : ℕ := x.2.2.2.2.length
def rJ (x : DIn) (j : ℕ) : ℕ := (job x.2.2.2 j).2.1
def dJ (x : DIn) (j : ℕ) : ℕ := (job x.2.2.2 j).2.2
def hiK (x : DIn) (k : ℕ) : ℕ := x.2.1.1.getD (k + 1) 0
def BLc (x : DIn) (j : ℕ) : ℕ := (List.range (lenX x)).countP fun k => decide (hiK x k ≤ rJ x j)
def BRc (x : DIn) (j : ℕ) : ℕ := (List.range (lenX x)).countP fun k => decide (hiK x k < dJ x j)
def glob (x : DIn) (j : ℕ) : Bool := !decide (BLc x j = BRc x j)
def ge8 (e : ℕ × ℕ) : Bool := decide (0 < e.2) && decide (e.2 ≤ 8 * e.1)
def ge4 (e : ℕ × ℕ) : Bool := decide (0 < e.2) && decide (e.2 ≤ 4 * e.1)
def yE (d : OutL) (j k : ℕ) : ℕ × ℕ := (d.1.getD j []).getD k (0, 1)
def trkD (x : DIn) (d : OutL) : List (List ℕ) :=
  (List.range (lenX x)).map fun k => (List.range (nX x)).filter fun j =>
    glob x j && (decide (k = BLc x j) || decide (k = BRc x j)) && ge8 (yE d j k)
def trk (x : DIn) (od : Option OutL) : List (List ℕ) :=
  match od with
  | none => List.replicate (lenX x) []
  | some d => trkD x d
noncomputable def hsR (x : DIn) : ℕ → List (List (List ℕ))
  | 0 => []
  | t + 1 => hsR x t ++ [trk x (slpF x (hsR x t))]
def NX (x : DIn) : ℕ := min x.1.2.2.2 (400 * x.1.1 ^ 2 * nX x + 2)
def cntD (x : DIn) (H : List (List ℕ)) (d : OutL) : ℕ :=
  ((List.range (nX x)).filter fun j =>
    glob x j && decide (BLc x j < lenX x) && decide (BRc x j < lenX x) &&
      ge4 (yE d j (BLc x j)) && ge4 (yE d j (BRc x j)) &&
      !(decide (j ∈ H.getD (BLc x j) []) && decide (j ∈ H.getD (BRc x j) []))).length
def RX (x : DIn) : ℕ := 3 * nX x * lenX x + 1
def FtD (x : DIn) (d : OutL) : ℕ :=
  ((List.range (nX x)).map fun j =>
    ((List.range (lenX x)).map fun k => RX x * (yE d j k).1 / (yE d j k).2).sum).sum
noncomputable def testI (x : DIn) (Hs : List (List (List ℕ))) (i : ℕ) : Bool :=
  match slpF x (Hs.take (i + 1)) with
  | none => false
  | some d => decide (x.1.1 * cntD x (Hs.getD i []) d * RX x ≤ FtD x d)
noncomputable def stg (x : DIn) : Option OutL :=
  match (List.range (NX x)).find? (testI x (hsR x (NX x))) with
  | none => none
  | some i => slpF x ((hsR x (NX x)).take (i + 1))
end CoordBoundaries.Throughput.DRV
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.DRV
open Alg Smp M1 M2
theorem countP_range (p : ℕ → Bool) (n : ℕ) :
    (List.range n).countP p = (Finset.univ.filter fun k : Fin n => p k = true).card := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun k => if p k = true then 1 else 0)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_cons]
theorem filter_length_range (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = (Finset.univ.filter fun k : Fin n => p k = true).card := by
  rw [← List.countP_eq_length_filter, countP_range]
theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem getD_map_range {α : Type*} (f : ℕ → α) (n k : ℕ) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp
theorem mem_jobsF {n : ℕ} (l : List ℕ) (j : Fin n) : j ∈ jobsF n l ↔ (j : ℕ) ∈ l := by
  unfold jobsF
  simp only [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with h1
    cases h; exact ha
  · intro h; exact ⟨j, h, by simp⟩
theorem ge8_iff (e : ℕ × ℕ) : ge8 e = true ↔ (1 : ℝ) / 8 ≤ qOf e := by
  unfold ge8 qOf
  rcases Nat.eq_zero_or_pos e.2 with h | h
  · simp [h]
  · have hb : (0 : ℝ) < e.2 := by exact_mod_cast h
    simp only [Bool.and_eq_true, decide_eq_true_eq, h, true_and]
    rw [le_div_iff₀ hb]
    constructor
    · intro h'; have : (e.2 : ℝ) ≤ 8 * e.1 := by exact_mod_cast h'
      linarith
    · intro h'; have : (e.2 : ℝ) ≤ 8 * e.1 := by linarith
      exact_mod_cast this
theorem ge4_iff (e : ℕ × ℕ) : ge4 e = true ↔ (1 : ℝ) / 4 ≤ qOf e := by
  unfold ge4 qOf
  rcases Nat.eq_zero_or_pos e.2 with h | h
  · simp [h]
  · have hb : (0 : ℝ) < e.2 := by exact_mod_cast h
    simp only [Bool.and_eq_true, decide_eq_true_eq, h, true_and]
    rw [le_div_iff₀ hb]
    constructor
    · intro h'; have : (e.2 : ℝ) ≤ 4 * e.1 := by exact_mod_cast h'
      linarith
    · intro h'; have : (e.2 : ℝ) ≤ 4 * e.1 := by linarith
      exact_mod_cast this
theorem qOf_nonneg (e : ℕ × ℕ) : 0 ≤ qOf e := by unfold qOf; positivity
theorem div_floor_le (R a b : ℕ) : ((R * a / b : ℕ) : ℝ) ≤ R * qOf (a, b) := by
  unfold qOf
  rw [← mul_div_assoc]
  exact_mod_cast Nat.cast_div_le
theorem div_floor_ge (R a b : ℕ) : (R : ℝ) * qOf (a, b) - 1 ≤ ((R * a / b : ℕ) : ℝ) := by
  unfold qOf
  rcases Nat.eq_zero_or_pos b with h | h
  · simp [h]
  · have hb : (0 : ℝ) < b := by exact_mod_cast h
    have h1 := Nat.div_add_mod (R * a) b
    have h2 := Nat.mod_lt (R * a) h
    have e1 : ((R * a : ℕ) : ℝ) = b * ((R * a / b : ℕ) : ℝ) + ((R * a % b : ℕ) : ℝ) := by
      exact_mod_cast h1.symm
    have e2 : ((R * a % b : ℕ) : ℝ) < b := by exact_mod_cast h2
    have : (R : ℝ) * (a / b) = ((R * a : ℕ) : ℝ) / b := by push_cast; ring
    rw [this, div_sub_one hb.ne', div_le_iff₀ hb]
    nlinarith
section
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hpl : PartOf pl P)
  (a : ℕ × ℕ × ℕ × ℕ) (ρs : List (List ℕ))
include hpl
theorem lenX_eq : lenX (a, pl, ρs, ofInst I) = P.len := hpl.1
omit hpl in
theorem nX_eq : nX (a, pl, ρs, ofInst I) = I.n := by simp [nX, ofInst]
theorem hiK_eq (k : ℕ) (hk : k < P.len) : hiK (a, pl, ρs, ofInst I) k = P.hi ⟨k, hk⟩ := by
  unfold hiK Partition.hi
  exact hpl.2.2.1 ⟨k + 1, by omega⟩
omit hpl in
theorem job_eq (j : Fin I.n) : job (ofInst I) j = (I.p j, I.r j, I.d j) := by
  unfold job ofInst
  rw [List.getD_eq_getElem _ _ (by simp)]; simp
theorem BLc_eq (j : Fin I.n) : BLc (a, pl, ρs, ofInst I) j = P.BL j := by
  unfold BLc Partition.BL
  rw [countP_range, lenX_eq hpl]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  rw [hiK_eq hpl a ρs k k.isLt]
  simp [rJ, job_eq]
theorem BRc_eq (j : Fin I.n) : BRc (a, pl, ρs, ofInst I) j = P.BR j := by
  unfold BRc Partition.BR
  rw [countP_range, lenX_eq hpl]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  rw [hiK_eq hpl a ρs k k.isLt]
  simp [dJ, job_eq]
theorem glob_iff (j : Fin I.n) : glob (a, pl, ρs, ofInst I) j = true ↔ P.IsGlobal j := by
  unfold glob Partition.IsGlobal
  rw [BLc_eq hpl, BRc_eq hpl]; simp
theorem mem_trkD (d : OutL) (k : Fin P.len) (j : Fin I.n) :
    (j : ℕ) ∈ (trkD (a, pl, ρs, ofInst I) d).getD k [] ↔ j ∈ P.tracked (yOf (P := P) d) k := by
  unfold trkD
  rw [getD_map_range _ _ _ _ (by rw [lenX_eq hpl]; exact k.isLt)]
  simp only [List.mem_filter, List.mem_range, nX_eq, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Partition.tracked, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [glob_iff hpl, BLc_eq hpl, BRc_eq hpl, ge8_iff]
  simp only [j.isLt, true_and, decide_eq_true_eq]
  exact and_assoc
theorem famOf_trkD (d : OutL) :
    famOf (I := I) (P := P) (trkD (a, pl, ρs, ofInst I) d) = P.tracked (yOf (P := P) d) := by
  funext k; ext j
  unfold famOf
  rw [mem_jobsF, mem_trkD hpl]
theorem famOf_trk_none :
    famOf (I := I) (P := P) (trk (a, pl, ρs, ofInst I) none) = fun _ => ∅ := by
  funext k; ext j
  unfold famOf trk
  rw [mem_jobsF, lenX_eq hpl]
  simp
end
theorem hsR_length (x : DIn) (t : ℕ) : (hsR x t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [hsR, ih]
theorem hsR_take (x : DIn) {t s : ℕ} (h : t ≤ s) : (hsR x s).take t = hsR x t := by
  induction s with
  | zero => have : t = 0 := by omega
            subst this; rfl
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'; rw [List.take_of_length_le (by rw [hsR_length])]
    · rw [hsR, List.take_append_of_le_length (by rw [hsR_length]; omega), ih (by omega)]
theorem hsR_getD (x : DIn) {i s : ℕ} (h : i < s) :
    (hsR x s).getD i [] = trk x (slpF x (hsR x i)) := by
  have h1 : (hsR x s).getD i [] = (hsR x (i + 1)).getD i [] := by
    rw [← hsR_take x (show i + 1 ≤ s by omega)]
    rw [List.getD_eq_getElem _ _ (by rw [hsR_length]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_take, hsR_length]; omega)]
    simp
  rw [h1, hsR, List.getD_eq_getElem _ _ (by simp [hsR_length])]
  simp [hsR_length]
theorem hsR_mem (x : DIn) (t : ℕ) (l : List (List ℕ)) (hl : l ∈ hsR x t) :
    ∃ i < t, l = trk x (slpF x (hsR x i)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [hsR_length] at hi
  refine ⟨i, hi, ?_⟩
  rw [← hsR_getD x hi, List.getD_eq_getElem _ _ (by rw [hsR_length]; exact hi)]
theorem lastH_hsR {I : Instance} (P : Partition I.T) (x : DIn) (i : ℕ) :
    lastH P (hsR x (i + 1)) = trk x (slpF x (hsR x i)) := by
  unfold lastH; rw [hsR]; simp
end CoordBoundaries.Throughput.DRV
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.DRV
open Alg Smp M1 M2
variable {I : Instance} {P : Partition I.T}
theorem stageD_sub (K Δ q : ℕ) (ρs : List (List ℕ)) (Hs : List (Fin P.len → Finset (Fin I.n)))
    (y : Marg I P) (hy : y ∈ StageSetD P K Δ q ρs Hs) : y ∈ P.StageSet K Δ q Hs := by
  obtain ⟨h1, ⟨x, hx, -⟩, h3⟩ := hy
  refine ⟨h1, ⟨x, hx⟩, fun H hH => ?_⟩
  obtain ⟨x', hx', -, π, hπ⟩ := h3 H hH
  exact ⟨x', hx', π, hπ⟩
theorem stageD_mono (K Δ q : ℕ) (ρs : List (List ℕ)) (Hs Hs' : List (Fin P.len → Finset (Fin I.n)))
    (h : ∀ H ∈ Hs, H ∈ Hs') : StageSetD P K Δ q ρs Hs' ⊆ StageSetD P K Δ q ρs Hs := by
  intro y ⟨h1, h2, h3⟩
  exact ⟨h1, h2, fun H hH => h3 H (h H hH)⟩
theorem suppD_mid (ρs : List (List ℕ)) (xa xb : Fin P.len → Finset (Fin I.n) → ℝ)
    (ha : SuppD ρs xa) (hb : SuppD ρs xb) : SuppD (P := P) ρs (fun k C => (xa k C + xb k C) / 2) := by
  intro k C hC
  show (xa k C + xb k C) / 2 = 0
  rw [ha k C hC, hb k C hC]; norm_num
theorem stageD_mid (K Δ q : ℕ) (ρs : List (List ℕ)) (Hs) (a b : Marg I P)
    (ha : a ∈ StageSetD P K Δ q ρs Hs) (hb : b ∈ StageSetD P K Δ q ρs Hs) :
    L41.mid P a b ∈ StageSetD P K Δ q ρs Hs := by
  have hm := L41.stage_mid P K Δ q Hs a b (stageD_sub K Δ q ρs Hs a ha) (stageD_sub K Δ q ρs Hs b hb)
  obtain ⟨-, ⟨xa, hxa, sa⟩, ah⟩ := ha
  obtain ⟨-, ⟨xb, hxb, sb⟩, bh⟩ := hb
  refine ⟨hm.1, ⟨_, L41.copy_mid P K a b xa xb hxa hxb, suppD_mid ρs xa xb sa sb⟩, fun H hH => ?_⟩
  obtain ⟨xa', hxa', sa', πa, hπa⟩ := ah H hH
  obtain ⟨xb', hxb', sb', πb, hπb⟩ := bh H hH
  refine ⟨_, L41.copy_mid P K a b xa' xb' hxa' hxb', suppD_mid ρs xa' xb' sa' sb', _,
    L41.consistent_mid P hπa hπb ?_⟩
  intro B A
  simp only [Partition.stateMassOf, ← Finset.sum_div, Finset.sum_add_distrib]
theorem yO_memD (hI : I.Valid) (q Δ K : ℕ) (ρs : List (List ℕ)) (O : Sched I)
    (hO : P.Certifies q Δ K O) (hcol : ∀ k, Colorful ρs (cfgO P O k)) (Hs) :
    L41.yO P O ∈ StageSetD P K Δ q ρs Hs := by
  have hm := L41.yO_mem P hI q Δ K O hO Hs
  have hcp := L41.copy_O P hI q Δ K O hO
  have hs : SuppD (P := P) ρs (L41.xO P O) := by
    intro k C hC
    unfold L41.xO
    rw [if_neg]
    rintro rfl
    exact hC (hcol k)
  exact ⟨hm.1, ⟨_, hcp, hs⟩, fun H _ => ⟨_, hcp, hs, _, L41.consistent_O P hI q Δ K O hO H⟩⟩
theorem sum_y_le (K : ℕ) (y : Marg I P) (x : Fin P.len → Finset (Fin I.n) → ℝ)
    (hx : P.IsCopy K y x) (k : Fin P.len) : ∑ j, y j k ≤ K := by
  obtain ⟨h0, -, h1, hy⟩ := hx
  have e : ∑ j, y j k = ∑ C ∈ P.configs K k, x k C * C.card := by
    simp_rw [← hy, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [e]
  calc ∑ C ∈ P.configs K k, x k C * C.card ≤ ∑ C ∈ P.configs K k, x k C * K := by
        refine Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left ?_ (h0 k C)
        have := (Finset.mem_filter.mp hC).2.1
        exact_mod_cast this
    _ = K := by rw [← Finset.sum_mul, h1, one_mul]
theorem tracked_card_le (K : ℕ) (y : Marg I P) (x : Fin P.len → Finset (Fin I.n) → ℝ)
    (hx : P.IsCopy K y x) (k : Fin P.len) : (P.tracked y k).card ≤ 8 * K := by
  have h01 := L41.copy_01 P K y x hx
  have h1 : ((P.tracked y k).card : ℝ) / 8 ≤ ∑ j ∈ P.tracked y k, y j k := by
    have := Finset.card_nsmul_le_sum (P.tracked y k) (fun j => y j k) ((1 : ℝ) / 8)
      (fun j hj => (Finset.mem_filter.mp hj).2.2.2)
    rw [nsmul_eq_mul] at this; linarith
  have h2 : ∑ j ∈ P.tracked y k, y j k ≤ ∑ j, y j k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (h01 j k).1)
  have h3 := sum_y_le K y x hx k
  have : ((P.tracked y k).card : ℝ) ≤ 8 * K := by linarith
  exact_mod_cast this
theorem floor_M (q n : ℕ) (hq : 100 ≤ q) :
    ⌊(4 * n : ℝ) / (eta q * gammaP q)⌋₊ = 400 * q ^ 2 * n := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have : (4 * n : ℝ) / (eta q * gammaP q) = ((400 * q ^ 2 * n : ℕ) : ℝ) := by
    unfold gammaP eta; push_cast; field_simp; ring
  rw [this, Nat.floor_natCast]
end CoordBoundaries.Throughput.DRV
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.DRV
open Alg Smp M1 M2
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hpl : PartOf pl P)
  (a : ℕ × ℕ × ℕ × ℕ) (ρs : List (List ℕ))
include hpl
theorem FtD_eq (d : OutL) : (FtD (a, pl, ρs, ofInst I) d : ℝ) =
    ∑ j : Fin I.n, ∑ k : Fin P.len,
      ((RX (a, pl, ρs, ofInst I) * (yE d j k).1 / (yE d j k).2 : ℕ) : ℝ) := by
  unfold FtD
  simp only [sum_map_range]
  rw [nX_eq, lenX_eq hpl]
  push_cast; rfl
theorem FtD_le (d : OutL) :
    (FtD (a, pl, ρs, ofInst I) d : ℝ) ≤ RX (a, pl, ρs, ofInst I) * P.margF (yOf (P := P) d) := by
  rw [FtD_eq hpl, Partition.margF, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => div_floor_le _ _ _
theorem FtD_ge (d : OutL) :
    (RX (a, pl, ρs, ofInst I) : ℝ) * P.margF (yOf (P := P) d) - I.n * P.len ≤
      (FtD (a, pl, ρs, ofInst I) d : ℝ) := by
  rw [FtD_eq hpl, Partition.margF, Finset.mul_sum]
  have : ∀ j : Fin I.n, (RX (a, pl, ρs, ofInst I) : ℝ) * ∑ k, yOf (P := P) d j k - P.len ≤
      ∑ k : Fin P.len, ((RX (a, pl, ρs, ofInst I) * (yE d j k).1 / (yE d j k).2 : ℕ) : ℝ) := by
    intro j
    rw [Finset.mul_sum]
    have h := Finset.sum_le_sum fun (k : Fin P.len) (_ : k ∈ Finset.univ) =>
      div_floor_ge (RX (a, pl, ρs, ofInst I)) (yE d j k).1 (yE d j k).2
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    exact h
  have h2 := Finset.sum_le_sum fun (j : Fin I.n) (_ : j ∈ Finset.univ) => this j
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  exact h2
omit hpl in
theorem cntD_card (H : List (List ℕ)) (d : OutL) :
    cntD (a, pl, ρs, ofInst I) H d = (Finset.univ.filter fun j : Fin I.n =>
      (glob (a, pl, ρs, ofInst I) j && decide (BLc (a, pl, ρs, ofInst I) j < lenX (a, pl, ρs, ofInst I)) &&
        decide (BRc (a, pl, ρs, ofInst I) j < lenX (a, pl, ρs, ofInst I)) &&
        ge4 (yE d j (BLc (a, pl, ρs, ofInst I) j)) && ge4 (yE d j (BRc (a, pl, ρs, ofInst I) j)) &&
        !(decide ((j : ℕ) ∈ H.getD (BLc (a, pl, ρs, ofInst I) j) []) &&
          decide ((j : ℕ) ∈ H.getD (BRc (a, pl, ρs, ofInst I) j) []))) = true).card := by
  unfold cntD
  rw [filter_length_range]
  rw [nX_eq]
theorem cnt_le_sqDist (d0 d1 : OutL) :
    (cntD (a, pl, ρs, ofInst I) (trkD (a, pl, ρs, ofInst I) d0) d1 : ℝ) / 64 ≤
      P.sqDist (yOf (P := P) d0) (yOf (P := P) d1) := by
  rw [cntD_card]
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div, Partition.sqDist]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hj
    obtain ⟨⟨⟨⟨⟨hg, hL⟩, hR⟩, h4L⟩, h4R⟩, hmem⟩ := hj
    rw [lenX_eq hpl] at hL hR
    have key : ∀ (kk : Fin P.len), (kk : ℕ) = BLc (a, pl, ρs, ofInst I) j ∨
        (kk : ℕ) = BRc (a, pl, ρs, ofInst I) j →
        (j : ℕ) ∉ (trkD (a, pl, ρs, ofInst I) d0).getD kk [] → ge4 (yE d1 j kk) = true →
        (1 : ℝ) / 64 ≤ ∑ k, (yOf (P := P) d1 j k - yOf (P := P) d0 j k) ^ 2 := by
      intro kk hkk hn h4
      rw [mem_trkD hpl] at hn
      have h1 : (1 : ℝ) / 4 ≤ yOf (P := P) d1 j kk := (ge4_iff _).1 h4
      have h0 : yOf (P := P) d0 j kk < 1 / 8 := by
        by_contra hc
        push Not at hc
        apply hn
        simp only [Partition.tracked, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(glob_iff hpl a ρs j).1 hg, ?_, hc⟩
        rw [← BLc_eq hpl a ρs, ← BRc_eq hpl a ρs]; exact hkk
      have hsq : (1 : ℝ) / 64 ≤ (yOf (P := P) d1 j kk - yOf (P := P) d0 j kk) ^ 2 := by nlinarith
      exact hsq.trans (Finset.single_le_sum (f := fun k => (yOf (P := P) d1 j k - yOf (P := P) d0 j k) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ kk))
    push_cast
    rcases hmem with h | h
    · exact key ⟨_, hL⟩ (Or.inl rfl) h h4L
    · exact key ⟨_, hR⟩ (Or.inr rfl) h h4R
  · push_cast; rw [zero_div]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
theorem cnt_eq_Jmiss {K : ℕ} (d : OutL) (hcp : P.IsCopy K (yOf d) (xOf d)) (s : ConfigSol I P K)
    (hsx : s.x = xOf d) :
    ((s.JmissOf (HOf (P := P) d)).card : ℕ) = cntD (a, pl, ρs, ofInst I) d.2.1 d := by
  have hy : ∀ j k, s.y j k = yOf (P := P) d j k := by
    intro j k; unfold ConfigSol.y; rw [hsx]; exact hcp.2.2.2 j k
  rw [cntD_card, ConfigSol.JmissOf]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [BLc_eq hpl, BRc_eq hpl, lenX_eq hpl]
  have ha : ∀ t : ℕ, (1 / 4 ≤ s.yN j t) ↔ ∃ h : t < P.len, ge4 (yE d j t) = true := by
    intro t
    unfold ConfigSol.yN
    split_ifs with h
    · rw [hy, ge4_iff]; exact ⟨fun h' => ⟨h, h'⟩, fun ⟨_, h'⟩ => h'⟩
    · constructor
      · intro h'; norm_num at h'
      · rintro ⟨h', _⟩; exact absurd h' h
  have ht : ∀ t : ℕ, (ht : t < P.len) →
      (j ∈ trackedAt (HOf (P := P) d) t ↔ (j : ℕ) ∈ d.2.1.getD t []) := by
    intro t ht
    unfold trackedAt; rw [dif_pos ht]; unfold HOf famOf; rw [mem_jobsF]
  unfold ConfigSol.IsGood ConfigSol.a ConfigSol.b
  rw [ha, ha]
  by_cases hL : P.BL j < P.len
  · by_cases hR : P.BR j < P.len
    · rw [ht _ hL, ht _ hR, ← glob_iff hpl a ρs j]
      simp only [hL, hR, exists_true_left, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, true_and, and_true]
      tauto
    · simp [hR]
  · simp [hL]
end CoordBoundaries.Throughput.DRV
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.DRV
open Alg Smp M1 M2
theorem trk_valid {I : Instance} {P : Partition I.T} {pl : PartL} (hpl : PartOf pl P)
    (a : ℕ × ℕ × ℕ × ℕ) (ρs : List (List ℕ)) (K : ℕ) (od : Option OutL)
    (hod : ∀ d, od = some d → P.IsCopy K (yOf d) (xOf d)) :
    (trk (a, pl, ρs, ofInst I) od).length = P.len ∧ ∀ h ∈ trk (a, pl, ρs, ofInst I) od,
      h.Nodup ∧ h.length ≤ 8 * K ∧ ∀ j ∈ h, j < I.n := by
  cases od with
  | none =>
    refine ⟨by simp [trk, lenX_eq hpl], fun h hh => ?_⟩
    simp only [trk, List.mem_replicate] at hh
    rw [hh.2]; simp
  | some d =>
    have hcp := hod d rfl
    refine ⟨by simp [trk, trkD, lenX_eq hpl], fun h hh => ?_⟩
    simp only [trk, trkD, List.mem_map, List.mem_range] at hh
    obtain ⟨k, hk, rfl⟩ := hh
    rw [lenX_eq hpl] at hk
    refine ⟨List.nodup_range.filter _, ?_, fun j hj => ?_⟩
    · rw [filter_length_range, nX_eq]
      refine le_trans (le_of_eq ?_) (tracked_card_le K (yOf (P := P) d) (xOf d) hcp ⟨k, hk⟩)
      congr 1; ext j
      rw [← mem_trkD hpl a ρs d ⟨k, hk⟩ j]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold trkD
      rw [getD_map_range _ _ _ _ (by rw [lenX_eq hpl]; exact hk)]
      simp [List.mem_filter, nX_eq]
    · have := (List.mem_filter.mp hj).1
      rw [List.mem_range, nX_eq] at this; exact this
set_option maxHeartbeats 1000000 in
theorem stg_spec : ∀ q : ℕ, 100 ≤ q → ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL)
      (K Δ : ℕ) (ρs : List (List ℕ)), PartOf pl P → 1 ≤ K → K ≤ c * (Nat.log 2 I.T + 1) → 1 ≤ Δ →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      (∀ d, stg ((q, Δ, K, fuel), pl, ρs, ofInst I) = some d →
        BlkOK I P K d ∧ P.IsCopy K (yOf d) (xOf d) ∧ P.BaseOK K Δ q (yOf d) ∧
        szOut d ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ∧
        ∀ s : ConfigSol I P K, s.x = xOf d →
          s.ProjConsistent (HOf d) (piOf d) ∧ ((s.JmissOf (HOf d)).card : ℝ) ≤ eta q * s.F ∧
          s.DenseBlocks Δ q ∧ s.DenseSuper q ∧ s.F = P.margF (yOf d)) ∧
      ((∃ O : Sched I, P.Certifies q Δ K O ∧ ∀ k, Colorful ρs (cfgO P O k)) →
        ∃ d, stg ((q, Δ, K, fuel), pl, ρs, ofInst I) = some d ∧
          (1 - 3 * eta q) * (OPT I : ℝ) ≤ P.margF (yOf d)) := by
  intro q hq c
  obtain ⟨e5, h5⟩ := (Classical.choose_spec exists_stageLP).2 q hq c
  refine ⟨e5 + (400 * q ^ 2 + 1), ?_⟩
  intro I hI P pl K Δ ρs hpl hK1 hKc hΔ hρ fuel hfuel
  set a : ℕ × ℕ × ℕ × ℕ := (q, Δ, K, fuel) with ha
  set x : DIn := (a, pl, ρs, ofInst I) with hx
  set B := (ρs.length + 1) * (I.n + 2) * (I.T + 2) with hBdef
  have hB2 : I.n + 2 ≤ B := by
    rw [hBdef]
    have h1 : I.n + 2 ≤ (ρs.length + 1) * (I.n + 2) := Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  have hB1 : 1 ≤ B := by omega
  have hBe5 : B ^ e5 ≤ fuel :=
    le_trans (Nat.pow_le_pow_right hB1 (by omega)) hfuel
  have hBQ : ∀ Q : ℕ, Q * I.n + 2 ≤ B ^ (Q + 1) := by
    intro Q
    have h1 : Q < 2 ^ Q := Nat.lt_two_pow_self
    have h2 : 2 ^ Q ≤ B ^ Q := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ]
    have h3 : (Q + 1) * (I.n + 2) ≤ B ^ Q * B := Nat.mul_le_mul (by omega) hB2
    nlinarith
  have hBe1 : 400 * q ^ 2 * I.n + 2 ≤ B ^ (400 * q ^ 2 + 1) := hBQ _
  have hNf : 400 * q ^ 2 * I.n + 2 ≤ fuel := by
    refine le_trans hBe1 (le_trans (Nat.pow_le_pow_right hB1 (by omega)) hfuel)
  have hN : NX x = 400 * q ^ 2 * I.n + 2 := by
    simp only [NX, hx, ha, nX_eq]; exact min_eq_right hNf
  have hvalid : ∀ t, t ≤ NX x → ∀ l ∈ hsR x t, l.length = P.len ∧
      ∀ h ∈ l, h.Nodup ∧ h.length ≤ 8 * K ∧ ∀ j ∈ h, j < I.n := by
    intro t
    induction t with
    | zero => intro _ l hl; simp [hsR] at hl
    | succ t ih =>
      intro ht l hl
      rw [hsR, List.mem_append] at hl
      rcases hl with hl | hl
      · exact ih (by omega) l hl
      · rw [List.mem_singleton] at hl
        subst hl
        refine trk_valid hpl a ρs K _ fun d hd => ?_
        have := h5 I hI P pl K Δ ρs (hsR x t) hpl hK1 hKc hΔ hρ (by rw [hsR_length]; omega)
          (ih (by omega)) fuel hBe5
        exact (this.1 d hd).2.2.2.2.1
  have P5 : ∀ t, t ≤ NX x → _ := fun t ht =>
    h5 I hI P pl K Δ ρs (hsR x t) hpl hK1 hKc hΔ hρ (by rw [hsR_length]; omega)
      (hvalid t ht) fuel hBe5
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hRdef : (RX x : ℝ) = 3 * I.n * P.len + 1 := by
    simp only [RX, hx, nX_eq, lenX_eq hpl]; push_cast; ring
  refine ⟨fun d hd => ?_, fun hex => ?_⟩
  · 
    unfold stg at hd
    cases hfind : (List.range (NX x)).find? (testI x (hsR x (NX x))) with
    | none => rw [hfind] at hd; cases hd
    | some i =>
      rw [hfind] at hd
      simp only at hd
      have hi : i < NX x := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
      have htest := List.find?_some hfind
      rw [hsR_take x (by omega : i + 1 ≤ NX x)] at hd
      unfold testI at htest
      rw [hsR_take x (by omega : i + 1 ≤ NX x), hd] at htest
      simp only [decide_eq_true_eq] at htest
      rw [hsR_getD x hi] at htest
      obtain ⟨hblk, hH, hmem, -, hcp, -, hcons, hsz⟩ := (P5 (i + 1) (by omega)).1 d hd
      rw [lastH_hsR] at hH
      rw [← hH] at htest
      refine ⟨hblk, hcp, hmem.1, le_trans hsz (Nat.pow_le_pow_right hB1 (by omega)), fun s hsx => ?_⟩
      have hy : ∀ j k, s.y j k = yOf (P := P) d j k := by
        intro j k; unfold ConfigSol.y; rw [hsx]; exact hcp.2.2.2 j k
      have hF : s.F = P.margF (yOf d) := by
        unfold ConfigSol.F ConfigSol.yj Partition.margF; simp only [hy]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, hF⟩
      · intro Bk j hj
        unfold HOf at hj
        rw [hH] at hj
        cases hod : slpF x (hsR x i) with
        | none => rw [hod, famOf_trk_none hpl] at hj; simp at hj
        | some d0 =>
          rw [hod] at hj
          simp only [trk] at hj
          rw [famOf_trkD hpl] at hj
          simp only [Partition.tracked, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨hj.1, hj.2.1⟩
      · have : s.stateMass (HOf d) = P.stateMassOf K (xOf d) (HOf d) := by
          funext Bk A; unfold ConfigSol.stateMass Partition.stateMassOf; rw [hsx]
        rw [this]; exact hcons
      · rw [cnt_eq_Jmiss hpl a ρs d hcp s hsx, hF]
        have h1 : ((q * cntD x d.2.1 d * RX x : ℕ) : ℝ) ≤ (FtD x d : ℝ) := by exact_mod_cast htest
        have h2 := FtD_le hpl a ρs d
        push_cast at h1
        have hR0 : (0 : ℝ) < RX x := by rw [hRdef]; positivity
        have h3 : (q : ℝ) * cntD x d.2.1 d ≤ P.margF (yOf d) := by
          have : ((q : ℝ) * cntD x d.2.1 d) * RX x ≤ P.margF (yOf d) * RX x := by
            rw [mul_comm (P.margF _)]; linarith
          exact le_of_mul_le_mul_right this hR0
        unfold eta
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hq0]
        linarith
      · unfold ConfigSol.DenseBlocks; rw [hF]; exact hmem.1.2.1
      · unfold ConfigSol.DenseSuper; rw [hF]; exact hmem.1.2.2
  · 
    obtain ⟨O, hO, hcol⟩ := hex
    set Qs : ℕ → Set (Marg I P) := fun t => StageSetD P K Δ q ρs ((hsR x t).map famOf) with hQs
    have hyO : ∀ t, L41.yO P O ∈ Qs t := fun t => yO_memD hI q Δ K ρs O hO hcol _
    let dd : ℕ → OutL := fun t => (slpF x (hsR x t)).getD ([], [], [], [])
    have hdd : ∀ t, t ≤ NX x → slpF x (hsR x t) = some (dd t) := by
      intro t ht
      obtain ⟨d, hd⟩ := (P5 t ht).2 ⟨_, hyO t⟩
      have hd : slpF x (hsR x t) = some d := hd
      show slpF x (hsR x t) = some ((slpF x (hsR x t)).getD _)
      rw [hd]; rfl
    let y : ℕ → Marg I P := fun t => yOf (P := P) (dd t)
    have hrun : ∀ t ≤ NX x, y t ∈ Qs t ∧ ∀ y' ∈ Qs t, P.PhiHat q y' ≤ P.PhiHat q (y t) := by
      intro t ht
      obtain ⟨-, -, hm, hmax, -⟩ := (P5 t ht).1 (dd t) (hdd t ht)
      exact ⟨hm, hmax⟩
    have hmono : ∀ t, Qs (t + 1) ⊆ Qs t := by
      intro t
      refine stageD_mono K Δ q ρs _ _ fun H hH => ?_
      rw [hsR, List.map_append, List.mem_append]; exact Or.inl hH
    have hconv : ∀ t a b, a ∈ Qs t → b ∈ Qs t → L41.mid P a b ∈ Qs t :=
      fun t a b ha hb => stageD_mid K Δ q ρs _ a b ha hb
    have h01 : ∀ t y, y ∈ Qs t → ∀ j k, 0 ≤ y j k ∧ y j k ≤ 1 :=
      fun t y hy => L41.stage_01 P K Δ q _ y (stageD_sub K Δ q ρs _ y hy)
    have hFn : ∀ t y, y ∈ Qs t → P.margF y ≤ I.n :=
      fun t y hy => L41.stage_Fn P K Δ q _ y (stageD_sub K Δ q ρs _ y hy)
    have hF1 : ∀ t y, y ∈ Qs t → 1 ≤ P.margF y ∨ y = 0 :=
      fun t y hy => L41.stage_F1 P K Δ q hq _ y (stageD_sub K Δ q ρs _ y hy)
    have hM := floor_M q I.n hq
    obtain ⟨i0, hi0, hstop⟩ := L41.stop_abstract P q hq Qs hmono hconv h01 hFn hF1 y
      (fun t ht => hrun t (by rw [hM] at ht; omega))
    rw [hM] at hi0
    have htest0 : testI x (hsR x (NX x)) i0 = true := by
      unfold testI
      rw [hsR_take x (by omega : i0 + 1 ≤ NX x), hdd (i0 + 1) (by omega)]
      simp only [decide_eq_true_eq]
      rw [hsR_getD x (by omega : i0 < NX x), hdd i0 (by omega)]
      simp only [trk]
      have hA := cnt_le_sqDist hpl a ρs (dd i0) (dd (i0 + 1))
      have hBd := FtD_ge hpl a ρs (dd (i0 + 1))
      set cn := cntD (a, pl, ρs, ofInst I) (trkD (a, pl, ρs, ofInst I) (dd i0)) (dd (i0 + 1))
      set F := P.margF (yOf (P := P) (dd (i0 + 1)))
      have hstop' : P.sqDist (yOf (P := P) (dd i0)) (yOf (P := P) (dd (i0 + 1))) ≤ gammaP q * F := hstop
      rcases Nat.eq_zero_or_pos cn with h0 | hpos
      · rw [h0]; simp
      · have hc1 : (1 : ℝ) ≤ cn := by exact_mod_cast hpos
        have hg : gammaP q = 1 / (100 * q) := by unfold gammaP eta; field_simp
        have hkey : 100 * (q : ℝ) * cn ≤ 64 * F := by
          have := hA.trans hstop'
          rw [hg] at this
          rw [div_le_iff₀ (by norm_num : (0:ℝ) < 64)] at this
          have h' : 1 / (100 * (q : ℝ)) * F * 64 = 64 * F / (100 * q) := by ring
          rw [h', le_div_iff₀ (by positivity)] at this
          linarith
        have hq100 : (100 : ℝ) ≤ q := by exact_mod_cast hq
        have hF1' : 1 ≤ F := by nlinarith
        have hnl : (0 : ℝ) ≤ I.n * P.len := by positivity
        have hR0 : (0 : ℝ) ≤ RX x := by positivity
        suffices h : ((q * cn * RX x : ℕ) : ℝ) ≤ (FtD x (dd (i0 + 1)) : ℝ) by exact_mod_cast h
        push_cast
        have e1 : (q : ℝ) * cn * RX x ≤ 64 / 100 * F * RX x := by
          have := mul_le_mul_of_nonneg_right hkey hR0
          nlinarith
        have e2 : (I.n : ℝ) * P.len ≤ 36 / 100 * F * RX x := by
          rw [hRdef]; nlinarith
        linarith
    obtain ⟨i1, hfind⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (xs := List.range (NX x)) (p := testI x (hsR x (NX x)))).mpr
        ⟨i0, List.mem_range.2 (by omega), htest0⟩)
    have hi1 : i1 < NX x := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    refine ⟨dd (i1 + 1), ?_, ?_⟩
    · unfold stg; rw [hfind]; simp only
      rw [hsR_take x (by omega : i1 + 1 ≤ NX x), hdd (i1 + 1) (by omega)]
    · have hc : (1 - 2 * eta q) * (OPT I : ℝ) ≤ P.margF (L41.yO P O) := by
        rw [L41.margF_yO P hI q Δ K O hO]; exact hO.2.2.1
      have hlow := L41.lower_abstract P q hq Qs (L41.yO P O) hyO (L41.yO_01 P O) _ hc y (NX x)
        hrun (i1 + 1) (by omega)
      have he0 := L41.eta_pos q hq
      have he1 := L41.eta_le q hq
      have hOPT : (0 : ℝ) ≤ OPT I := Nat.cast_nonneg _
      have : (1 - 3 * eta q) * (OPT I : ℝ) ≤ (1 - eta q) * ((1 - 2 * eta q) * OPT I) := by
        nlinarith [sq_nonneg (eta q), mul_nonneg (sq_nonneg (eta q)) hOPT]
      exact this.trans hlow
end CoordBoundaries.Throughput.DRV
end
section
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.DRV
open Alg Smp M1 M2
local notation "CT" => ComputableTidilyInPolyTime
abbrev encDIn : DIn ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat encUnary))) (encPair encPL (encPair encRho encL))
abbrev encT3 : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
abbrev encQ : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
abbrev encHs : List (List (List ℕ)) ↪ List Bool := encList (encList (encList encNat))
abbrev encXU : DIn × ℕ ↪ List Bool := encPair encDIn encUnary
theorem lenX_pt : CT lenX encDIn encUnary := by
  unfold lenX
  have h : CT (fun x : DIn => x.2.1.2) encDIn (encList encNat) := by fun_prop
  exact (length_list encNat).comp h
theorem nX_pt : CT nX encDIn encUnary := by
  unfold nX
  have h : CT (fun x : DIn => x.2.2.2.2) encDIn (encList encT3) := by fun_prop
  exact (length_list encT3).comp h
theorem job_pt : CT (fun p : DIn × ℕ => job p.1.2.2.2 p.2) encXU encT3 := by
  unfold job
  have h1 : CT (fun p : DIn × ℕ => p.1.2.2.2.2) encXU (encList encT3) := by fun_prop
  have h2 : CT (fun p : DIn × ℕ => p.2) encXU encUnary := by fun_prop
  have h3 := (listGetD (encA := encT3) (0, 0, 0)).comp (h1.prod h2)
  exact h3
theorem rJ_pt : CT (fun p : DIn × ℕ => rJ p.1 p.2) encXU encNat := by
  unfold rJ
  have h := job_pt
  fun_prop
theorem dJ_pt : CT (fun p : DIn × ℕ => dJ p.1 p.2) encXU encNat := by
  unfold dJ
  have h := job_pt
  fun_prop
theorem hiK_pt : CT (fun p : DIn × ℕ => hiK p.1 p.2) encXU encNat := by
  unfold hiK
  have h1 : CT (fun p : DIn × ℕ => p.1.2.1.1) encXU (encList encNat) := by fun_prop
  have h2 : CT (fun p : DIn × ℕ => p.2 + 1) encXU encUnary :=
    unary_add.comp ((by fun_prop : CT (fun p : DIn × ℕ => p.2) encXU encUnary).prod (const 1))
  exact (listGetD (encA := encNat) 0).comp (h1.prod h2)
theorem lift_xk {f : DIn × ℕ → ℕ} {enc : ℕ ↪ List Bool} (hf : CT f encXU enc) :
    CT (fun p : (DIn × ℕ) × ℕ => f (p.1.1, p.2)) (encPair encXU encUnary) enc := by
  have h : CT (fun p : (DIn × ℕ) × ℕ => (p.1.1, p.2)) (encPair encXU encUnary) encXU := by fun_prop
  exact hf.comp h
theorem lift_xj {f : DIn × ℕ → ℕ} {enc : ℕ ↪ List Bool} (hf : CT f encXU enc) :
    CT (fun p : (DIn × ℕ) × ℕ => f p.1) (encPair encXU encUnary) enc := by
  have h : CT (fun p : (DIn × ℕ) × ℕ => p.1) (encPair encXU encUnary) encXU := by fun_prop
  exact hf.comp h
theorem BLc_pt : CT (fun p : DIn × ℕ => BLc p.1 p.2) encXU encUnary := by
  unfold BLc
  have hl : CT (fun p : DIn × ℕ => List.range (lenX p.1)) encXU (encList encUnary) :=
    range.comp (lenX_pt.comp (by fun_prop))
  have ht : CT (fun p : (DIn × ℕ) × ℕ => decide (hiK p.1.1 p.2 ≤ rJ p.1.1 p.1.2))
      (encPair encXU encUnary) encBool :=
    binary_le' (lift_xk hiK_pt) (lift_xj rJ_pt)
  exact countPWithInput hl ht
theorem BRc_pt : CT (fun p : DIn × ℕ => BRc p.1 p.2) encXU encUnary := by
  unfold BRc
  have hl : CT (fun p : DIn × ℕ => List.range (lenX p.1)) encXU (encList encUnary) :=
    range.comp (lenX_pt.comp (by fun_prop))
  have ht : CT (fun p : (DIn × ℕ) × ℕ => decide (hiK p.1.1 p.2 < dJ p.1.1 p.1.2))
      (encPair encXU encUnary) encBool :=
    binary_lt' (lift_xk hiK_pt) (lift_xj dJ_pt)
  exact countPWithInput hl ht
theorem glob_pt : CT (fun p : DIn × ℕ => glob p.1 p.2) encXU encBool := by
  unfold glob
  have h := decide_eq' BLc_pt BRc_pt
  exact bool_not.comp h
theorem ge8_pt : CT ge8 encQ encBool := by
  unfold ge8
  have h0 : CT (fun _ : ℕ × ℕ => (0 : ℕ)) encQ encNat := const 0
  have h8 : CT (fun _ : ℕ × ℕ => (8 : ℕ)) encQ encNat := const 8
  have h1 : CT (fun e : ℕ × ℕ => e.1) encQ encNat := by fun_prop
  have h2 : CT (fun e : ℕ × ℕ => e.2) encQ encNat := by fun_prop
  exact bool_and' (binary_lt' h0 h2) (binary_le' h2 (binary_mul' h8 h1))
theorem ge4_pt : CT ge4 encQ encBool := by
  unfold ge4
  have h0 : CT (fun _ : ℕ × ℕ => (0 : ℕ)) encQ encNat := const 0
  have h8 : CT (fun _ : ℕ × ℕ => (4 : ℕ)) encQ encNat := const 4
  have h1 : CT (fun e : ℕ × ℕ => e.1) encQ encNat := by fun_prop
  have h2 : CT (fun e : ℕ × ℕ => e.2) encQ encNat := by fun_prop
  exact bool_and' (binary_lt' h0 h2) (binary_le' h2 (binary_mul' h8 h1))
theorem yE_pt {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL} {j k : γ → ℕ}
    (hd : CT d encIn encOut) (hj : CT j encIn encUnary) (hk : CT k encIn encUnary) :
    CT (fun c => yE (d c) (j c) (k c)) encIn encQ := by
  unfold yE
  have h1 : CT (fun c => (d c).1) encIn (encList (encList encQ)) := by
    have : CT (fun o : OutL => o.1) encOut (encList (encList encQ)) := by fun_prop
    exact this.comp hd
  have h2' := (listGetD (encA := encList encQ) []).comp (h1.prod hj)
  have h2 : CT (fun c => (d c).1.getD (j c) []) encIn (encList encQ) := h2'
  have h3 := (listGetD (encA := encQ) (0, 1)).comp (h2.prod hk)
  exact h3
end CoordBoundaries.Throughput.DRV
end
section
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.DRV
open Alg Smp M1 M2
local notation "CT" => ComputableTidilyInPolyTime
abbrev encXD : DIn × OutL ↪ List Bool := encPair encDIn encOut
abbrev encXDK : (DIn × OutL) × ℕ ↪ List Bool := encPair encXD encUnary
theorem toBin {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ} (hl : CT l encIn (encList encUnary)) :
    CT l encIn (encList encNat) := by
  have h := mapWithInput (f := fun (_ : γ) (j : ℕ) => j) hl
    (unary_to_binary.comp (snd encIn encUnary))
  simpa using h
theorem trkIn_pt : CT (fun c : (DIn × OutL) × ℕ => (List.range (nX c.1.1)).filter fun j =>
    glob c.1.1 j && (decide (c.2 = BLc c.1.1 j) || decide (c.2 = BRc c.1.1 j)) && ge8 (yE c.1.2 j c.2))
    encXDK (encList encUnary) := by
  have hl : CT (fun c : (DIn × OutL) × ℕ => List.range (nX c.1.1)) encXDK (encList encUnary) :=
    range.comp (nX_pt.comp (by fun_prop))
  have hxj : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => (c.1.1.1, c.2)) (encPair encXDK encUnary) encXU := by
    fun_prop
  have hk : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => c.1.2) (encPair encXDK encUnary) encUnary := by fun_prop
  have hj : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => c.2) (encPair encXDK encUnary) encUnary := by fun_prop
  have hd : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => c.1.1.2) (encPair encXDK encUnary) encOut := by fun_prop
  have hg := glob_pt.comp hxj
  have hbl := BLc_pt.comp hxj
  have hbr := BRc_pt.comp hxj
  have e1 := decide_eq' hk hbl
  have e2 := decide_eq' hk hbr
  have hy := yE_pt hd hj hk
  have h8 := ge8_pt.comp hy
  have ht : CT (fun c : ((DIn × OutL) × ℕ) × ℕ =>
      glob c.1.1.1 c.2 && (decide (c.1.2 = BLc c.1.1.1 c.2) || decide (c.1.2 = BRc c.1.1.1 c.2)) &&
        ge8 (yE c.1.1.2 c.2 c.1.2)) (encPair encXDK encUnary) encBool :=
    bool_and' (bool_and' hg (bool_or.comp (e1.prod e2))) h8
  exact filterWithInput hl ht
theorem trkD_pt : CT (fun p : DIn × OutL => trkD p.1 p.2) encXD (encList (encList encNat)) := by
  unfold trkD
  have hl : CT (fun p : DIn × OutL => List.range (lenX p.1)) encXD (encList encUnary) :=
    range.comp (lenX_pt.comp (by fun_prop))
  have h := mapWithInput (f := fun (p : DIn × OutL) (k : ℕ) => (List.range (nX p.1)).filter fun j =>
    glob p.1 j && (decide (k = BLc p.1 j) || decide (k = BRc p.1 j)) && ge8 (yE p.2 j k)) hl
    (toBin trkIn_pt)
  exact h
theorem trk_eq (x : DIn) (od : Option OutL) :
    trk x od = od.elim (List.replicate (lenX x) []) (fun d => trkD x d) := by
  cases od <;> rfl
abbrev encXO : DIn × Option OutL ↪ List Bool := encPair encDIn (encOption encOut)
theorem trk_pt : CT (fun p : DIn × Option OutL => trk p.1 p.2) encXO (encList (encList encNat)) := by
  simp only [trk_eq]
  have hv : CT (fun p : DIn × Option OutL => p.2) encXO (encOption encOut) := by fun_prop
  have hc : CT (fun p : DIn × Option OutL => lenX p.1) encXO encUnary := by
    have : CT (fun p : DIn × Option OutL => p.1) encXO encDIn := by fun_prop
    have h' := lenX_pt.comp this
    exact h'
  have hn : CT (fun _ : DIn × Option OutL => ([] : List ℕ)) encXO (encList encNat) := const []
  have hr' := replicate (encA := encList encNat) hc hn
  have hr : CT (fun p : DIn × Option OutL => List.replicate (lenX p.1) ([] : List ℕ)) encXO
      (encList (encList encNat)) := hr'
  have hb : CT (fun q : (DIn × Option OutL) × OutL => trkD q.1.1 q.2)
      (encPair encXO encOut) (encList (encList encNat)) := by
    have : CT (fun q : (DIn × Option OutL) × OutL => (q.1.1, q.2)) (encPair encXO encOut) encXD := by
      fun_prop
    have h' := trkD_pt.comp this
    exact h'
  have h := optionElimWithInput (body := fun (p : DIn × Option OutL) (d : OutL) => trkD p.1 d) hv hr hb
  exact h
abbrev encXH : DIn × List (List (List ℕ)) ↪ List Bool := encPair encDIn encHs
theorem slpF_pt : CT (fun p : DIn × List (List (List ℕ)) => slpF p.1 p.2) encXH (encOption encOut) := by
  unfold slpF slp
  have hS := (Classical.choose_spec exists_stageLP).1.tidy
  have h : CT (fun p : DIn × List (List (List ℕ)) => (p.1.1, p.1.2.1, p.1.2.2.1, p.2, p.1.2.2.2)) encXH
      (encPair (encPair encNat (encPair encNat (encPair encNat encUnary)))
        (encPair encPL (encPair encRho (encPair encHs encL)))) := by fun_prop
  have h2 := hS.comp h
  exact h2
end CoordBoundaries.Throughput.DRV
end
section
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.DRV
open Alg Smp M1 M2
local notation "CT" => ComputableTidilyInPolyTime
theorem hsR_foldl (x : DIn) (t : ℕ) :
    hsR x t = (List.range t).foldl (fun H _ => H ++ [trk x (slpF x H)]) [] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl
theorem encList_map_le {α : Type} (l : List α) (f g : α → List ℕ)
    (h : ∀ a ∈ l, (encList encNat (f a)).length ≤ (encList encNat (g a)).length) :
    (encList (encList encNat) (l.map f)).length ≤ (encList (encList encNat) (l.map g)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, encList_cons, List.length_append, length_frame]
    omega
def Ub (x : DIn) : List (List ℕ) := (List.range (lenX x)).map fun _ => List.range (nX x)
theorem trk_le_Ub (x : DIn) (od : Option OutL) :
    (encList (encList encNat) (trk x od)).length ≤ (encList (encList encNat) (Ub x)).length := by
  cases od with
  | none =>
    have : List.replicate (lenX x) ([] : List ℕ) = (List.range (lenX x)).map fun _ => [] := by simp
    simp only [trk]; rw [this, Ub]
    exact encList_map_le _ _ _ fun _ _ => by simp
  | some d =>
    simp only [trk, trkD, Ub]
    exact encList_map_le _ _ _ fun _ _ => length_encList_sublist encNat (List.filter_sublist)
theorem Ub_pt : CT (fun x : DIn => [Ub x]) encDIn encHs := by
  unfold Ub
  have hl : CT (fun x : DIn => List.range (lenX x)) encDIn (encList encUnary) := range.comp lenX_pt
  have hr : CT (fun p : DIn × ℕ => List.range (nX p.1)) encXU (encList encUnary) :=
    range.comp (nX_pt.comp (by fun_prop))
  have hm := mapWithInput (f := fun (x : DIn) (_ : ℕ) => List.range (nX x)) hl (toBin hr)
  have hc := cons' hm (const ([] : List (List (List ℕ))))
  exact hc
theorem NX_pt : CT NX encDIn encUnary := by
  unfold NX
  have hf : CT (fun x : DIn => x.1.2.2.2) encDIn encUnary := by fun_prop
  have hq : CT (fun x : DIn => x.1.1) encDIn encNat := by fun_prop
  have hn : CT (fun x : DIn => nX x) encDIn encNat := unary_to_binary.comp nX_pt
  have hb : CT (fun x : DIn => 400 * x.1.1 ^ 2 * nX x + 2) encDIn encNat := by
    have h400 : CT (fun _ : DIn => (400 : ℕ)) encDIn encNat := const 400
    have h2 : CT (fun _ : DIn => (2 : ℕ)) encDIn encNat := const 2
    have h2u : CT (fun _ : DIn => (2 : ℕ)) encDIn encUnary := const 2
    exact binary_add' (binary_mul' (binary_mul' h400 (binary_pow' hq h2u)) hn) h2
  exact (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.of_tidy hf)
    (ComputableInPolyTime.of_tidy hb)).tidy
theorem hsRN_pt : CT (fun x : DIn => hsR x (NX x)) encDIn encHs := by
  simp only [hsR_foldl]
  have hlist : CT (fun x : DIn => List.range (NX x)) encDIn (encList encUnary) := range.comp NX_pt
  have hinit : CT (fun _ : DIn => ([] : List (List (List ℕ)))) encDIn encHs := const []
  have hstep : CT (fun p : (DIn × List (List (List ℕ))) × ℕ => p.1.2 ++ [trk p.1.1 (slpF p.1.1 p.1.2)])
      (encPair encXH encUnary) encHs := by
    have hxh : CT (fun p : (DIn × List (List (List ℕ))) × ℕ => p.1) (encPair encXH encUnary) encXH := by
      fun_prop
    have hs := slpF_pt.comp hxh
    have hx : CT (fun p : (DIn × List (List (List ℕ))) × ℕ => p.1.1) (encPair encXH encUnary) encDIn := by
      fun_prop
    have ht := trk_pt.comp (hx.prod hs)
    have hH : CT (fun p : (DIn × List (List (List ℕ))) × ℕ => p.1.2) (encPair encXH encUnary) encHs := by
      fun_prop
    have h1 := cons' ht (const ([] : List (List (List ℕ))))
    have h2 := listAppend' hH h1
    exact h2
  have hgrow : ∀ (x : DIn) (H : List (List (List ℕ))) (v : ℕ), v ∈ List.range (NX x) →
      (encHs (H ++ [trk x (slpF x H)])).length ≤ (encHs H).length + (encHs [Ub x]).length := by
    intro x H v _
    have e : ∀ (A B : List (List (List ℕ))), (encList (encList (encList encNat)) (A ++ B)).length =
        (encList (encList (encList encNat)) A).length + (encList (encList (encList encNat)) B).length := by
      intro A B
      induction A with
      | nil => simp
      | cons a A ih => simp only [List.cons_append, encList_cons, List.length_append, ih]; omega
    rw [e]
    have := trk_le_Ub x (slpF x H)
    simp only [encList_cons, List.length_append, length_frame]
    simp only [show encList (encList (encList encNat)) [] = [] from rfl, List.length_nil]
    have hd : (encHs H).length = (encList (encList (encList encNat)) H).length := rfl
    omega
  have h := foldlWithInput_of_bounded_growth hinit ⟨hlist, hstep, inferInstance, inferInstance⟩
    ⟨Ub_pt.polyBounded_length, hgrow⟩
  exact h
end CoordBoundaries.Throughput.DRV
end
section
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.DRV
open Alg Smp M1 M2
local notation "CT" => ComputableTidilyInPolyTime
abbrev encHO : (DIn × List (List ℕ)) × OutL ↪ List Bool :=
  encPair (encPair encDIn (encList (encList encNat))) encOut
abbrev encHOJ : ((DIn × List (List ℕ)) × OutL) × ℕ ↪ List Bool := encPair encHO encUnary
theorem cntD_pt : CT (fun c : (DIn × List (List ℕ)) × OutL => cntD c.1.1 c.1.2 c.2) encHO encUnary := by
  unfold cntD
  have hl : CT (fun c : (DIn × List (List ℕ)) × OutL => List.range (nX c.1.1)) encHO (encList encUnary) :=
    range.comp (nX_pt.comp (by fun_prop))
  have hxj : CT (fun c : ((DIn × List (List ℕ)) × OutL) × ℕ => (c.1.1.1, c.2)) encHOJ encXU := by fun_prop
  have hx : CT (fun c : ((DIn × List (List ℕ)) × OutL) × ℕ => c.1.1.1) encHOJ encDIn := by fun_prop
  have hH : CT (fun c : ((DIn × List (List ℕ)) × OutL) × ℕ => c.1.1.2) encHOJ (encList (encList encNat)) := by
    fun_prop
  have hd : CT (fun c : ((DIn × List (List ℕ)) × OutL) × ℕ => c.1.2) encHOJ encOut := by fun_prop
  have hj : CT (fun c : ((DIn × List (List ℕ)) × OutL) × ℕ => c.2) encHOJ encUnary := by fun_prop
  have hjb : CT (fun c : ((DIn × List (List ℕ)) × OutL) × ℕ => c.2) encHOJ encNat := unary_to_binary.comp hj
  have hg := glob_pt.comp hxj
  have hbl := BLc_pt.comp hxj
  have hbr := BRc_pt.comp hxj
  have hlen := lenX_pt.comp hx
  have c1 := binary_lt' (unary_to_binary.comp hbl) (unary_to_binary.comp hlen)
  have c2 := binary_lt' (unary_to_binary.comp hbr) (unary_to_binary.comp hlen)
  have c3 := ge4_pt.comp (yE_pt hd hj hbl)
  have c4 := ge4_pt.comp (yE_pt hd hj hbr)
  have gL' := (listGetD (encA := encList encNat) []).comp (hH.prod hbl)
  have gR' := (listGetD (encA := encList encNat) []).comp (hH.prod hbr)
  have gL : CT (fun c : ((DIn × List (List ℕ)) × OutL) × ℕ => c.1.1.2.getD (BLc c.1.1.1 c.2) [])
    encHOJ (encList encNat) := gL'
  have gR : CT (fun c : ((DIn × List (List ℕ)) × OutL) × ℕ => c.1.1.2.getD (BRc c.1.1.1 c.2) [])
    encHOJ (encList encNat) := gR'
  have m1 := decide_mem gL hjb
  have m2 := decide_mem gR hjb
  have ht : CT (fun c : ((DIn × List (List ℕ)) × OutL) × ℕ =>
      glob c.1.1.1 c.2 && decide (BLc c.1.1.1 c.2 < lenX c.1.1.1) && decide (BRc c.1.1.1 c.2 < lenX c.1.1.1) &&
        ge4 (yE c.1.2 c.2 (BLc c.1.1.1 c.2)) && ge4 (yE c.1.2 c.2 (BRc c.1.1.1 c.2)) &&
        !(decide (c.2 ∈ c.1.1.2.getD (BLc c.1.1.1 c.2) []) && decide (c.2 ∈ c.1.1.2.getD (BRc c.1.1.1 c.2) [])))
      encHOJ encBool :=
    bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hg c1) c2) c3) c4)
      (bool_not.comp (bool_and' m1 m2))
  have hf := filterWithInput (test := fun (c : (DIn × List (List ℕ)) × OutL) (j : ℕ) =>
      glob c.1.1 j && decide (BLc c.1.1 j < lenX c.1.1) && decide (BRc c.1.1 j < lenX c.1.1) &&
        ge4 (yE c.2 j (BLc c.1.1 j)) && ge4 (yE c.2 j (BRc c.1.1 j)) &&
        !(decide (j ∈ c.1.2.getD (BLc c.1.1 j) []) && decide (j ∈ c.1.2.getD (BRc c.1.1 j) []))) hl ht
  have h := (length_list encUnary).comp hf
  exact h
theorem RX_pt {γ : Type} {encIn : γ ↪ List Bool} {x : γ → DIn} (hx : CT x encIn encDIn) :
    CT (fun c => RX (x c)) encIn encNat := by
  unfold RX
  have hn := unary_to_binary.comp (nX_pt.comp hx)
  have hl := unary_to_binary.comp (lenX_pt.comp hx)
  have h3 : CT (fun _ : γ => (3 : ℕ)) encIn encNat := const 3
  have h1 : CT (fun _ : γ => (1 : ℕ)) encIn encNat := const 1
  exact binary_add' (binary_mul' (binary_mul' h3 hn) hl) h1
theorem FtD_pt : CT (fun p : DIn × OutL => FtD p.1 p.2) encXD encNat := by
  unfold FtD
  have hl : CT (fun p : DIn × OutL => List.range (nX p.1)) encXD (encList encUnary) :=
    range.comp (nX_pt.comp (by fun_prop))
  have hin : CT (fun c : (DIn × OutL) × ℕ =>
      ((List.range (lenX c.1.1)).map fun k => RX c.1.1 * (yE c.1.2 c.2 k).1 / (yE c.1.2 c.2 k).2).sum)
      (encPair encXD encUnary) encNat := by
    have hl2 : CT (fun c : (DIn × OutL) × ℕ => List.range (lenX c.1.1)) (encPair encXD encUnary)
        (encList encUnary) := range.comp (lenX_pt.comp (by fun_prop))
    have hd : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => c.1.1.2) (encPair (encPair encXD encUnary) encUnary)
        encOut := by fun_prop
    have hj : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => c.1.2) (encPair (encPair encXD encUnary) encUnary)
        encUnary := by fun_prop
    have hk : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => c.2) (encPair (encPair encXD encUnary) encUnary)
        encUnary := by fun_prop
    have hx : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => c.1.1.1) (encPair (encPair encXD encUnary) encUnary)
        encDIn := by fun_prop
    have hy := yE_pt hd hj hk
    have ha : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => (yE c.1.1.2 c.1.2 c.2).1)
        (encPair (encPair encXD encUnary) encUnary) encNat := by
      have : CT (fun e : ℕ × ℕ => e.1) encQ encNat := by fun_prop
      have h' := this.comp hy
      exact h'
    have hb : CT (fun c : ((DIn × OutL) × ℕ) × ℕ => (yE c.1.1.2 c.1.2 c.2).2)
        (encPair (encPair encXD encUnary) encUnary) encNat := by
      have : CT (fun e : ℕ × ℕ => e.2) encQ encNat := by fun_prop
      have h' := this.comp hy
      exact h'
    have hv := binary_div' (binary_mul' (RX_pt hx) ha) hb
    have hm := mapWithInput (f := fun (c : (DIn × OutL) × ℕ) (k : ℕ) =>
      RX c.1.1 * (yE c.1.2 c.2 k).1 / (yE c.1.2 c.2 k).2) hl2 hv
    have hs := binary_sum.comp hm
    exact hs
  have hm := mapWithInput (f := fun (p : DIn × OutL) (j : ℕ) =>
    ((List.range (lenX p.1)).map fun k => RX p.1 * (yE p.2 j k).1 / (yE p.2 j k).2).sum) hl hin
  have hs := binary_sum.comp hm
  exact hs
theorem testI_eq (x : DIn) (Hs : List (List (List ℕ))) (i : ℕ) :
    testI x Hs i = (slpF x (Hs.take (i + 1))).elim false
      (fun d => decide (x.1.1 * cntD x (Hs.getD i []) d * RX x ≤ FtD x d)) := by
  unfold testI; cases slpF x (Hs.take (i + 1)) <;> rfl
theorem testI_pt : CT (fun p : DIn × ℕ => testI p.1 (hsR p.1 (NX p.1)) p.2) encXU encBool := by
  simp only [testI_eq]
  have hx : CT (fun p : DIn × ℕ => p.1) encXU encDIn := by fun_prop
  have hi : CT (fun p : DIn × ℕ => p.2) encXU encUnary := by fun_prop
  have hHs := hsRN_pt.comp hx
  have hi1 : CT (fun p : DIn × ℕ => p.2 + 1) encXU encUnary := unary_add.comp (hi.prod (const 1))
  have htk := listTakeWithInput hHs hi1
  have hs := slpF_pt.comp (hx.prod htk)
  have hf : CT (fun _ : DIn × ℕ => false) encXU encBool := const false
  have hb : CT (fun q : (DIn × ℕ) × OutL =>
      decide (q.1.1.1.1 * cntD q.1.1 ((hsR q.1.1 (NX q.1.1)).getD q.1.2 []) q.2 * RX q.1.1 ≤ FtD q.1.1 q.2))
      (encPair encXU encOut) encBool := by
    have hx' : CT (fun q : (DIn × ℕ) × OutL => q.1.1) (encPair encXU encOut) encDIn := by fun_prop
    have hi' : CT (fun q : (DIn × ℕ) × OutL => q.1.2) (encPair encXU encOut) encUnary := by fun_prop
    have hd' : CT (fun q : (DIn × ℕ) × OutL => q.2) (encPair encXU encOut) encOut := by fun_prop
    have hH' := hsRN_pt.comp hx'
    have hg' := (listGetD (encA := encList (encList encNat)) []).comp (hH'.prod hi')
    have hg : CT (fun q : (DIn × ℕ) × OutL => (hsR q.1.1 (NX q.1.1)).getD q.1.2 [])
      (encPair encXU encOut) (encList (encList encNat)) := hg'
    have hc := unary_to_binary.comp (cntD_pt.comp ((hx'.prod hg).prod hd'))
    have hq : CT (fun q : (DIn × ℕ) × OutL => q.1.1.1.1) (encPair encXU encOut) encNat := by fun_prop
    have hF := FtD_pt.comp (hx'.prod hd')
    have h := binary_le' (binary_mul' (binary_mul' hq hc) (RX_pt hx')) hF
    exact h
  have h := optionElimWithInput (body := fun (p : DIn × ℕ) (d : OutL) =>
    decide (p.1.1.1 * cntD p.1 ((hsR p.1 (NX p.1)).getD p.2 []) d * RX p.1 ≤ FtD p.1 d)) hs hf hb
  exact h
theorem stg_eq (x : DIn) : stg x = ((List.range (NX x)).find? (testI x (hsR x (NX x)))).elim none
    (fun i => slpF x ((hsR x (NX x)).take (i + 1))) := by
  unfold stg; cases (List.range (NX x)).find? (testI x (hsR x (NX x))) <;> rfl
theorem stg_pt : CT stg encDIn (encOption encOut) := by
  have e : stg = fun x => ((List.range (NX x)).find? (testI x (hsR x (NX x)))).elim none
      (fun i => slpF x ((hsR x (NX x)).take (i + 1))) := funext stg_eq
  rw [e]
  have hl : CT (fun x : DIn => List.range (NX x)) encDIn (encList encUnary) := range.comp NX_pt
  have hfd := findWithInput (test := fun (x : DIn) (i : ℕ) => testI x (hsR x (NX x)) i) hl testI_pt
  have hn : CT (fun _ : DIn => (none : Option OutL)) encDIn (encOption encOut) := const none
  have hb : CT (fun p : DIn × ℕ => slpF p.1 ((hsR p.1 (NX p.1)).take (p.2 + 1))) encXU (encOption encOut) := by
    have hx : CT (fun p : DIn × ℕ => p.1) encXU encDIn := by fun_prop
    have hi : CT (fun p : DIn × ℕ => p.2) encXU encUnary := by fun_prop
    have hHs := hsRN_pt.comp hx
    have hi1 : CT (fun p : DIn × ℕ => p.2 + 1) encXU encUnary := unary_add.comp (hi.prod (const 1))
    have htk := listTakeWithInput hHs hi1
    have hs := slpF_pt.comp (hx.prod htk)
    exact hs
  have h := optionElimWithInput (body := fun (x : DIn) (i : ℕ) => slpF x ((hsR x (NX x)).take (i + 1)))
    hfd hn hb
  exact h
end CoordBoundaries.Throughput.DRV
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_stage' : ∃ stg : (ℕ × ℕ × ℕ × ℕ) × PartL × List (List ℕ) × LInst → Option OutL,
    ComputableInPolyTime stg
      (encPair (encPair encNat (encPair encNat (encPair encNat encUnary))) (encPair encPL (encPair encRho encL)))
      (encOption encOut) ∧
    ∀ q : ℕ, 100 ≤ q → ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL)
      (K Δ : ℕ) (ρs : List (List ℕ)), PartOf pl P → 1 ≤ K → K ≤ c * (Nat.log 2 I.T + 1) → 1 ≤ Δ →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      (∀ d, stg ((q, Δ, K, fuel), pl, ρs, ofInst I) = some d →
        BlkOK I P K d ∧ P.IsCopy K (yOf d) (xOf d) ∧ P.BaseOK K Δ q (yOf d) ∧
        szOut d ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ∧
        ∀ s : ConfigSol I P K, s.x = xOf d →
          s.ProjConsistent (HOf d) (piOf d) ∧ ((s.JmissOf (HOf d)).card : ℝ) ≤ eta q * s.F ∧
          s.DenseBlocks Δ q ∧ s.DenseSuper q ∧ s.F = P.margF (yOf d)) ∧
      ((∃ O : Sched I, P.Certifies q Δ K O ∧ ∀ k, Colorful ρs (cfgO P O k)) →
        ∃ d, stg ((q, Δ, K, fuel), pl, ρs, ofInst I) = some d ∧
          (1 - 3 * eta q) * (OPT I : ℝ) ≤ P.margF (yOf d)) :=
  ⟨DRV.stg, ComputableInPolyTime.of_tidy DRV.stg_pt, DRV.stg_spec⟩
end CoordBoundaries.Throughput.M2
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_stage : ∃ stg : (ℕ × ℕ × ℕ × ℕ) × PartL × List (List ℕ) × LInst → Option OutL,
    ComputableInPolyTime stg
      (encPair (encPair encNat (encPair encNat (encPair encNat encUnary))) (encPair encPL (encPair encRho encL)))
      (encOption encOut) ∧
    ∀ q : ℕ, 100 ≤ q → ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL)
      (K Δ : ℕ) (ρs : List (List ℕ)), PartOf pl P → 1 ≤ K → K ≤ c * (Nat.log 2 I.T + 1) → 1 ≤ Δ →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      (∀ d, stg ((q, Δ, K, fuel), pl, ρs, ofInst I) = some d →
        BlkOK I P K d ∧ P.IsCopy K (yOf d) (xOf d) ∧ P.BaseOK K Δ q (yOf d) ∧
        szOut d ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ∧
        ∀ s : ConfigSol I P K, s.x = xOf d →
          s.ProjConsistent (HOf d) (piOf d) ∧ ((s.JmissOf (HOf d)).card : ℝ) ≤ eta q * s.F ∧
          s.DenseBlocks Δ q ∧ s.DenseSuper q ∧ s.F = P.margF (yOf d)) ∧
      ((∃ O : Sched I, P.Certifies q Δ K O ∧ ∀ k, Colorful ρs (cfgO P O k)) →
        ∃ d, stg ((q, Δ, K, fuel), pl, ρs, ofInst I) = some d ∧
          (1 - 3 * eta q) * (OPT I : ℝ) ≤ P.margF (yOf d)) := by
  first
  | exact @CoordBoundaries.Throughput.M2.exists_stage'
  | exact CoordBoundaries.Throughput.M2.exists_stage'
  | (apply CoordBoundaries.Throughput.M2.exists_stage' <;> assumption)
end CoordBoundaries.Throughput.M2
end


