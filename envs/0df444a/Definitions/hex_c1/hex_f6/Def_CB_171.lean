-- Prove2me | Definitions.hex_c1.hex_f6.Def_CB_171
-- name    : CB_171
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:43:10.992176+00:00
-- url     : https://prove2.me/theorems/c1f66689-6926-5753-9a32-bb58a5661a5a
-- title:
--   Coordinating Boundaries library, part 171
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.ALG2.Walk`, `Solutions.ALG2.Defs`, `Solutions.ALG2.Data`, `Solutions.ALG2.Ord` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_122`, `Definitions.Def_CB_148`, `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_b1.hex_4e.Def_CB_122
import Definitions.hex_cf.hex_56.Def_CB_148
import Definitions.hex_ab.hex_19.Def_CB_60

section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Smp R3 M1 M2 Alg
def outA (G : WDag) (v : ℕ) : List WArc := G.filter fun a => a.1 == v
def wtsA (G : WDag) (v : ℕ) : List ℕ := cdw ((outA G v).map fun a => a.2.2.2)
def live (G : WDag) (v : ℕ) : Bool := decide (0 < (wtsA G v).sum)
def dfltA : WArc := (0, 0, none, (0, 1))
def wW (G : WDag) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => [1]
  | _ + 1, v, [] => fixW (wtsA G v)
  | f + 1, v, i :: l => if live G v then wW G f ((outA G v).getD i dfltA).2.1 l else [1]
def follow (G : WDag) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | f + 1, v, i :: l => if live G v then
      ((outA G v).getD i dfltA).2.2.1.toList ++ follow G f ((outA G v).getD i dfltA).2.1 l else []
theorem qOf_nonneg (e : ℕ × ℕ) : 0 ≤ qOf e := by unfold qOf; positivity
theorem wOf_nonneg (a : WArc) : 0 ≤ wOf a := qOf_nonneg _
theorem outW_eq (G : WDag) (v : ℕ) : outW G v = ((outA G v).map wOf).sum := rfl
theorem outW_nonneg (G : WDag) (v : ℕ) : 0 ≤ outW G v :=
  List.sum_nonneg (fun x hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact wOf_nonneg a)
theorem sum_range_getD_map {β : Type*} (l : List β) (f : β → ℝ) (d : β) :
    ∑ i ∈ Finset.range l.length, f (l.getD i d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih]; ring
theorem wtsA_sum (G : WDag) (v : ℕ) :
    (((wtsA G v).sum : ℕ) : ℝ) = (cden ((outA G v).map fun a => a.2.2.2) : ℝ) * outW G v := by
  unfold wtsA
  rw [cdw_sum, outW_eq]
  congr 1
  rw [List.length_map]
  have := sum_range_getD_map (outA G v) wOf dfltA
  rw [← this]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [wOf]
theorem live_iff (G : WDag) (v : ℕ) : live G v = true ↔ outW G v ≠ 0 := by
  unfold live
  rw [decide_eq_true_iff]
  have h := wtsA_sum G v
  have hc := cden_pos ((outA G v).map fun a => a.2.2.2)
  have hn := outW_nonneg G v
  constructor
  · intro hs h0
    rw [h0, mul_zero] at h
    have : ((wtsA G v).sum : ℝ) > 0 := by exact_mod_cast hs
    linarith
  · intro h0
    have : (0 : ℝ) < ((wtsA G v).sum : ℕ) := by
      rw [h]; exact mul_pos (by exact_mod_cast hc) (lt_of_le_of_ne hn (Ne.symm h0))
    exact_mod_cast this
theorem wtsA_getD (G : WDag) (v i : ℕ) (hi : i < (outA G v).length) :
    (((wtsA G v).getD i 0 : ℕ) : ℝ) / (((wtsA G v).sum : ℕ) : ℝ) =
      wOf ((outA G v).getD i dfltA) / outW G v := by
  unfold wtsA
  rw [cdw_getD _ i (by simpa using hi)]
  rw [show (((cdw ((outA G v).map fun a => a.2.2.2)).sum : ℕ) : ℝ) = ((wtsA G v).sum : ℝ) from rfl,
    wtsA_sum]
  have hc : (cden ((outA G v).map fun a => a.2.2.2) : ℝ) ≠ 0 := by
    exact_mod_cast (cden_pos _).ne'
  rw [List.getD_eq_getElem _ _ hi]
  simp only [List.getElem_map]
  rw [mul_div_mul_left _ _ hc]
  rfl
theorem fixW_pos (w : List ℕ) : 0 < (fixW w).sum := by
  unfold fixW; split_ifs with h
  · simp
  · omega
theorem wW_pos (G : WDag) : ∀ f v l, 0 < (wW G f v l).sum
  | 0, _, _ => by simp [wW]
  | _ + 1, v, [] => fixW_pos _
  | f + 1, v, i :: l => by
    simp only [wW]; split_ifs
    · exact wW_pos G f _ l
    · simp
theorem wtsA_length (G : WDag) (v : ℕ) : (wtsA G v).length = (outA G v).length := by
  simp [wtsA, cdw_length]
theorem outA_length_le (G : WDag) (v : ℕ) : (outA G v).length ≤ G.length := List.length_filter_le _ _
theorem wW_length (G : WDag) : ∀ f v l, (wW G f v l).length ≤ G.length + 1
  | 0, _, _ => by simp [wW]
  | _ + 1, v, [] => by
    simp only [wW, fixW]; split_ifs
    · simp
    · rw [wtsA_length]; have := outA_length_le G v; omega
  | f + 1, v, i :: l => by
    simp only [wW]; split_ifs
    · exact wW_length G f _ l
    · simp
theorem Er_walk (G : WDag) : ∀ (f W : ℕ) (v : ℕ) (Ψ : List ℕ → ℝ), f ≤ W →
    Er (wW G f v) W (fun l => Ψ (follow G f v l)) = ((walks G f v).map fun w => w.2 * Ψ w.1).sum
  | 0, W, v, Ψ, _ => by
    rw [Er_dummy _ _ W (fun m _ => by cases m <;> rfl)]
    simp [follow, walks]
  | f + 1, W, v, Ψ, hfW => by
    obtain ⟨W', rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
    rw [Er_succ]
    by_cases hl : live G v = true
    · have hw : wW G (f + 1) v [] = wtsA G v := by
        simp only [wW, fixW]; rw [if_neg]; unfold live at hl; simp at hl; omega
      have hW0 : outW G v ≠ 0 := (live_iff G v).1 hl
      rw [hw, wtsA_length]
      have e1 : ∀ i ∈ Finset.range (outA G v).length,
          ((wtsA G v).getD i 0 : ℝ) / ((wtsA G v).sum : ℝ) *
            Er (fun m => wW G (f + 1) v (i :: m)) W' (fun m => Ψ (follow G (f + 1) v (i :: m))) =
          wOf ((outA G v).getD i dfltA) / outW G v *
            (((walks G f ((outA G v).getD i dfltA).2.1).map fun w =>
              w.2 * Ψ (((outA G v).getD i dfltA).2.2.1.toList ++ w.1)).sum) := by
        intro i hi
        rw [wtsA_getD G v i (Finset.mem_range.1 hi)]
        congr 1
        have := Er_walk G f W' ((outA G v).getD i dfltA).2.1
          (fun l => Ψ (((outA G v).getD i dfltA).2.2.1.toList ++ l)) (by omega)
        rw [← this]
        apply Er_congr
        · intro m _; simp [wW, hl]
        · intro m _; simp [follow, hl]
      rw [Finset.sum_congr rfl e1]
      rw [sum_range_getD_map (outA G v)
        (fun a => wOf a / outW G v * ((walks G f a.2.1).map fun w => w.2 * Ψ (a.2.2.1.toList ++ w.1)).sum)
        dfltA]
      rw [walks, if_neg hW0]
      rw [List.map_flatMap, sum_flatMap']
      unfold outA
      congr 1
      apply List.map_congr_left
      intro a _
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro w _
      simp [mul_assoc]
    · have hw : wW G (f + 1) v [] = [1] := by
        simp only [wW, fixW]; rw [if_pos]; unfold live at hl; simp at hl; omega
      have hW0 : outW G v = 0 := by
        by_contra h; exact hl ((live_iff G v).2 h)
      rw [hw]
      simp only [List.length_singleton, Finset.range_one, Finset.sum_singleton, List.getD_cons_zero,
        List.sum_singleton, Nat.cast_one, div_one, one_mul]
      rw [Er_dummy _ _ W' (fun m _ => by simp [wW, hl])]
      simp [follow, hl, walks, hW0]
theorem walks_mass (G : WDag) (f v : ℕ) : ((walks G f v).map fun w => w.2).sum = 1 := by
  have h := Er_walk G f f v (fun _ => 1) le_rfl
  simp only [mul_one] at h
  rw [← h]
  exact idealSeq_const _ (fun hist => wW_pos G f v hist) 1 f []
theorem walks_nonneg (G : WDag) : ∀ (f v : ℕ), ∀ w ∈ walks G f v, 0 ≤ w.2
  | 0, v, w, hw => by simp [walks] at hw; rw [hw]; norm_num
  | f + 1, v, w, hw => by
    unfold walks at hw
    split_ifs at hw with h
    · simp at hw; rw [hw]; norm_num
    · obtain ⟨a, _, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
      exact mul_nonneg (div_nonneg (wOf_nonneg a) (outW_nonneg G v)) (walks_nonneg G f _ w' hw')
end ALG2
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp
def dfltSt : StL := ([], (0, 1), [])
def sts (d : OutL) (k : ℕ) : List StL := d.2.2.1.getD k []
def nbk (d : OutL) : ℕ := d.2.2.1.length
def stOf (d : OutL) (k i : ℕ) : StL := (sts d k).getD i dfltSt
def dagOf (d : OutL) (k i : ℕ) : WDag := (stOf d k i).2.2
def Wk (d : OutL) (k : ℕ) : ℕ := ((sts d k).map fun st => st.2.2.length + 1).sum
def g1B (d : OutL) (k : ℕ) : List ℕ → List ℕ
  | [] => R3.fixW (R3.cdw ((sts d k).map fun st => st.2.1))
  | i :: l => wW (dagOf d k i) (dagOf d k i).length 0 l
def lab1B (d : OutL) (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | i :: l => follow (dagOf d k i) (dagOf d k i).length 0 l
def ns1 (d : OutL) : List ℕ := (List.range (nbk d)).map fun k => Wk d k + 1
def hiP (pl : PartL) (k : ℕ) : ℕ := pl.1.getD (k + 1) 0
def loP (pl : PartL) (k : ℕ) : ℕ := pl.1.getD k 0
def blN (pl : PartL) (L : LInst) (j : ℕ) : ℕ :=
  ((List.range pl.2.length).filter fun k => decide (hiP pl k ≤ (job L j).2.1)).length
def brN (pl : PartL) (L : LInst) (j : ℕ) : ℕ :=
  ((List.range pl.2.length).filter fun k => decide (hiP pl k < (job L j).2.2)).length
def yq (d : OutL) (j t : ℕ) : ℕ × ℕ := (d.1.getD j []).getD t (0, 1)
def quarterB (e : ℕ × ℕ) : Bool := decide (0 < e.2) && decide (e.2 ≤ 4 * e.1)
def leQ (e f : ℕ × ℕ) : Bool :=
  if e.2 = 0 then true else if f.2 = 0 then decide (e.1 = 0) else decide (e.1 * f.2 ≤ f.1 * e.2)
def goodB (pl : PartL) (d : OutL) (L : LInst) (j : ℕ) : Bool :=
  decide (blN pl L j ≠ brN pl L j) && quarterB (yq d j (blN pl L j)) && quarterB (yq d j (brN pl L j))
def sideB (pl : PartL) (d : OutL) (L : LInst) (j : ℕ) : Bool :=
  leQ (yq d j (brN pl L j)) (yq d j (blN pl L j))
def crossB (pl : PartL) (L : LInst) (j k : ℕ) : Bool :=
  (decide (blN pl L j < blN pl L k) && decide (blN pl L k < brN pl L j) &&
    decide (brN pl L j < brN pl L k)) ||
  (decide (blN pl L k < blN pl L j) && decide (blN pl L j < brN pl L k) &&
    decide (brN pl L k < brN pl L j))
def stepX (pl : PartL) (d : OutL) (L : LInst) (X : List (ℕ × ℕ)) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  if decide (e.1 < e.2) && goodB pl d L e.1 && goodB pl d L e.2 && crossB pl L e.1 e.2 &&
      !R3.matchedB X e.1 && !R3.matchedB X e.2 then X ++ [e] else X
def Xl (pl : PartL) (d : OutL) (L : LInst) : List (ℕ × ℕ) := (R3.pairsL L.2.length).foldl (stepX pl d L) []
def inHB (d : OutL) (t j : ℕ) : Bool := decide (j ∈ d.2.1.getD t [])
def Jl (pl : PartL) (d : OutL) (L : LInst) : List ℕ :=
  (List.range L.2.length).filter fun j => goodB pl d L j && !R3.matchedB (Xl pl d L) j &&
    inHB d (blN pl L j) j && inHB d (brN pl L j) j
def chl (pl : PartL) (d : OutL) (L : LInst) : List (ℕ × ℕ) :=
  (Jl pl d L).map fun j => (blN pl L j, brN pl L j)
def ordL (pl : PartL) (d : OutL) (L : LInst) : List (ℕ × List ℕ) :=
  (R3.elimL pl.2.length (List.range pl.2.length) (chl pl d L)).map fun t =>
    (t.1, (List.range pl.2.length).filter fun B => decide (B = t.1) || decide (B ∈ t.2))
def piLookA (pa : PiA) (key : List ℕ × List (List ℕ)) : ℕ × ℕ :=
  ((pa.find? fun e => decide (e.1 = key)).map Prod.snd).getD (0, 1)
def posO (ord : List (ℕ × List ℕ)) (B : ℕ) : ℕ := (ord.map Prod.fst).idxOf B
def keyS (ord : List (ℕ × List ℕ)) (d : OutL) (m : List ℕ) (v : ℕ) (U : List ℕ) (i : ℕ) :
    List ℕ × List (List ℕ) :=
  (U, U.map fun B => if B = v then (stOf d v i).1 else (stOf d B (m.getD (posO ord B) 0)).1)
def gS (ord : List (ℕ × List ℕ)) (d : OutL) (m : List ℕ) : List ℕ :=
  R3.fixW (R3.cdw ((List.range (sts d (ord.getD m.length (0, [])).1).length).map fun i =>
    piLookA d.2.2.2 (keyS ord d m (ord.getD m.length (0, [])).1 (ord.getD m.length (0, [])).2 i)))
def ns2 (d : OutL) : List ℕ := (List.range (nbk d)).map (Wk d)
def gs2 (ord : List (ℕ × List ℕ)) (d : OutL) (ms : List ℕ) (k : ℕ) : List ℕ → List ℕ :=
  wW (dagOf d k (ms.getD (posO ord k) 0)) (dagOf d k (ms.getD (posO ord k) 0)).length 0
def lab2B (ord : List (ℕ × List ℕ)) (d : OutL) (ms : List ℕ) (k : ℕ) : List ℕ → List ℕ :=
  follow (dagOf d k (ms.getD (posO ord k) 0)) (dagOf d k (ms.getD (posO ord k) 0)).length 0
def g2 (pl : PartL) (d : OutL) (L : LInst) (m : List ℕ) : List ℕ :=
  if m.length < pl.2.length then gS (ordL pl d L) d m
  else blockW (ns2 d) (gs2 (ordL pl d L) d (m.take pl.2.length)) (m.drop pl.2.length)
def wtA (pl : PartL) (d : OutL) (L : LInst) (hist : List ℕ) : List ℕ :=
  if hist.length < (ns1 d).sum then blockW (ns1 d) (g1B d) hist
  else g2 pl d L (hist.drop (ns1 d).sum)
def Tn (pl : PartL) (d : OutL) : ℕ := (ns1 d).sum + (pl.2.length + (ns2 d).sum)
def canon (n : ℕ) (l : List ℕ) : List ℕ := (List.range n).filter fun j => decide (j ∈ l)
def execOf (w : LSched) (j : ℕ) : Option (ℕ × ℕ) :=
  (w.find? fun t => decide (t.1 = j)).map fun t => (t.2.1, t.2.2)
section Out
variable (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (d : OutL) (L : LInst) (fuel : ℕ)
def stored (k : ℕ) (c : List ℕ) : LSched := wit (fuel, loP pl k, hiP pl k, c, L)
def slots (c1 : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range pl.2.length).flatMap fun k => (c1.getD k []).map fun j' => (k, j')
def slotEx (c1 : List (List ℕ)) (σ : ℕ × ℕ) : Option (ℕ × ℕ) :=
  execOf (stored wit pl L fuel σ.1 (c1.getD σ.1 [])) σ.2
def compatB (c1 : List (List ℕ)) (j : ℕ) (σ : ℕ × ℕ) : Bool :=
  match slotEx wit pl L fuel c1 σ with
  | none => false
  | some iu => decide (iu.1 < L.1) &&
      decide (max (job L j).2.1 iu.2 + (job L j).1 ≤ min (job L j).2.2 (iu.2 + (job L σ.2).1))
def edges (c1 : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range L.2.length).flatMap fun j =>
    ((List.range (slots pl c1).length).filter fun s =>
      compatB wit pl L fuel c1 j ((slots pl c1).getD s (0, 0))).map fun s => (j, s)
noncomputable def mmF : List (ℕ × ℕ) → List (ℕ × ℕ) := Classical.choose BM.exists_maxMatch
noncomputable def matchS (c1 : List (List ℕ)) : LSched :=
  (mmF (edges wit pl L fuel c1)).map fun e =>
    (e.1, ((slotEx wit pl L fuel c1 ((slots pl c1).getD e.2 (0, 0))).getD (0, 0)).1,
      max (job L e.1).2.1 ((slotEx wit pl L fuel c1 ((slots pl c1).getD e.2 (0, 0))).getD (0, 0)).2)
def keepBlk (c2 : List (List ℕ)) (j : ℕ) : ℕ :=
  if blN pl L j = brN pl L j then blN pl L j
  else if j ∈ Jl pl d L then
    (if j ∈ c2.getD (blN pl L j) [] then blN pl L j else brN pl L j)
  else if sideB pl d L j then blN pl L j else brN pl L j
def keepS (c2 : List (List ℕ)) : LSched :=
  (List.range L.2.length).flatMap fun j =>
    if j ∈ c2.getD (keepBlk pl d L c2 j) [] then
      match execOf (stored wit pl L fuel (keepBlk pl d L c2 j) (c2.getD (keepBlk pl d L c2 j) [])) j with
      | some iu => if iu.1 < L.1 then [(j, iu.1, iu.2)] else []
      | none => []
    else []
noncomputable def outC (c1 c2 : List (List ℕ)) : LSched :=
  better L (matchS wit pl L fuel c1) (keepS wit pl d L fuel c2)
noncomputable def outH (hist : List ℕ) : LSched :=
  outC wit pl d L fuel
    ((decB (ns1 d) (lab1B d) (hist.take (ns1 d).sum)).map (canon L.2.length))
    ((decB (ns2 d) (lab2B (ordL pl d L) d ((hist.drop (ns1 d).sum).take pl.2.length))
      ((hist.drop (ns1 d).sum).drop pl.2.length)).map (canon L.2.length))
end Out
noncomputable def a2F (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched)
    (x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool) : LSched :=
  outH wit x.1.1 x.1.2 x.2.1 x.2.2.1.1
    (runSeq (wtA x.1.1 x.1.2 x.2.1) x.2.2.1.2 (Tn x.1.1 x.1.2) [] x.2.2.2)
end ALG2
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp L22
section Greedy
variable (pl : PartL) (d : OutL) (L : LInst)
theorem fold_prefix : ∀ (l : List (ℕ × ℕ)) (X0 : List (ℕ × ℕ)), X0 <+: l.foldl (stepX pl d L) X0
  | [], X0 => List.prefix_refl _
  | e :: l, X0 => by
    simp only [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (fold_prefix l _)
    unfold stepX
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
def XInv (X : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ X, e.1 < e.2 ∧ goodB pl d L e.1 = true ∧ goodB pl d L e.2 = true ∧ crossB pl L e.1 e.2 = true) ∧
  X.Pairwise fun e e' => e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2
theorem fold_inv : ∀ (l : List (ℕ × ℕ)) (X0 : List (ℕ × ℕ)), XInv pl d L X0 →
    XInv pl d L (l.foldl (stepX pl d L) X0)
  | [], X0, h => h
  | e :: l, X0, h => by
    simp only [List.foldl_cons]
    apply fold_inv l
    unfold stepX
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
      refine ⟨fun e' he' => ?_, ?_⟩
      · rcases List.mem_append.1 he' with he' | he'
        · exact h.1 e' he'
        · simp only [List.mem_singleton] at he'; subst he'; exact ⟨h1, h2, h3, h4⟩
      · rw [List.pairwise_append]
        refine ⟨h.2, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        have n5 : ¬ (∃ e ∈ X0, e.1 = b.1 ∨ e.2 = b.1) := by rw [← R3.matchedB_iff]; simp [h5]
        have n6 : ¬ (∃ e ∈ X0, e.1 = b.2 ∨ e.2 = b.2) := by rw [← R3.matchedB_iff]; simp [h6]
        refine ⟨fun hh => n5 ⟨a, ha, Or.inl hh⟩, fun hh => n6 ⟨a, ha, Or.inl hh⟩,
          fun hh => n5 ⟨a, ha, Or.inr hh⟩, fun hh => n6 ⟨a, ha, Or.inr hh⟩⟩
    · exact h
theorem fold_max : ∀ (l : List (ℕ × ℕ)) (X0 : List (ℕ × ℕ)), ∀ e ∈ l, e.1 < e.2 →
    goodB pl d L e.1 = true → goodB pl d L e.2 = true → crossB pl L e.1 e.2 = true →
    R3.matchedB (l.foldl (stepX pl d L) X0) e.1 = true ∨ R3.matchedB (l.foldl (stepX pl d L) X0) e.2 = true
  | [], _, e, he, _, _, _, _ => by simp at he
  | e' :: l, X0, e, he, h1, h2, h3, h4 => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | he
    · have hp := fold_prefix pl d L l (stepX pl d L X0 e)
      unfold stepX at hp ⊢
      by_cases hm1 : R3.matchedB X0 e.1 = true
      · left; apply R3.matchedB_mono hp
        split_ifs
        · exact R3.matchedB_mono (List.prefix_append _ _) hm1
        · exact hm1
      by_cases hm2 : R3.matchedB X0 e.2 = true
      · right; apply R3.matchedB_mono hp
        split_ifs
        · exact R3.matchedB_mono (List.prefix_append _ _) hm2
        · exact hm2
      have hc : (decide (e.1 < e.2) && goodB pl d L e.1 && goodB pl d L e.2 && crossB pl L e.1 e.2 &&
          !R3.matchedB X0 e.1 && !R3.matchedB X0 e.2) = true := by
        simp only [Bool.not_eq_true] at hm1 hm2
        simp [h1, h2, h3, h4, hm1, hm2]
      rw [if_pos hc] at hp ⊢
      left; apply R3.matchedB_mono hp
      rw [R3.matchedB_iff]; exact ⟨e, by simp, Or.inl rfl⟩
    · exact fold_max l _ e he h1 h2 h3 h4
theorem Xl_inv : XInv pl d L (Xl pl d L) := fold_inv pl d L _ [] ⟨by simp, List.Pairwise.nil⟩
theorem Xl_max (j k : ℕ) (hj : j < L.2.length) (hk : k < L.2.length) (hjk : j < k)
    (h1 : goodB pl d L j = true) (h2 : goodB pl d L k = true) (h3 : crossB pl L j k = true) :
    R3.matchedB (Xl pl d L) j = true ∨ R3.matchedB (Xl pl d L) k = true :=
  fold_max pl d L _ [] (j, k) (R3.mem_pairsL.2 ⟨hj, hk⟩) hjk h1 h2 h3
theorem Xl_bound : ∀ e ∈ Xl pl d L, e.1 < L.2.length ∧ e.2 < L.2.length := by
  have : ∀ (l : List (ℕ × ℕ)) (X0 : List (ℕ × ℕ)), (∀ e ∈ X0, e.1 < L.2.length ∧ e.2 < L.2.length) →
      (∀ e ∈ l, e.1 < L.2.length ∧ e.2 < L.2.length) →
      ∀ e ∈ l.foldl (stepX pl d L) X0, e.1 < L.2.length ∧ e.2 < L.2.length := by
    intro l
    induction l with
    | nil => intro X0 h _; simpa using h
    | cons a l ih =>
      intro X0 h0 hl
      simp only [List.foldl_cons]
      apply ih _ _ (fun e he => hl e (by simp [he]))
      unfold stepX
      split_ifs
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact h0 e he
        · simp only [List.mem_singleton] at he; subst he; exact hl _ (by simp)
      · exact h0
  exact this _ [] (by simp) (fun e he => by
    obtain ⟨a, b⟩ := e
    exact R3.mem_pairsL.1 he)
end Greedy
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {d : OutL} {s : ConfigSol I P K}
theorem hiP_eq (hP : PartOf pl P) (k : Fin P.len) : hiP pl k = P.hi k := by
  unfold hiP Partition.hi
  have := hP.2.2.1 ⟨k + 1, by omega⟩
  rw [this]; rfl
theorem loP_eq (hP : PartOf pl P) (k : Fin P.len) : loP pl k = P.lo k := by
  unfold loP Partition.lo
  have := hP.2.2.1 ⟨k, by omega⟩
  rw [this]; rfl
theorem blN_eq (hP : PartOf pl P) (j : Fin I.n) : blN pl (ofInst I) j = P.BL j := by
  unfold blN Partition.BL
  rw [R3.job_ofInst, hP.1]
  have : (Finset.univ.filter fun k : Fin P.len => P.hi k ≤ I.r j) =
      Finset.univ.filter fun k : Fin P.len => hiP pl k ≤ I.r j := by
    ext k; simp [hiP_eq hP k]
  rw [this, R3.card_filter_fin P.len (fun k => hiP pl k ≤ I.r j)]
theorem brN_eq (hP : PartOf pl P) (j : Fin I.n) : brN pl (ofInst I) j = P.BR j := by
  unfold brN Partition.BR
  rw [R3.job_ofInst, hP.1]
  have : (Finset.univ.filter fun k : Fin P.len => P.hi k < I.d j) =
      Finset.univ.filter fun k : Fin P.len => hiP pl k < I.d j := by
    ext k; simp [hiP_eq hP k]
  rw [this, R3.card_filter_fin P.len (fun k => hiP pl k < I.d j)]
theorem quarterB_iff (e : ℕ × ℕ) : quarterB e = true ↔ (1 : ℝ) / 4 ≤ qOf e := by
  unfold quarterB qOf
  rw [R3.quarter_iff]
  simp
theorem leQ_iff (e f : ℕ × ℕ) : leQ e f = true ↔ qOf e ≤ qOf f := by
  unfold leQ qOf
  by_cases he : e.2 = 0
  · simp only [he, if_true, Nat.cast_zero, div_zero, true_iff]
    positivity
  · rw [if_neg he]
    by_cases hf : f.2 = 0
    · simp only [hf, if_true, Nat.cast_zero, div_zero, decide_eq_true_eq]
      have he' : (0 : ℝ) < e.2 := by exact_mod_cast Nat.pos_of_ne_zero he
      constructor
      · intro h; simp [h]
      · intro h
        have : (e.1 : ℝ) / e.2 = 0 := le_antisymm h (by positivity)
        rw [div_eq_zero_iff] at this
        rcases this with h | h
        · exact_mod_cast h
        · exact absurd h he'.ne'
    · rw [if_neg hf, decide_eq_true_iff]
      have he' : (0 : ℝ) < e.2 := by exact_mod_cast Nat.pos_of_ne_zero he
      have hf' : (0 : ℝ) < f.2 := by exact_mod_cast Nat.pos_of_ne_zero hf
      rw [div_le_div_iff₀ he' hf']
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
variable (hP : PartOf pl P) (hB : BlkOK I P K d) (hx : s.x = xOf d) (hC : P.IsCopy K (yOf d) (xOf d))
include hP hB hx hC
theorem yN_eq (j : Fin I.n) (t : ℕ) : s.yN j t = qOf (yq d j t) := by
  unfold ConfigSol.yN yq
  have hrow : (d.1.getD j []).length = P.len := by
    apply hB.2.1
    rw [List.getD_eq_getElem _ _ (by rw [hB.1]; exact j.2)]
    exact List.getElem_mem _
  split_ifs with ht
  · unfold ConfigSol.y
    rw [hx, hC.2.2.2 j ⟨t, ht⟩]
    rfl
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [qOf]
theorem a_eq (j : Fin I.n) : s.a j = qOf (yq d j (blN pl (ofInst I) j)) := by
  rw [blN_eq hP]; exact yN_eq hP hB hx hC j _
theorem b_eq (j : Fin I.n) : s.b j = qOf (yq d j (brN pl (ofInst I) j)) := by
  rw [brN_eq hP]; exact yN_eq hP hB hx hC j _
theorem goodB_iff (j : Fin I.n) : goodB pl d (ofInst I) j = true ↔ s.IsGood j := by
  unfold goodB ConfigSol.IsGood Partition.IsGlobal
  rw [a_eq hP hB hx hC, b_eq hP hB hx hC, ← quarterB_iff, ← quarterB_iff, ← blN_eq hP, ← brN_eq hP]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto
omit hB hx hC in
theorem crossB_iff (j k : Fin I.n) : crossB pl (ofInst I) j k = true ↔ P.Cross j k := by
  unfold crossB Partition.Cross
  rw [blN_eq hP, blN_eq hP, brN_eq hP, brN_eq hP]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
theorem side_ok : s.SideRule fun j => sideB pl d (ofInst I) j := by
  intro j _
  unfold sideB
  rw [a_eq hP hB hx hC, b_eq hP hB hx hC]
  constructor
  · intro h; exact (leQ_iff _ _).1 h
  · intro h
    have h' : ¬ qOf (yq d j (brN pl (ofInst I) j)) ≤ qOf (yq d j (blN pl (ofInst I) j)) := by
      rw [← leQ_iff]; simpa using h
    linarith
omit hB hx hC in
noncomputable def XF (pl : PartL) (d : OutL) (I : Instance) : Finset (Fin I.n × Fin I.n) :=
  Finset.univ.filter fun e => ((e.1 : ℕ), (e.2 : ℕ)) ∈ Xl pl d (ofInst I)
omit hP hB hx hC in
theorem matched_iff (j : Fin I.n) :
    ConfigSol.Matched (XF pl d I) j ↔ R3.matchedB (Xl pl d (ofInst I)) j = true := by
  rw [R3.matchedB_iff]
  unfold ConfigSol.Matched XF
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨_, (Finset.mem_filter.1 he).2, ?_⟩
    rcases h with h | h <;> [left; right] <;> rw [h]
  · rintro ⟨e, he, h⟩
    have hb := Xl_bound pl d (ofInst I) e he
    rw [R3.ofInst_len] at hb
    refine ⟨(⟨e.1, hb.1⟩, ⟨e.2, hb.2⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using he⟩, ?_⟩
    rcases h with h | h <;> [left; right] <;> ext <;> simp [h]
theorem XF_max : s.IsMaximalCrossMatching (XF pl d I) := by
  have hinv := Xl_inv pl d (ofInst I)
  refine ⟨fun e he => ?_, fun e he e' he' hne => ?_, fun j k hj hk hc => ?_⟩
  · have h := hinv.1 _ (Finset.mem_filter.1 he).2
    exact ⟨(goodB_iff hP hB hx hC e.1).1 h.2.1, (goodB_iff hP hB hx hC e.2).1 h.2.2.1,
      (crossB_iff hP e.1 e.2).1 h.2.2.2⟩
  · have hne' : ((e.1 : ℕ), (e.2 : ℕ)) ≠ ((e'.1 : ℕ), (e'.2 : ℕ)) := by
      intro h; apply hne
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have : Std.Symm (fun e e' : ℕ × ℕ => e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) :=
      ⟨fun a b h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩⟩
    have h := hinv.2.forall (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 he').2 hne'
    simp only at h
    exact ⟨fun h' => h.1 (by rw [h']), fun h' => h.2.1 (by rw [h']), fun h' => h.2.2.1 (by rw [h']),
      fun h' => h.2.2.2 (by rw [h'])⟩
  · rw [matched_iff, matched_iff]
    have gj := (goodB_iff hP hB hx hC j).2 hj
    have gk := (goodB_iff hP hB hx hC k).2 hk
    have hjn : (j : ℕ) < (ofInst I).2.length := by rw [R3.ofInst_len]; exact j.2
    have hkn : (k : ℕ) < (ofInst I).2.length := by rw [R3.ofInst_len]; exact k.2
    rcases lt_trichotomy (j : ℕ) k with h | h | h
    · exact Xl_max _ _ _ j k hjn hkn h gj gk ((crossB_iff hP j k).2 hc)
    · exfalso
      have : j = k := Fin.ext h
      subst this
      unfold Partition.Cross at hc; omega
    · have hc' : P.Cross k j := by unfold Partition.Cross at hc ⊢; tauto
      exact (Xl_max _ _ _ k j hkn hjn h gk gj ((crossB_iff hP k j).2 hc')).symm
omit hP hx hC in
theorem inHB_iff (j : Fin I.n) (t : ℕ) : inHB d t j = true ↔ j ∈ trackedAt (HOf (P := P) d) t := by
  unfold inHB trackedAt HOf famOf
  split_ifs with ht
  · simp only [decide_eq_true_eq]
    rw [R3.mem_jobsF]
  · rw [List.getD_eq_default _ _ (by rw [hB.2.2.1]; omega)]
    simp
theorem mem_Jl (j : Fin I.n) :
    (j : ℕ) ∈ Jl pl d (ofInst I) ↔ j ∈ s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d)) := by
  unfold Jl ConfigSol.coordSet ConfigSol.JmissOf
  simp only [List.mem_filter, List.mem_range, R3.ofInst_len, Bool.and_eq_true, Bool.not_eq_true',
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [goodB_iff hP hB hx hC, matched_iff, inHB_iff hB, inHB_iff hB, blN_eq hP, brN_eq hP]
  simp only [j.2, true_and]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, by simpa using h2, fun h => h.2 ⟨h3, h4⟩⟩
  · rintro ⟨h1, h2, h3⟩
    have h2' : R3.matchedB (Xl pl d (ofInst I)) j = false := by simpa using h2
    by_cases ht : j ∈ trackedAt (HOf (P := P) d) (P.BL j) ∧ j ∈ trackedAt (HOf (P := P) d) (P.BR j)
    · exact ⟨⟨⟨h1, h2'⟩, ht.1⟩, ht.2⟩
    · exact absurd ⟨h1, ht⟩ h3
omit hB hx hC in
theorem Jl_lt (j : ℕ) (hj : j ∈ Jl pl d (ofInst I)) : j < I.n := by
  unfold Jl at hj
  simp only [List.mem_filter, List.mem_range, R3.ofInst_len] at hj
  exact hj.1
end Setting
end ALG2
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp L22
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {d : OutL} {s : ConfigSol I P K}
variable (hI : I.Valid) (hP : PartOf pl P) (hB : BlkOK I P K d) (hx : s.x = xOf d)
  (hC : P.IsCopy K (yOf d) (xOf d))
include hP hB hx hC
include hI in
theorem chl_lt (e : ℕ × ℕ) (he : e ∈ chl pl d (ofInst I)) : e.1 < P.len ∧ e.2 < P.len := by
  unfold chl at he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  have hjn := Jl_lt hP j hj
  have hJ := (mem_Jl hP hB hx hC ⟨j, hjn⟩).1 hj
  have hg : s.IsGood ⟨j, hjn⟩ := (Finset.mem_filter.1 hJ).2.1
  have := R3.global_lt hI ⟨j, hjn⟩ hg.1
  simp only
  rw [blN_eq hP ⟨j, hjn⟩, brN_eq hP ⟨j, hjn⟩]
  exact this
omit hP hB hx hC in
noncomputable def ElF (pl : PartL) (d : OutL) (I : Instance) (P : Partition I.T) :
    List (Fin P.len × Fin P.len) :=
  (chl pl d (ofInst I)).filterMap fun e =>
    if h : e.1 < P.len ∧ e.2 < P.len then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
include hI in
theorem ElF_map : (ElF pl d I P).map (Prod.map Fin.val Fin.val) = chl pl d (ofInst I) := by
  unfold ElF
  have h := chl_lt hI hP hB hx hC
  generalize chl pl d (ofInst I) = l at h ⊢
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := h e (by simp)
    rw [List.filterMap_cons, dif_pos he]
    simp only [List.map_cons]
    rw [ih (fun e' he' => h e' (by simp [he']))]
    rfl
include hI in
theorem ElF_toFinset : (ElF pl d I P).toFinset =
    chords P (s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))) := by
  ext e
  rw [List.mem_toFinset]
  unfold chords
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro he
    have he' : (e.1.val, e.2.val) ∈ chl pl d (ofInst I) := by
      rw [← ElF_map hI hP hB hx hC]; exact List.mem_map.2 ⟨e, he, rfl⟩
    unfold chl at he'
    obtain ⟨j, hj, hje⟩ := List.mem_map.1 he'
    have hjn := Jl_lt hP j hj
    simp only [Prod.mk.injEq] at hje
    refine ⟨⟨j, hjn⟩, (mem_Jl hP hB hx hC ⟨j, hjn⟩).1 hj, ?_, ?_⟩
    · rw [← hje.1, blN_eq hP ⟨j, hjn⟩]
    · rw [← hje.2, brN_eq hP ⟨j, hjn⟩]
  · rintro ⟨j, hj, h1, h2⟩
    have hj' := (mem_Jl hP hB hx hC j).2 hj
    have hm : ((e.1 : ℕ), (e.2 : ℕ)) ∈ chl pl d (ofInst I) := by
      unfold chl
      refine List.mem_map.2 ⟨j, hj', ?_⟩
      rw [blN_eq hP, brN_eq hP, h1, h2]
    rw [← ElF_map hI hP hB hx hC] at hm
    obtain ⟨e', he', hee⟩ := List.mem_map.1 hm
    have : e' = e := by
      simp only [Prod.map, Prod.mk.injEq] at hee
      exact Prod.ext (Fin.ext hee.1) (Fin.ext hee.2)
    rwa [← this]
omit hP hB hx hC in
noncomputable def JF (pl : PartL) (d : OutL) (s : ConfigSol I P K) : Finset (Fin I.n) :=
  s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))
omit hP hB hx hC in
noncomputable def ordF (pl : PartL) (d : OutL) (s : ConfigSol I P K) :
    List (Fin P.len × Finset (Fin P.len)) :=
  R3.elimF P.len Finset.univ (chords P (JF pl d s))
include hI in
theorem ordL_eq : ordL pl d (ofInst I) =
    (ordF pl d s).map fun t => ((t.1 : ℕ), ((insert t.1 t.2).sort (· ≤ ·)).map Fin.val) := by
  unfold ordL ordF JF
  have hlen : pl.2.length = P.len := hP.1
  rw [hlen, ← ElF_toFinset hI hP hB hx hC, ← List.toFinset_finRange,
    R3.elimF_eq P.len _ _ (List.pairwise_lt_finRange P.len), ← ElF_map hI hP hB hx hC]
  have hr : List.range P.len = (List.finRange P.len).map Fin.val := by simp
  rw [hr, R3.elimL_map Fin.val Fin.val_strictMono, List.map_map, List.map_map, ← hr]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  rw [R3.sort_map_val]
  apply List.filter_congr
  intro B hB
  have hB' := List.mem_range.1 hB
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨b, hb, rfl⟩)
    · exact ⟨hB', Or.inl (Fin.ext (by simpa using h))⟩
    · exact ⟨hB', Or.inr hb⟩
  · rintro ⟨_, h | h⟩
    · left; simp [← h]
    · right; exact ⟨_, h, rfl⟩
end Setting
end ALG2
end CoordBoundaries.Throughput
end


