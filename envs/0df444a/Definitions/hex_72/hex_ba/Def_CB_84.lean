-- Prove2me | Definitions.hex_72.hex_ba.Def_CB_84
-- name    : CB_84
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:02:14.963387+00:00
-- url     : https://prove2.me/theorems/72ba63ec-baf3-5513-ab0c-08f7edd2ac6f
-- title:
--   Coordinating Boundaries library, part 84
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COLWIT.CDefs`, `Solutions.COLWIT.CBasic`, `Solutions.COLWIT.WDefs`, `Solutions.COLWIT.WSound`, `Solutions.COLWIT.WCompl` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_d9.hex_3e.Def_Complexitylib_0ebd467_Foundations_Data_List_EraseDupsBy
import Definitions.hex_ab.hex_19.Def_CB_60

section
namespace CoordBoundaries.Throughput.M2.CC
open Alg Smp
def genCol : ℕ → ℕ → List Bool → List ℕ
  | 0, _, _ => []
  | n + 1, a, cs => bitsVal (cs.take a) :: genCol n a (cs.drop a)
def genAll : ℕ → ℕ → ℕ → List Bool → List (List ℕ)
  | 0, _, _, _ => []
  | r + 1, n, a, cs => genCol n a cs :: genAll r n a (cs.drop (n * a))
def gstep (a : ℕ) (st : List ℕ × List Bool) : List ℕ × List Bool :=
  (st.1 ++ [bitsVal (st.2.take a)], st.2.drop a)
def ostep (n a : ℕ) (st : List (List ℕ) × List Bool) : List (List ℕ) × List Bool :=
  (st.1 ++ [((gstep a)^[n] ([], st.2)).1], ((gstep a)^[n] ([], st.2)).2)
def minU (v f : ℕ) : ℕ := ((List.range f).filter (fun i => decide (i < v))).length
def colA (K fuel : ℕ) : ℕ := Nat.log 2 (2 * min K fuel)
def colR (q K n fuel : ℕ) : ℕ := 4 ^ (min K fuel) * n * q
def guard (q K n fuel : ℕ) : Bool :=
  decide (1 ≤ K) && decide (K ≤ fuel) && decide (n ≤ fuel) && decide (colR q K n fuel ≤ fuel) &&
    decide (colR q K n fuel * (n * colA K fuel) ≤ fuel)
def col (x : ℕ × ℕ × ℕ × ℕ × List Bool) : List (List ℕ) :=
  if guard x.1 x.2.1 x.2.2.1 x.2.2.2.1 then
    ((ostep (minU x.2.2.1 x.2.2.2.1) (colA x.2.1 x.2.2.2.1))^[minU (colR x.1 x.2.1 x.2.2.1 x.2.2.2.1)
      x.2.2.2.1] ([], x.2.2.2.2.take x.2.2.2.1)).1
  else []
end CoordBoundaries.Throughput.M2.CC
end
section
namespace CoordBoundaries.Throughput.M2.CC
open Alg Smp
theorem minU_eq (v f : ℕ) : minU v f = min v f := by
  unfold minU
  induction f with
  | zero => simp
  | succ f ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : f < v
    · simp [h]; omega
    · simp [h]; omega
theorem gstep_iter (a : ℕ) : ∀ (n : ℕ) (acc : List ℕ) (cs : List Bool),
    (gstep a)^[n] (acc, cs) = (acc ++ genCol n a cs, cs.drop (n * a)) := by
  intro n
  induction n with
  | zero => intro acc cs; simp [genCol]
  | succ n ih =>
    intro acc cs
    rw [Function.iterate_succ_apply]
    simp only [gstep]
    rw [ih]
    simp only [genCol, List.append_assoc, List.singleton_append, List.drop_drop]
    congr 2; ring
theorem ostep_iter (n a : ℕ) : ∀ (r : ℕ) (acc : List (List ℕ)) (cs : List Bool),
    (ostep n a)^[r] (acc, cs) = (acc ++ genAll r n a cs, cs.drop (r * (n * a))) := by
  intro r
  induction r with
  | zero => intro acc cs; simp [genAll]
  | succ r ih =>
    intro acc cs
    rw [Function.iterate_succ_apply]
    simp only [ostep, gstep_iter, List.nil_append]
    rw [ih]
    simp only [genAll, List.append_assoc, List.singleton_append, List.drop_drop]
    congr 2; ring
theorem bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons c l ih => simp only [bitsVal, List.length_cons, pow_succ]; split_ifs <;> omega
theorem genCol_length (n a : ℕ) (cs : List Bool) : (genCol n a cs).length = n := by
  induction n generalizing cs with
  | zero => rfl
  | succ n ih => simp [genCol, ih]
theorem genCol_lt (n a : ℕ) (cs : List Bool) : ∀ c ∈ genCol n a cs, c < 2 ^ a := by
  induction n generalizing cs with
  | zero => simp [genCol]
  | succ n ih =>
    intro c hc
    simp only [genCol, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact lt_of_lt_of_le (bitsVal_lt _)
        (Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _))
    · exact ih _ c hc
theorem genAll_length (r n a : ℕ) (cs : List Bool) : (genAll r n a cs).length = r := by
  induction r generalizing cs with
  | zero => rfl
  | succ r ih => simp [genAll, ih]
theorem mem_genAll {r n a : ℕ} {cs : List Bool} {ρ : List ℕ} (h : ρ ∈ genAll r n a cs) :
    ∃ cs', ρ = genCol n a cs' := by
  induction r generalizing cs with
  | zero => simp [genAll] at h
  | succ r ih =>
    simp only [genAll, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨cs, rfl⟩
    · exact ih h
theorem genCol_take (a : ℕ) : ∀ (n N : ℕ) (cs : List Bool), n * a ≤ N →
    genCol n a (cs.take N) = genCol n a cs := by
  intro n
  induction n with
  | zero => intro N cs _; rfl
  | succ n ih =>
    intro N cs h
    simp only [genCol]
    have h1 : a ≤ N := by nlinarith
    rw [List.take_take, min_eq_left h1, List.drop_take]
    rw [ih (N - a) (cs.drop a) (by rw [Nat.succ_mul] at h; omega)]
theorem genAll_take (n a : ℕ) : ∀ (r N : ℕ) (cs : List Bool), r * (n * a) ≤ N →
    genAll r n a (cs.take N) = genAll r n a cs := by
  intro r
  induction r with
  | zero => intro N cs _; rfl
  | succ r ih =>
    intro N cs h
    simp only [genAll]
    have h1 : n * a ≤ N := by rw [Nat.succ_mul] at h; omega
    rw [genCol_take a n N cs h1, List.drop_take]
    rw [ih (N - n * a) (cs.drop (n * a)) (by rw [Nat.succ_mul] at h; omega)]
theorem genCol_append (n a : ℕ) (x y : List Bool) (h : n * a ≤ x.length) :
    genCol n a (x ++ y) = genCol n a x := by
  rw [← genCol_take a n x.length (x ++ y) h, List.take_left]
theorem genAll_append (r n a : ℕ) (x y : List Bool) (h : r * (n * a) ≤ x.length) :
    genAll r n a (x ++ y) = genAll r n a x := by
  rw [← genAll_take n a r x.length (x ++ y) h, List.take_left]
theorem colA_spec {K fuel : ℕ} (hK : 1 ≤ K) (hKf : K ≤ fuel) :
    K < 2 ^ colA K fuel ∧ 2 ^ colA K fuel ≤ 2 * K ∧ colA K fuel ≤ K := by
  unfold colA
  rw [min_eq_left hKf]
  have h1 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (2 * K)
  have h2 := Nat.pow_log_le_self 2 (show 2 * K ≠ 0 by omega)
  refine ⟨?_, h2, ?_⟩
  · rw [pow_succ] at h1; omega
  · have hK2 : 2 * K < 2 ^ (K + 1) := by
      have := Nat.lt_two_pow_self (n := K); rw [pow_succ]; omega
    have := Nat.log_lt_of_lt_pow (show 2 * K ≠ 0 by omega) hK2
    omega
theorem col_eq (q K n fuel : ℕ) (cs : List Bool) (hg : guard q K n fuel = true) :
    col (q, K, n, fuel, cs) = genAll (colR q K n fuel) n (colA K fuel) (cs.take fuel) := by
  unfold guard at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hg
  unfold col
  simp only
  rw [if_pos (by unfold guard; simp [h1, h2, h3, h4, h5]), minU_eq, minU_eq, min_eq_left h3,
    min_eq_left h4, ostep_iter]
  simp
end CoordBoundaries.Throughput.M2.CC
end
section
namespace CoordBoundaries.Throughput.M2.CW
open Alg
abbrev WIn := ℕ × ℕ × ℕ × List ℕ × LInst
abbrev Key := ℕ × ℕ × List ℕ
abbrev St := Key × LSched
def rC (x : WIn) (j : ℕ) : ℕ := max (job x.2.2.2.2 j).2.1 x.2.1
def dC (x : WIn) (j : ℕ) : ℕ := min (min (job x.2.2.2.2 j).2.2 x.2.2.1) x.1
def pJ (x : WIn) (j : ℕ) : ℕ := (job x.2.2.2.2 j).1
def startK (x : WIn) (k : Key) (j i : ℕ) : ℕ :=
  max (if i = k.1 then k.2.1 else x.2.1) (rC x j)
def okK (x : WIn) (k : Key) (j i : ℕ) : Bool :=
  !(decide (j ∈ k.2.2)) && decide (k.1 ≤ i) && decide (i < x.2.2.2.2.1) &&
    decide (startK x k j i + pJ x j ≤ dC x j)
def newS (x : WIn) (k : Key) (j : ℕ) : List ℕ :=
  x.2.2.2.1.filter (fun y => decide (y ∈ k.2.2) || decide (y = j))
def newK (x : WIn) (k : Key) (j i : ℕ) : Key := (i, startK x k j i + pJ x j, newS x k j)
def trL (x : WIn) (st : St) (j i : ℕ) : List St :=
  if okK x st.1 j i then [(newK x st.1 j i, st.2 ++ [(j, i, startK x st.1 j i)])] else []
def succs (x : WIn) (st : St) : List St :=
  x.2.2.2.1.flatMap (fun j => (List.range x.2.2.2.1.length).flatMap (fun i => trL x st j i))
def keyEq (a b : St) : Bool := decide (a.1 = b.1)
def stepL (x : WIn) (lay : List St) : List St :=
  (lay.flatMap (succs x)).eraseDupsBy keyEq
def init (x : WIn) : List St := [((0, x.2.1, []), [])]
def layer (x : WIn) (k : ℕ) : List St := (stepL x)^[k] (init x)
def dflt : St := ((0, 0, []), [])
def witCore (x : WIn) : LSched := ((layer x x.2.2.2.1.length).headD dflt).2
def trim (x : WIn) : WIn := (x.1, x.2.1, x.2.2.1, x.2.2.2.1.take (Nat.log 2 x.1), x.2.2.2.2)
def wit (x : WIn) : LSched := witCore (trim x)
end CoordBoundaries.Throughput.M2.CW
end
section
namespace CoordBoundaries.Throughput.M2.CW
open Alg
def Inv (x : WIn) (k : ℕ) (st : St) : Prop :=
  (∀ e ∈ st.2, e.1 ∈ x.2.2.2.1 ∧ e.2.1 ≤ st.1.1 ∧ e.2.1 < x.2.2.2.2.1 ∧ rC x e.1 ≤ e.2.2 ∧
     e.2.2 + pJ x e.1 ≤ dC x e.1 ∧ (e.2.1 = st.1.1 → e.2.2 + pJ x e.1 ≤ st.1.2.1)) ∧
  st.2.Pairwise (fun e f => e.1 ≠ f.1 ∧ (e.2.1 = f.2.1 → e.2.2 + pJ x e.1 ≤ f.2.2)) ∧
  (∀ y ∈ x.2.2.2.1, y ∈ st.1.2.2 ↔ y ∈ st.2.map (·.1)) ∧
  st.1.2.2.Sublist x.2.2.2.1 ∧ st.2.length = k ∧ st.1.1 ≤ x.2.2.2.1.length ∧
  (st.1.2.1 = x.2.1 ∨ st.1.2.1 ≤ x.1)
theorem mem_trL {x : WIn} {st st' : St} {j i : ℕ} :
    st' ∈ trL x st j i ↔ okK x st.1 j i = true ∧
      st' = (newK x st.1 j i, st.2 ++ [(j, i, startK x st.1 j i)]) := by
  unfold trL
  split_ifs with h <;> simp [h]
theorem mem_succs {x : WIn} {st st' : St} :
    st' ∈ succs x st ↔ ∃ j ∈ x.2.2.2.1, ∃ i < x.2.2.2.1.length, okK x st.1 j i = true ∧
      st' = (newK x st.1 j i, st.2 ++ [(j, i, startK x st.1 j i)]) := by
  unfold succs
  simp only [List.mem_flatMap, List.mem_range, mem_trL]
theorem okK_iff (x : WIn) (k : Key) (j i : ℕ) :
    okK x k j i = true ↔ j ∉ k.2.2 ∧ k.1 ≤ i ∧ i < x.2.2.2.2.1 ∧
      startK x k j i + pJ x j ≤ dC x j := by
  unfold okK
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  tauto
theorem inv_init (x : WIn) : ∀ st ∈ init x, Inv x 0 st := by
  intro st hst
  simp only [init, List.mem_singleton] at hst
  subst hst
  refine ⟨by simp, by simp, ?_, List.nil_sublist _, rfl, Nat.zero_le _, Or.inl rfl⟩
  intro y _; simp
theorem inv_step {x : WIn} {k : ℕ} {st st' : St} (h : Inv x k st) (h' : st' ∈ succs x st) :
    Inv x (k + 1) st' := by
  obtain ⟨hE, hP, hS, hsub, hlen, hi, ht⟩ := h
  obtain ⟨j, hj, i, hil, hok, rfl⟩ := mem_succs.1 h'
  obtain ⟨hjS, hki, him, hfit⟩ := (okK_iff x st.1 j i).1 hok
  set s := startK x st.1 j i with hs
  have hsr : rC x j ≤ s := le_max_right _ _
  have hst : i = st.1.1 → st.1.2.1 ≤ s := by
    intro he; rw [hs]; unfold startK; rw [if_pos he]; exact le_max_left _ _
  have hjnot : j ∉ st.2.map (·.1) := fun hm => hjS ((hS j hj).2 hm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [newK]
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hE e he
      refine ⟨h1, le_trans h2 hki, h3, h4, h5, fun hei => ?_⟩
      have : e.2.1 = st.1.1 := le_antisymm h2 (hei ▸ hki)
      have := h6 this
      have := hst (hei.symm.trans ‹e.2.1 = st.1.1›)
      omega
    · exact ⟨hj, le_rfl, him, hsr, hfit, fun _ => le_rfl⟩
  · rw [List.pairwise_append]
    refine ⟨hP, List.pairwise_singleton _ _, fun e he f hf => ?_⟩
    rw [List.mem_singleton] at hf; subst hf
    refine ⟨fun heq => hjnot (by rw [← (show e.1 = j from heq)]; exact List.mem_map_of_mem he), fun hei => ?_⟩
    obtain ⟨-, h2, -, -, -, h6⟩ := hE e he
    have : e.2.1 = st.1.1 := le_antisymm h2 (hei ▸ hki)
    have h7 := h6 this
    have h8 := hst (hei.symm.trans this)
    simp only at h8 ⊢
    omega
  · intro y hy
    simp only [newK, newS, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.map_append,
      List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
    rw [← hS y hy]
    tauto
  · exact List.filter_sublist
  · simp [hlen]
  · exact le_of_lt hil
  · right
    show s + pJ x j ≤ x.1
    exact le_trans hfit (min_le_right _ _)
theorem inv_dedup {x : WIn} {k : ℕ} {l : List St} (h : ∀ st ∈ l, Inv x k st) :
    ∀ st ∈ l.eraseDupsBy keyEq, Inv x k st :=
  fun st hst => h st ((List.eraseDupsBy_sublist l).subset hst)
theorem nodup_keys (l : List St) : ((l.eraseDupsBy keyEq).map (·.1)).Nodup := by
  have hp := List.pairwise_eraseDupsBy (r := keyEq) l
  rw [List.Nodup, List.pairwise_map]
  refine hp.imp fun {a b} hab => ?_
  intro he
  simp [keyEq, he] at hab
theorem inv_layer (x : WIn) : ∀ k, ∀ st ∈ layer x k, Inv x k st := by
  intro k
  induction k with
  | zero => exact inv_init x
  | succ k ih =>
    intro st hst
    simp only [layer, Function.iterate_succ_apply'] at hst
    refine inv_dedup (l := (layer x k).flatMap (succs x)) ?_ st hst
    intro st' hst'
    obtain ⟨a, ha, ha'⟩ := List.mem_flatMap.1 hst'
    exact inv_step (ih a ha) ha'
theorem layer_succ (x : WIn) (k : ℕ) : layer x (k + 1) = stepL x (layer x k) := by
  simp only [layer, Function.iterate_succ_apply']
end CoordBoundaries.Throughput.M2.CW
end
section
namespace CoordBoundaries.Throughput.M2.CW
open Alg
theorem walk (x : WIn) : ∀ (seq : List (ℕ × ℕ × ℝ)) (k : ℕ) (st : St),
    (∃ y ∈ layer x k, y.1 = st.1) →
    (∀ a ∈ seq, a.1 ∈ x.2.2.2.1 ∧ a.1 ∉ st.1.2.2 ∧ a.2.1 < x.2.2.2.2.1 ∧
      a.2.1 < x.2.2.2.1.length ∧ (rC x a.1 : ℝ) ≤ a.2.2 ∧ a.2.2 + (pJ x a.1 : ℝ) ≤ (dC x a.1 : ℝ)) →
    (seq.map (·.1)).Nodup →
    seq.Chain' (fun a b => a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 + (pJ x a.1 : ℝ) ≤ b.2.2)) →
    (∀ a ∈ seq.head?, st.1.1 < a.2.1 ∨ (st.1.1 = a.2.1 ∧ (st.1.2.1 : ℝ) ≤ a.2.2)) →
    ∃ y, y ∈ layer x (k + seq.length) := by
  intro seq
  induction seq with
  | nil =>
    intro k st hy _ _ _ _
    obtain ⟨y, hy, -⟩ := hy
    exact ⟨y, by simpa using hy⟩
  | cons a rest ih =>
    intro k st hy hall hnd hch hhd
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6⟩ := hall a (List.mem_cons_self ..)
    have hhd' := hhd a (by simp)
    set s := startK x st.1 a.1 a.2.1 with hs
    have hsR : (s : ℝ) ≤ a.2.2 := by
      rw [hs]; unfold startK
      split_ifs with he
      · rcases hhd' with h | ⟨-, h⟩
        · omega
        · push_cast; exact max_le h hA5
      · have hlo : (x.2.1 : ℝ) ≤ rC x a.1 := by
          unfold rC; exact_mod_cast le_max_right _ _
        push_cast; exact max_le (le_trans hlo hA5) hA5
    have hki : st.1.1 ≤ a.2.1 := by
      rcases hhd' with h | ⟨h, -⟩ <;> omega
    have hfit : s + pJ x a.1 ≤ dC x a.1 := by
      have : ((s + pJ x a.1 : ℕ) : ℝ) ≤ (dC x a.1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hok : ∀ k' : Key, k' = st.1 → okK x k' a.1 a.2.1 = true := by
      rintro k' rfl; exact (okK_iff x _ _ _).2 ⟨hA2, hki, hA3, hfit⟩
    obtain ⟨y, hyl, hyk⟩ := hy
    set y' : St := (newK x y.1 a.1 a.2.1, y.2 ++ [(a.1, a.2.1, startK x y.1 a.1 a.2.1)]) with hy'
    have hy's : y' ∈ succs x y :=
      mem_succs.2 ⟨a.1, hA1, a.2.1, hA4, hok _ hyk, rfl⟩
    have hy'f : y' ∈ (layer x k).flatMap (succs x) := List.mem_flatMap.2 ⟨y, hyl, hy's⟩
    obtain ⟨z, hz, hzz⟩ := List.exists_mem_eraseDupsBy (r := keyEq) hy'f
    have hz' : z ∈ layer x (k + 1) := by rw [layer_succ]; exact hz
    have hzk : z.1 = newK x st.1 a.1 a.2.1 := by
      rcases hzz with h | h
      · rw [← h, hy', hyk]
      · simp only [keyEq, decide_eq_true_eq] at h; rw [← h, hy', hyk]
    set st' : St := (newK x st.1 a.1 a.2.1, st.2 ++ [(a.1, a.2.1, s)]) with hst'
    have hnd' := List.nodup_cons.1 (by rw [List.map_cons] at hnd; exact hnd)
    have hc1 : ∀ b ∈ rest, b.1 ∈ x.2.2.2.1 ∧ b.1 ∉ st'.1.2.2 ∧ b.2.1 < x.2.2.2.2.1 ∧
        b.2.1 < x.2.2.2.1.length ∧ (rC x b.1 : ℝ) ≤ b.2.2 ∧
        b.2.2 + (pJ x b.1 : ℝ) ≤ (dC x b.1 : ℝ) := by
      intro b hb
      obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ := hall b (List.mem_cons_of_mem _ hb)
      refine ⟨hB1, ?_, hB3, hB4, hB5, hB6⟩
      simp only [hst', newK, newS, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, not_and,
        not_or]
      intro _
      refine ⟨hB2, fun he => hnd'.1 ?_⟩
      rw [← he]; exact List.mem_map_of_mem hb
    have hc2 : ∀ b ∈ rest.head?, st'.1.1 < b.2.1 ∨ (st'.1.1 = b.2.1 ∧ (st'.1.2.1 : ℝ) ≤ b.2.2) := by
      intro b hb
      have hb' : rest.head? = some b := by simpa using hb
      cases rest with
      | nil => simp at hb'
      | cons b' rest' =>
        simp only [List.head?_cons, Option.some.injEq] at hb'
        subst hb'
        have hab := List.IsChain.rel hch
        simp only [hst', newK]
        rcases hab with h | ⟨h1, h2⟩
        · exact Or.inl h
        · right; refine ⟨h1, ?_⟩; push_cast; linarith
    obtain ⟨r, hr⟩ := ih (k + 1) st' ⟨z, hz', hzk⟩ hc1 hnd'.2 hch.tail hc2
    exact ⟨r, by rw [List.length_cons, show k + (rest.length + 1) = k + 1 + rest.length by omega]; exact hr⟩
end CoordBoundaries.Throughput.M2.CW
end


