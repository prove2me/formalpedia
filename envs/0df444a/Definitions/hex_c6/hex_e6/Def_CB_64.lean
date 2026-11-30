-- Prove2me | Definitions.hex_c6.hex_e6.Def_CB_64
-- name    : CB_64
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:17:02.443522+00:00
-- url     : https://prove2.me/theorems/c6e6b7c3-3f14-5288-86dd-f8dc56f2f6bd
-- title:
--   Coordinating Boundaries library, part 64
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LM1.Defs`, `Solutions.LM1.Lev`, `Solutions.LM1.Place`, `Solutions.LM1.Run`, `Solutions.LM1.Basic`, `Solutions.LM1.Ok`, `Solutions.LM1.Cand`, `Solutions.LM1.PT`, `Solutions.LM1.Main`, `Stub:CoordBoundaries.Throughput.LM.exists_cand` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_63`, `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_95.hex_82.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_EraseDupsBy
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_6f.hex_6f.Def_CB_63
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM1
open Alg LM
noncomputable def corP : ℕ × LInst → List ℕ := Classical.choose Struct.exists_cor
def K0 (k : ℕ) : ℕ := 4 * k ^ (k ^ 2 + 3)
theorem corP_spec : Struct.CorSpec (fun k I => corP (k, ofInst I)) K0 ∧
    ComputableInPolyTime corP (encPair encNat encL) (encList encNat) :=
  Classical.choose_spec Struct.exists_cor
def Tl (L : LInst) : ℕ := L.2.foldl (fun acc t => max acc t.2.2) 0
def plStep (T m b : ℕ) (L : LInst) (st : ℕ × Bool × List (ℕ × ℕ × ℕ)) (j : ℕ) :
    ℕ × Bool × List (ℕ × ℕ × ℕ) :=
  if st.2.1 then
    if max st.1 ((job L j).2.1 + st.1 / T * T) + (job L j).1 ≤ (job L j).2.2 + st.1 / T * T ∧
        max st.1 ((job L j).2.1 + st.1 / T * T) + (job L j).1 ≤ b ∧ st.1 / T < m then
      (max st.1 ((job L j).2.1 + st.1 / T * T) + (job L j).1, true,
        st.2.2 ++ [(j, max st.1 ((job L j).2.1 + st.1 / T * T), st.1 / T)])
    else if (job L j).2.1 + (job L j).1 ≤ (job L j).2.2 ∧
        (job L j).2.1 + (st.1 / T + 1) * T + (job L j).1 ≤ b ∧ st.1 / T + 1 < m then
      ((job L j).2.1 + (st.1 / T + 1) * T + (job L j).1, true,
        st.2.2 ++ [(j, (job L j).2.1 + (st.1 / T + 1) * T, st.1 / T + 1)])
    else (st.1, false, st.2.2)
  else st
def place (T m a b : ℕ) (L : LInst) (s : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (s.foldl (plStep T m b L) (a, true, [])).2.2
def levStep (n fuel : ℕ) (lev : List (List ℕ)) : List (List ℕ) :=
  (lev.flatMap fun s => (List.range n).map fun j => s ++ [j]).take fuel
def lev (n fuel K : ℕ) : List (List ℕ) := (levStep n fuel)^[K] [[]]
def blocks (pts : List ℕ) : List (ℕ × ℕ) := pts.zip pts.tail
def fold (T : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ := (x.1, x.2.1 - x.2.2 * T)
def candRaw (pts : List ℕ) (K fuel : ℕ) (L : LInst) : List (ℕ × ℕ) :=
  (blocks pts).flatMap fun ab => (lev L.2.length fuel K).flatMap fun s =>
    (place (Tl L) L.1 ab.1 ab.2 L s).map (fold (Tl L))
noncomputable def candL (x : ℕ × ℕ × ℕ × LInst) : List (ℕ × ℕ) :=
  (candRaw (corP (x.1, x.2.2.2)) x.2.1 x.2.2.1 x.2.2.2).eraseDupsBy fun a b => decide (a = b)
end CoordBoundaries.Throughput.LM1
end
section
open Classical
namespace CoordBoundaries.Throughput.LM1
open Alg LM
theorem lev_succ (n fuel K : ℕ) : lev n fuel (K + 1) = levStep n fuel (lev n fuel K) := by
  unfold lev; rw [Function.iterate_succ_apply']
theorem lev_mem {n fuel K : ℕ} {s : List ℕ} (h : s ∈ lev n fuel K) :
    s.length = K ∧ ∀ j ∈ s, j < n := by
  induction K generalizing s with
  | zero => simp [lev] at h; subst h; simp
  | succ K ih =>
    rw [lev_succ] at h
    unfold levStep at h
    have h' := List.mem_of_mem_take h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h'
    obtain ⟨s', hs', j, hj, rfl⟩ := h'
    obtain ⟨h1, h2⟩ := ih hs'
    refine ⟨by simp [h1], fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h2 x hx
    · exact hj
theorem lev_length_le (n fuel K : ℕ) : (lev n fuel K).length ≤ n ^ K := by
  induction K with
  | zero => simp [lev]
  | succ K ih =>
    rw [lev_succ]; unfold levStep
    refine (List.length_take_le' _ _).trans ?_
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [pow_succ]; exact Nat.mul_le_mul_right _ ih
theorem lev_complete {n fuel K : ℕ} (hn : 1 ≤ n) (hf : n ^ K ≤ fuel) :
    (lev n fuel K).length = n ^ K ∧
      ∀ s : List ℕ, s.length = K → (∀ j ∈ s, j < n) → s ∈ lev n fuel K := by
  induction K with
  | zero =>
    refine ⟨by simp [lev], fun s hs _ => ?_⟩
    simp [lev, List.length_eq_zero_iff.mp hs]
  | succ K ih =>
    have hf' : n ^ K ≤ fuel := le_trans (Nat.pow_le_pow_right hn (Nat.le_succ K)) hf
    obtain ⟨ih1, ih2⟩ := ih hf'
    have hlen : ((lev n fuel K).flatMap (fun s => (List.range n).map fun j => s ++ [j])).length =
        n ^ (K + 1) := by
      rw [List.length_flatMap]
      simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, ih1, pow_succ]
    rw [lev_succ]; unfold levStep
    rw [List.take_of_length_le (by rw [hlen]; exact hf)]
    refine ⟨hlen, fun s hs hsn => ?_⟩
    obtain ⟨s', j, rfl⟩ : ∃ s' j, s = s' ++ [j] := by
      rcases List.eq_nil_or_concat s with h | ⟨s', j, h⟩
      · subst h; simp at hs
      · exact ⟨s', j, by simpa using h⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨s', ih2 s' (by simpa using hs) (fun x hx => hsn x (by simp [hx])), j,
      hsn j (by simp), rfl⟩
end CoordBoundaries.Throughput.LM1
end
section
open Classical
namespace CoordBoundaries.Throughput.LM1
open Alg LM
def Ent (T m b : ℕ) (L : LInst) (x : ℕ × ℕ × ℕ) : Prop :=
  (job L x.1).2.1 + x.2.2 * T ≤ x.2.1 ∧ x.2.1 + (job L x.1).1 ≤ (job L x.1).2.2 + x.2.2 * T ∧
    x.2.1 + (job L x.1).1 ≤ b ∧ x.2.2 < m
theorem plStep_acc (T m b : ℕ) (L : LInst) (st : ℕ × Bool × List (ℕ × ℕ × ℕ)) (j : ℕ) :
    ∃ l : List (ℕ × ℕ × ℕ), (plStep T m b L st j).2.2 = st.2.2 ++ l ∧
      ∀ x ∈ l, x.1 = j ∧ Ent T m b L x := by
  unfold plStep
  split_ifs with h0 hA hB
  · refine ⟨_, rfl, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx; subst hx
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · refine ⟨_, rfl, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx; subst hx
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[], by simp, by simp⟩
theorem foldl_acc (T m b : ℕ) (L : LInst) :
    ∀ (s : List ℕ) (st : ℕ × Bool × List (ℕ × ℕ × ℕ)), ∃ l : List (ℕ × ℕ × ℕ),
      (s.foldl (plStep T m b L) st).2.2 = st.2.2 ++ l ∧ l.length ≤ s.length ∧
      ∀ x ∈ l, x.1 ∈ s ∧ Ent T m b L x
  | [], st => ⟨[], by simp, by simp, by simp⟩
  | j :: s, st => by
    obtain ⟨l1, h1, h1'⟩ := plStep_acc T m b L st j
    obtain ⟨l2, h2, h2l, h2'⟩ := foldl_acc T m b L s (plStep T m b L st j)
    have hl1 : l1.length ≤ 1 := by
      unfold plStep at h1; split_ifs at h1 <;> simp at h1 <;> subst h1 <;> simp
    refine ⟨l1 ++ l2, by rw [List.foldl_cons, h2, h1, List.append_assoc], ?_, fun x hx => ?_⟩
    · simp only [List.length_append, List.length_cons]; omega
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨rfl, he⟩ := h1' x hx; exact ⟨List.mem_cons_self, he⟩
    · obtain ⟨hm, he⟩ := h2' x hx; exact ⟨List.mem_cons_of_mem _ hm, he⟩
theorem place_entries (T m a b : ℕ) (L : LInst) (s : List ℕ) :
    (place T m a b L s).length ≤ s.length ∧
      ∀ x ∈ place T m a b L s, x.1 ∈ s ∧ Ent T m b L x := by
  obtain ⟨l, h, hl, h'⟩ := foldl_acc T m b L s (a, true, [])
  unfold place; rw [h]
  exact ⟨by simpa using hl, fun x hx => h' x (by simpa using hx)⟩
theorem plStep_ok (T m b : ℕ) (L : LInst) (j cur : ℕ) (acc : List (ℕ × ℕ × ℕ))
    (hT : 1 ≤ T) (hp : 1 ≤ (job L j).1) (hdT : (job L j).2.2 ≤ T) (i0 s : ℕ) (hi0 : i0 < m)
    (h1 : (job L j).2.1 + i0 * T ≤ s) (h2 : s + (job L j).1 ≤ (job L j).2.2 + i0 * T)
    (hb : s + (job L j).1 ≤ b) (hcur : cur ≤ s) :
    ∃ s' i', plStep T m b L (cur, true, acc) j = (s' + (job L j).1, true, acc ++ [(j, s', i')]) ∧
      cur ≤ s' ∧ s' ≤ s := by
  unfold plStep
  simp only [if_true]
  generalize (job L j).1 = p at *
  generalize (job L j).2.1 = r at *
  generalize (job L j).2.2 = d at *
  have hdm := Nat.div_add_mod cur T
  have hml := Nat.mod_lt cur (show 0 < T by omega)
  have f1 : cur / T * T ≤ cur := Nat.div_mul_le_self cur T
  have f2 : cur < cur / T * T + T := by
    rw [Nat.mul_comm] at f1 ⊢; omega
  have hs1 : (cur / T + 1) * T = cur / T * T + T := by rw [add_mul, one_mul]
  have hle : cur / T ≤ i0 := by
    by_contra hc
    have h3 : i0 * T + T ≤ cur / T * T := by
      have := Nat.mul_le_mul_right T (show i0 + 1 ≤ cur / T by omega)
      simpa [add_mul] using this
    clear hdm hml hs1
    generalize i0 * T = B at *
    generalize cur / T * T = A at *
    omega
  rw [hs1]
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at f1 f2 ⊢
    generalize i0 * T = B at *
    have hA : max cur (r + B) + p ≤ d + B ∧ max cur (r + B) + p ≤ b ∧ i0 < m := by
      refine ⟨?_, ?_, hi0⟩ <;> omega
    rw [if_pos hA]
    exact ⟨_, _, rfl, le_max_left _ _, by omega⟩
  · have hmul := Nat.mul_le_mul_right T (show cur / T + 1 ≤ i0 by omega)
    rw [hs1] at hmul
    generalize cur / T * T = A at *
    generalize i0 * T = B at *
    split_ifs with hA hB
    · exact ⟨_, _, rfl, le_max_left _ _, by omega⟩
    · exact ⟨_, _, rfl, by omega, by omega⟩
    · exfalso; apply hB; refine ⟨?_, ?_, by omega⟩ <;> omega
end CoordBoundaries.Throughput.LM1
end
section
open Classical
namespace CoordBoundaries.Throughput.LM1
open Alg LM
theorem place_run (T m b : ℕ) (L : LInst) (st : ℕ → ℕ) (hT : 1 ≤ T) :
    ∀ (js : List ℕ) (cur : ℕ) (acc : List (ℕ × ℕ × ℕ)),
    (∀ x ∈ js, 1 ≤ (job L x).1 ∧ (job L x).2.2 ≤ T ∧ ∃ i0 < m, (job L x).2.1 + i0 * T ≤ st x ∧
        st x + (job L x).1 ≤ (job L x).2.2 + i0 * T ∧ st x + (job L x).1 ≤ b) →
    js.Pairwise (fun x y => st x + (job L x).1 ≤ st y) → (∀ x ∈ js, cur ≤ st x) →
    ∃ cur' l, js.foldl (plStep T m b L) (cur, true, acc) = (cur', true, acc ++ l) ∧
      l.map Prod.fst = js ∧ (∀ x ∈ l, cur ≤ x.2.1) ∧
      l.Pairwise (fun x y => x.2.1 + (job L x.1).1 ≤ y.2.1)
  | [], cur, acc, _, _, _ => ⟨cur, [], by simp, by simp, by simp, by simp⟩
  | j :: rest, cur, acc, hc, hpw, hcur => by
    obtain ⟨hp, hdT, i0, hi0, h1, h2, hb⟩ := hc j List.mem_cons_self
    obtain ⟨s', i', heq, hs1, hs2⟩ :=
      plStep_ok T m b L j cur acc hT hp hdT i0 (st j) hi0 h1 h2 hb (hcur j List.mem_cons_self)
    rw [List.pairwise_cons] at hpw
    obtain ⟨cur'', l', hf, hmap, hge, hpw'⟩ := place_run T m b L st hT rest (s' + (job L j).1)
      (acc ++ [(j, s', i')]) (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hpw.2
      (fun y hy => le_trans (by omega) (hpw.1 y hy))
    refine ⟨cur'', (j, s', i') :: l', ?_, by simp [hmap], ?_, ?_⟩
    · rw [List.foldl_cons, heq, hf]; simp
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hs1
      · exact le_trans (by omega) (hge x hx)
    · exact List.pairwise_cons.2 ⟨fun y hy => hge y hy, hpw'⟩
end CoordBoundaries.Throughput.LM1
end
section
open Classical
namespace CoordBoundaries.Throughput.LM1
open Alg LM
theorem foldl_max_le : ∀ (l : List (ℕ × ℕ × ℕ)) (a M : ℕ), a ≤ M → (∀ t ∈ l, t.2.2 ≤ M) →
    l.foldl (fun acc t => max acc t.2.2) a ≤ M
  | [], a, M, ha, _ => ha
  | t :: l, a, M, ha, h => foldl_max_le l _ M (max_le ha (h t List.mem_cons_self))
      (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
theorem le_foldl_max : ∀ (l : List (ℕ × ℕ × ℕ)) (a : ℕ),
    a ≤ l.foldl (fun acc t => max acc t.2.2) a ∧ ∀ t ∈ l, t.2.2 ≤ l.foldl (fun acc t => max acc t.2.2) a
  | [], a => ⟨le_rfl, by simp⟩
  | t :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max a t.2.2)
    refine ⟨le_trans (le_max_left _ _) h1, fun t' ht' => ?_⟩
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact le_trans (le_max_right _ _) h1
    · exact h2 t' ht'
theorem ofInst_len (I : Instance) : (ofInst I).2.length = I.n := by simp [ofInst]
theorem job_ofInst (I : Instance) (j : Fin I.n) : job (ofInst I) j = (I.p j, I.r j, I.d j) := by
  unfold job ofInst
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
theorem Tl_ofInst (I : Instance) : Tl (ofInst I) = I.T := by
  apply le_antisymm
  · apply foldl_max_le _ _ _ (Nat.zero_le _)
    intro t ht
    simp only [ofInst, List.mem_ofFn] at ht
    obtain ⟨j, rfl⟩ := ht
    exact Finset.le_sup (f := I.d) (Finset.mem_univ j)
  · unfold Instance.T
    refine Finset.sup_le fun j _ => ?_
    exact (le_foldl_max _ 0).2 (I.p j, I.r j, I.d j) (by simp only [ofInst, List.mem_ofFn]; exact ⟨j, rfl⟩)
end CoordBoundaries.Throughput.LM1
end
section
open Classical
namespace CoordBoundaries.Throughput.LM1
open Alg LM
theorem mem_candRaw {pts : List ℕ} {K fuel : ℕ} {L : LInst} {e : ℕ × ℕ}
    (h : e ∈ candRaw pts K fuel L) :
    e.1 < L.2.length ∧ (job L e.1).2.1 ≤ e.2 ∧ e.2 + (job L e.1).1 ≤ (job L e.1).2.2 := by
  unfold candRaw at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨ab, -, s, hs, x, hx, rfl⟩ := h
  obtain ⟨-, hx'⟩ := place_entries (Tl L) L.1 ab.1 ab.2 L s
  obtain ⟨hxs, h1, h2, -, -⟩ := hx' x hx
  have := (lev_mem hs).2 x.1 hxs
  unfold fold; simp only
  refine ⟨this, ?_, ?_⟩
  · generalize x.2.2 * Tl L = A at *; omega
  · generalize x.2.2 * Tl L = A at *; omega
theorem candL_ok (x : ℕ × ℕ × ℕ × LInst) : CandOK x.2.2.2 (candL x) := by
  refine ⟨List.nodup_eraseDupsBy_eq _, fun e he => ?_⟩
  exact mem_candRaw (List.mem_eraseDupsBy_eq.1 he)
theorem candRaw_length (pts : List ℕ) (K fuel : ℕ) (L : LInst) :
    (candRaw pts K fuel L).length ≤ (pts.length - 1) * (L.2.length ^ K * K) := by
  unfold candRaw
  rw [List.length_flatMap]
  have hb : (blocks pts).length = pts.length - 1 := by
    simp [blocks, List.length_zip, List.length_tail]
  rw [← hb]
  refine (List.sum_le_card_nsmul _ (L.2.length ^ K * K) fun y hy => ?_).trans (by simp)
  simp only [List.mem_map] at hy
  obtain ⟨ab, -, rfl⟩ := hy
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ K fun y hy => ?_).trans ?_
  · simp only [List.mem_map] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    rw [List.length_map]
    exact ((place_entries _ _ _ _ _ s).1).trans (lev_mem hs).1.le
  · simp only [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (lev_length_le _ _ _)
theorem candL_length (x : ℕ × ℕ × ℕ × LInst) :
    (candL x).length ≤ ((corP (x.1, x.2.2.2)).length - 1) * (x.2.2.2.2.length ^ x.2.1 * x.2.1) :=
  (List.eraseDupsBy_sublist _).length_le.trans (candRaw_length _ _ _ _)
end CoordBoundaries.Throughput.LM1
end
section
open Classical
namespace CoordBoundaries.Throughput.LM1
open Alg LM Struct
theorem isSome_eq {α : Type} {o : Option α} (d : α) (h : o.isSome) : o = some (o.getD d) := by
  cases o <;> simp_all
theorem mem_blocks (pts : List ℕ) (a : ℕ) (ha : a + 1 < pts.length) :
    (pts.getD a 0, pts.getD (a + 1) 0) ∈ blocks pts := by
  unfold blocks
  rw [List.mem_iff_getElem]
  refine ⟨a, by simp [List.length_zip, List.length_tail]; omega, ?_⟩
  rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ha]
  simp
theorem getD_mono {pts : List ℕ} (h : pts.Pairwise (· < ·)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < pts.length) : pts.getD i 0 ≤ pts.getD j 0 := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
    exact (List.pairwise_iff_getElem.1 h i j (by omega) hj hlt).le
theorem cand_main (k : ℕ) (I : Instance) (hk : 12 ≤ k) (hI : I.Valid) (hopt : k ^ 3 ≤ OPT I)
    (fuel : ℕ) (hfuel : I.n ^ K0 k ≤ fuel) :
    ((corP (k, ofInst I)).length - 1 ≤ I.n) ∧ 1 ≤ I.n ∧
    ∃ S : List (ℕ × ℕ), (∀ x ∈ S, x ∈ candL (k, K0 k, fuel, ofInst I)) ∧ (S.map Prod.fst).Nodup ∧
      (∀ t, ((S.filter fun x => decide (x.2 ≤ t ∧ t < x.2 + (job (ofInst I) x.1).1)).length) ≤ I.m) ∧
      (1 - 6 / (k : ℝ)) * (OPT I : ℝ) ≤ S.length := by
  obtain ⟨hpts, σ, hσf, hσ6, hblk, hK0, hnb⟩ := corP_spec.1 k hk I hI hopt
  simp only at hpts hblk hK0 hnb
  set pts := corP (k, ofInst I) with hpts_def
  set L := ofInst I with hL
  have hTl : Tl L = I.T := Tl_ofInst I
  have hσpos : 0 < (lineJobs σ).card := by
    have hk' : (0 : ℝ) < 1 - 6 / (k : ℝ) := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hO : (0 : ℝ) < OPT I := by
      have : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast (show 0 < OPT I by omega)
    have := lt_of_lt_of_le (mul_pos hk' hO) hσ6
    exact_mod_cast this
  obtain ⟨j0, -⟩ := Finset.card_pos.1 hσpos
  have hn1 : 1 ≤ I.n := by have := j0.2; omega
  have hcardn : (lineJobs σ).card ≤ I.n := by
    simpa using Finset.card_le_univ (lineJobs σ)
  have hnbn : pts.length - 1 ≤ I.n := by
    have : k * (pts.length - 1) ≤ 4 * I.n := by unfold numBlocks at hnb; omega
    nlinarith
  refine ⟨hnbn, hn1, ?_⟩
  have hT1 : 1 ≤ I.T := by
    have := hI j0
    exact le_trans (by omega) (Finset.le_sup (f := I.d) (Finset.mem_univ j0))
  have hdT : ∀ j : Fin I.n, I.d j ≤ I.T := fun j => by
    exact Finset.le_sup (f := I.d) (Finset.mem_univ j)
  have hex : ∀ j : Fin I.n, ∃ a : ℕ, ∀ s, σ j = some s → a + 1 < pts.length ∧
      InBlock I j s (pts.getD a 0) (pts.getD (a + 1) 0) := by
    intro j
    cases h : σ j with
    | none => exact ⟨0, by simp⟩
    | some s =>
      obtain ⟨a, ha⟩ := hblk j s h
      exact ⟨a, fun s' hs' => by cases hs'; exact ha⟩
  choose aOf haOf using hex
  let st : ℕ → ℕ := fun x => if h : x < I.n then (σ ⟨x, h⟩).getD 0 else 0
  have hst : ∀ j : Fin I.n, (σ j).isSome → σ j = some (st j) := by
    intro j hj; simp only [st, dif_pos j.2]; exact isSome_eq 0 hj
  let Jset : ℕ → Finset (Fin I.n) := fun a =>
    Finset.univ.filter fun j => (σ j).isSome ∧ aOf j = a
  let js : ℕ → List ℕ := fun a =>
    ((Jset a).toList.map Fin.val).mergeSort (fun x y => decide (st x ≤ st y))
  have hjs_mem : ∀ a x, x ∈ js a ↔ ∃ j : Fin I.n, (σ j).isSome ∧ aOf j = a ∧ j.val = x := by
    intro a x
    simp only [js, List.mem_mergeSort, List.mem_map, Finset.mem_toList, Jset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, h3⟩; exact ⟨j, h1, h2, h3⟩
    · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, ⟨h1, h2⟩, h3⟩
  have hjs_nodup : ∀ a, (js a).Nodup := by
    intro a
    refine (List.mergeSort_perm _ _).nodup_iff.2 ?_
    exact (Finset.nodup_toList _).map Fin.val_injective
  have hjs_len : ∀ a, a + 1 < pts.length → (js a).length ≤ K0 k := by
    intro a ha
    have h1 : (js a).length = (Jset a).card := by
      simp [js, List.length_mergeSort]
    rw [h1]
    refine le_trans (Finset.card_le_card ?_) (hK0 a ha)
    intro j hj
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [jobsIn, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨st j, hst j hj.1, ?_⟩
    have := (haOf j (st j) (hst j hj.1)).2
    rw [hj.2] at this; exact this
  have hjob : ∀ a x, x ∈ js a → ∃ j : Fin I.n, j.val = x ∧ σ j = some (st x) ∧ aOf j = a ∧
      job L x = (I.p j, I.r j, I.d j) := by
    intro a x hx
    obtain ⟨j, h1, h2, rfl⟩ := (hjs_mem a x).1 hx
    exact ⟨j, rfl, hst j h1, h2, job_ofInst I j⟩
  have hjs_sorted : ∀ a, (js a).Pairwise (fun x y => st x + (job L x).1 ≤ st y) := by
    intro a
    have hs := List.pairwise_mergeSort (le := fun x y => decide (st x ≤ st y))
      (fun x y z h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      ((Jset a).toList.map Fin.val)
    have hnd := hjs_nodup a
    rw [List.nodup_iff_pairwise_ne] at hnd
    refine (hs.and hnd).imp_of_mem fun {x y} hx hy ⟨hxy, hne⟩ => ?_
    simp only [decide_eq_true_eq] at hxy
    obtain ⟨j, rfl, hj1, -, hj3⟩ := hjob a _ hx
    obtain ⟨j', rfl, hj1', -, -⟩ := hjob a _ hy
    have hne' : j ≠ j' := fun h => hne (by rw [h])
    rw [hj3]; simp only
    rcases hσf.2 j j' _ _ hne' hj1 hj1' with h | h
    · exact h
    · have := (hI j').1; omega
  have hTL : Tl L = I.T := hTl
  let out : ℕ → List (ℕ × ℕ × ℕ) := fun a =>
    place (Tl L) L.1 (pts.getD a 0) (pts.getD (a + 1) 0) L (js a)
  have hrun : ∀ a, a + 1 < pts.length → ∃ cur',
      (js a).foldl (plStep (Tl L) L.1 (pts.getD (a + 1) 0) L) (pts.getD a 0, true, []) =
        (cur', true, out a) ∧ (out a).map Prod.fst = js a ∧ (∀ x ∈ out a, pts.getD a 0 ≤ x.2.1) ∧
      (out a).Pairwise (fun x y => x.2.1 + (job L x.1).1 ≤ y.2.1) := by
    intro a ha
    have hyp : ∀ x ∈ js a, 1 ≤ (job L x).1 ∧ (job L x).2.2 ≤ Tl L ∧ ∃ i0 < L.1,
        (job L x).2.1 + i0 * Tl L ≤ st x ∧ st x + (job L x).1 ≤ (job L x).2.2 + i0 * Tl L ∧
        st x + (job L x).1 ≤ pts.getD (a + 1) 0 := by
      intro x hx
      obtain ⟨j, rfl, h1, h2, h3⟩ := hjob a _ hx
      rw [h3, hTL]; simp only
      obtain ⟨i, hi, hi1, hi2⟩ := hσf.1 j _ h1
      have hb := (haOf j _ h1).2
      rw [h2] at hb
      refine ⟨(hI j).1, hdT j, i, hi, by omega, by omega, hb.2⟩
    have hcur : ∀ x ∈ js a, pts.getD a 0 ≤ st x := by
      intro x hx
      obtain ⟨j, rfl, h1, h2, -⟩ := hjob a _ hx
      have hb := (haOf j _ h1).2
      rw [h2] at hb; exact hb.1
    obtain ⟨cur', l, hf, hmap, hge, hpw⟩ := place_run (Tl L) L.1 (pts.getD (a + 1) 0) L st
      (by rw [hTL]; exact hT1) (js a) (pts.getD a 0) [] hyp (hjs_sorted a) hcur
    have hout : out a = l := by
      simp only [out, place]; rw [hf]; simp
    rw [hout]
    exact ⟨cur', by rw [hf]; simp, hmap, hge, hpw⟩
  have hmem : ∀ a, a + 1 < pts.length → ∀ y ∈ out a,
      fold (Tl L) y ∈ candL (k, K0 k, fuel, L) := by
    intro a ha y hy
    obtain ⟨cur', hf, -, -, -⟩ := hrun a ha
    set pad := js a ++ List.replicate (K0 k - (js a).length) 0 with hpad
    have hlenL : L.2.length = I.n := ofInst_len I
    have hpadlev : pad ∈ lev L.2.length fuel (K0 k) := by
      rw [hlenL]
      refine (lev_complete hn1 hfuel).2 pad ?_ ?_
      · have := hjs_len a ha; simp [hpad]; omega
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨j, rfl, -⟩ := hjob a _ hx; exact j.2
        · rw [List.eq_of_mem_replicate hx]; omega
    have hyp : y ∈ place (Tl L) L.1 (pts.getD a 0) (pts.getD (a + 1) 0) L pad := by
      unfold place
      rw [hpad, List.foldl_append, hf]
      obtain ⟨l2, h2, -, -⟩ := foldl_acc (Tl L) L.1 (pts.getD (a + 1) 0) L
        (List.replicate (K0 k - (js a).length) 0) (cur', true, out a)
      rw [h2]; exact List.mem_append_left _ hy
    show fold (Tl L) y ∈ (candRaw (corP (k, L)) (K0 k) fuel L).eraseDupsBy _
    rw [List.mem_eraseDupsBy_eq]
    unfold candRaw
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨_, mem_blocks pts a ha, pad, hpadlev, y, hyp, rfl⟩
  have hentS : ∀ a, a + 1 < pts.length → ∀ x ∈ out a, Ent (Tl L) L.1 (pts.getD (a + 1) 0) L x :=
    fun a _ x hx => ((place_entries _ _ _ _ _ _).2 x hx).2
  let S3 := (List.range (pts.length - 1)).flatMap out
  refine ⟨S3.map (fold (Tl L)), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_map, S3, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨y, ⟨a, ha, hy⟩, rfl⟩ := hx
    exact hmem a (by omega) y hy
  have hfstS : (S3.map (fold (Tl L))).map Prod.fst = (List.range (pts.length - 1)).flatMap js := by
    rw [List.map_map, List.map_flatMap]
    refine List.flatMap_congr fun a ha => ?_
    obtain ⟨-, -, hmap, -, -⟩ := hrun a (by simp at ha; omega)
    rw [← hmap]; rfl
  have hnd : ((List.range (pts.length - 1)).flatMap js).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => hjs_nodup a, List.pairwise_lt_range.imp fun {a b} hab => ?_⟩
    refine List.disjoint_left.2 fun {x} hxa hxb => ?_
    obtain ⟨j, -, hj2, rfl⟩ := (hjs_mem a x).1 hxa
    obtain ⟨j', -, hj2', hjj⟩ := (hjs_mem b _).1 hxb
    have : j' = j := Fin.ext hjj
    subst this; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hfstS]; exact hnd
  · intro t
    rw [List.filter_map, List.length_map]
    have hpwS3 : S3.Pairwise (fun x y => x.2.1 + (job L x.1).1 ≤ y.2.1) := by
      rw [List.pairwise_flatMap]
      refine ⟨fun a ha => (hrun a (by simp at ha; omega)).choose_spec.2.2.2, ?_⟩
      refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab x hx y hy => ?_
      simp only [List.mem_range] at ha hb
      have h1 := (hentS a (by omega) x hx).2.2.1
      have h2 := (hrun b (by omega)).choose_spec.2.2.1 y hy
      have h3 := getD_mono hpts.1 (show a + 1 ≤ b by omega) (show b < pts.length by omega)
      omega
    have hentAll : ∀ x ∈ S3, (job L x.1).2.1 + x.2.2 * Tl L ≤ x.2.1 ∧ x.2.2 < L.1 := by
      intro x hx
      simp only [S3, List.mem_flatMap, List.mem_range] at hx
      obtain ⟨a, ha, hx⟩ := hx
      have := hentS a (by omega) x hx
      exact ⟨this.1, this.2.2.2⟩
    set F := S3.filter ((fun x => decide (x.2 ≤ t ∧ t < x.2 + (job (ofInst I) x.1).1)) ∘ fold (Tl L))
      with hFdef
    have hF : F.Pairwise (fun x y => x.2.2 ≠ y.2.2) := by
      refine (hpwS3.sublist List.filter_sublist).imp_of_mem fun {x y} hx hy hxy heq => ?_
      rw [hFdef, List.mem_filter] at hx hy
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      simp only [Function.comp_apply] at hx2 hy2
      have hx3 := of_decide_eq_true hx2
      have hy3 := of_decide_eq_true hy2
      simp only [fold] at hx3 hy3
      rw [← hL] at hx3 hy3
      have e1 := (hentAll x hx1).1
      have e2 := (hentAll y hy1).1
      rw [heq] at hx3 e1
      clear hx2 hy2
      generalize y.2.2 * Tl L = A at *
      omega
    have hnodup : (F.map (·.2.2)).Nodup := List.pairwise_map.2 hF
    have hsub : (F.map (·.2.2)).toFinset ⊆ Finset.range I.m := by
      intro i hi
      simp only [List.mem_toFinset, List.mem_map] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      rw [hFdef, List.mem_filter] at hx
      exact Finset.mem_range.2 (hentAll x hx.1).2
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_range, List.length_map] at this
    exact this
  · have hlen : (S3.map (fold (Tl L))).length = (lineJobs σ).card := by
      rw [← List.length_map (f := Prod.fst), hfstS, ← List.toFinset_card_of_nodup hnd]
      have : ((List.range (pts.length - 1)).flatMap js).toFinset = (lineJobs σ).image Fin.val := by
        ext x
        simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨a, -, hx⟩
          obtain ⟨j, h1, -, rfl⟩ := (hjs_mem a x).1 hx
          exact ⟨j, by simp [lineJobs, h1], rfl⟩
        · rintro ⟨j, hj, rfl⟩
          have h1 : (σ j).isSome := by simpa [lineJobs] using hj
          have := (haOf j _ (hst j h1)).1
          exact ⟨aOf j, by omega, (hjs_mem _ _).2 ⟨j, h1, rfl, rfl⟩⟩
      rw [this, Finset.card_image_of_injective _ Fin.val_injective]
    rw [hlen]; exact hσ6
end CoordBoundaries.Throughput.LM1
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM1
open Alg LM
abbrev eT : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
abbrev eSt : (ℕ × Bool × List (ℕ × ℕ × ℕ)) ↪ List Bool := encPair encNat (encPair encBool (encList eT))
abbrev PIn := ℕ × ℕ × ℕ × ℕ × LInst × List ℕ
abbrev ePIn : PIn ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encL (encList encNat)))))
theorem len_encNat (a : ℕ) : (encNat a).length = Nat.size a := by
  simp [encNat_apply, Nat.size_eq_bits_len]
theorem elem_le {α : Type} (enc : α ↪ List Bool) (l : List α) (a : α) (h : a ∈ l) :
    (enc a).length ≤ (encList enc l).length :=
  SizedListEncoding.length_elem_le l a h
theorem encList_append' {α : Type} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  simp [length_encList]
theorem encList_single {α : Type} (enc : α ↪ List Bool) (a : α) :
    (encList enc [a]).length = 2 * (enc a).length + 1 := by
  simp [length_encList]
section
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem job_tidy {L : γ → LInst} {j : γ → ℕ} (hL : ComputableTidilyInPolyTime L enc encL)
    (hj : ComputableTidilyInPolyTime j enc encNat) :
    ComputableTidilyInPolyTime (fun x => job (L x) (j x)) enc eT := by
  unfold job
  exact ComputableTidilyInPolyTime.listGetD_binary _ (by fun_prop) hj
@[fun_prop] theorem max_tidy {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a enc encNat)
    (hb : ComputableTidilyInPolyTime b enc encNat) :
    ComputableTidilyInPolyTime (fun x => max (a x) (b x)) enc encNat := by
  have : (fun x => max (a x) (b x)) = fun x => if a x ≤ b x then b x else a x := by
    funext x; exact max_def _ _
  rw [this]; exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' ha hb) hb ha
@[fun_prop] theorem decide_and_tidy {P Q : γ → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : ComputableTidilyInPolyTime (fun x => decide (P x)) enc encBool)
    (hQ : ComputableTidilyInPolyTime (fun x => decide (Q x)) enc encBool) :
    ComputableTidilyInPolyTime (fun x => decide (P x ∧ Q x)) enc encBool := by
  simpa only [Bool.decide_and] using ComputableTidilyInPolyTime.bool_and' hP hQ
end
theorem Tl_tidy : ComputableTidilyInPolyTime Tl encL encNat := by
  unfold Tl
  refine ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (encA := eT) (encL := encList eT)
    (list := fun L : LInst => L.2) (init := fun _ => 0) (step := fun _ c t => max c t.2.2)
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun L => (encL L).length) ⟨PolyBounded.of_forall_le 1 1 (fun L => by nlinarith), ?_⟩
  intro L c t ht
  simp only [len_encNat]
  have h1 : Nat.size (max c t.2.2) ≤ Nat.size c + Nat.size t.2.2 := by
    rcases le_total c t.2.2 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have h2 := elem_le eT L.2 t ht
  have h3 : (eT t).length = 2 * Nat.size t.1 + 1 + (2 * Nat.size t.2.1 + 1 + Nat.size t.2.2) := by
    simp only [length_encPair, len_encNat]
  have h4 : (encL L).length = 2 * Nat.size L.1 + 1 + (encList eT L.2).length := by
    simp only [length_encPair, len_encNat]
  omega
abbrev QS := (PIn × (ℕ × Bool × List (ℕ × ℕ × ℕ))) × ℕ
abbrev eQS : QS ↪ List Bool := encPair (encPair ePIn eSt) encNat
open ComputableTidilyInPolyTime in
theorem plStep_tidy : ComputableTidilyInPolyTime
    (fun p : QS => plStep p.1.1.1 p.1.1.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2.1 p.1.2 p.2) eQS eSt := by
  have hT : ComputableTidilyInPolyTime (fun p : QS => p.1.1.1) eQS encNat := by fun_prop
  have hm : ComputableTidilyInPolyTime (fun p : QS => p.1.1.2.1) eQS encNat := by fun_prop
  have hb : ComputableTidilyInPolyTime (fun p : QS => p.1.1.2.2.2.1) eQS encNat := by fun_prop
  have hL : ComputableTidilyInPolyTime (fun p : QS => p.1.1.2.2.2.2.1) eQS encL := by fun_prop
  have hcur : ComputableTidilyInPolyTime (fun p : QS => p.1.2.1) eQS encNat := by fun_prop
  have hok : ComputableTidilyInPolyTime (fun p : QS => p.1.2.2.1) eQS encBool := by fun_prop
  have hacc : ComputableTidilyInPolyTime (fun p : QS => p.1.2.2.2) eQS (encList eT) := by fun_prop
  have hst : ComputableTidilyInPolyTime (fun p : QS => p.1.2) eQS eSt := by fun_prop
  have hj : ComputableTidilyInPolyTime (fun p : QS => p.2) eQS encNat := by fun_prop
  have hjob := job_tidy hL hj
  have hp := fst' hjob
  have hr := fst' (snd' hjob)
  have hd := snd' (snd' hjob)
  have hi := binary_div' hcur hT
  have hiT := binary_mul' hi hT
  have hsA := max_tidy hcur (binary_add' hr hiT)
  have hsAp := binary_add' hsA hp
  have hcA := decide_and_tidy (binary_le' hsAp (binary_add' hd hiT))
    (decide_and_tidy (binary_le' hsAp hb) (binary_lt' hi hm))
  have hresA := hsAp.prod ((const (encIn := eQS) (encMid := encBool) true).prod
    (listAppend' hacc (cons' (hj.prod (hsA.prod hi)) (const []))))
  have hi1 := binary_add' hi (const 1)
  have hi1T := binary_mul' hi1 hT
  have hsB := binary_add' hr hi1T
  have hsBp := binary_add' hsB hp
  have hcB := decide_and_tidy (binary_le' (binary_add' hr hp) hd)
    (decide_and_tidy (binary_le' hsBp hb) (binary_lt' hi1 hm))
  have hresB := hsBp.prod ((const (encIn := eQS) (encMid := encBool) true).prod
    (listAppend' hacc (cons' (hj.prod (hsB.prod hi1)) (const []))))
  have hresC := hcur.prod ((const (encIn := eQS) (encMid := encBool) false).prod hacc)
  unfold plStep
  exact cond hok (ite_decide hcA hresA (ite_decide hcB hresB hresC)) hst
theorem foldPl_tidy : ComputableTidilyInPolyTime
    (fun y : PIn => y.2.2.2.2.2.foldl (plStep y.1 y.2.1 y.2.2.2.1 y.2.2.2.2.1) (y.2.2.1, true, []))
    ePIn eSt := by
  refine ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat)
    (encL := encList encNat) (list := fun y : PIn => y.2.2.2.2.2) (init := fun y => (y.2.2.1, true, []))
    (step := fun y st j => plStep y.1 y.2.1 y.2.2.2.1 y.2.2.2.2.1 st j)
    (by fun_prop) ⟨by fun_prop, plStep_tidy, inferInstance, inferInstance⟩
    (growth := fun y => 20 * (ePIn y).length + 10)
    ⟨PolyBounded.of_forall_le 30 1 (fun y => by nlinarith), ?_⟩
  intro y st j hj
  have hy : (ePIn y).length = 2 * Nat.size y.1 + 1 + (2 * Nat.size y.2.1 + 1 + (2 * Nat.size y.2.2.1 + 1 +
      (2 * Nat.size y.2.2.2.1 + 1 + (2 * (encL y.2.2.2.2.1).length + 1 +
        (encList encNat y.2.2.2.2.2).length)))) := by
    simp only [length_encPair, len_encNat]
  have hjs := elem_le encNat _ j hj
  rw [len_encNat] at hjs
  obtain ⟨cur, ok, acc⟩ := st
  generalize y.1 = T at *
  generalize y.2.1 = m at *
  generalize y.2.2.2.1 = b at *
  generalize y.2.2.2.2.1 = L at *
  generalize (ePIn y).length = Y at *
  unfold plStep
  simp only
  split_ifs with h0 hA hB
  · obtain ⟨-, hA2, hA3⟩ := hA
    have e1 := Nat.size_le_size hA2
    have e2 := Nat.size_le_size (le_trans (Nat.le_add_right _ _) hA2)
    have e3 := Nat.size_le_size hA3.le
    simp only [length_encPair, len_encNat, encBool_apply, List.length_singleton, encList_append',
      encList_single]
    omega
  · obtain ⟨-, hB2, hB3⟩ := hB
    have e1 := Nat.size_le_size hB2
    have e2 := Nat.size_le_size (le_trans (Nat.le_add_right _ _) hB2)
    have e3 := Nat.size_le_size hB3.le
    simp only [length_encPair, len_encNat, encBool_apply, List.length_singleton, encList_append',
      encList_single]
    omega
  · simp only [length_encPair, len_encNat, encBool_apply, List.length_singleton]
    omega
  · omega
theorem place_tidy : ComputableTidilyInPolyTime
    (fun y : PIn => place y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) ePIn (encList eT) := by
  unfold place
  exact ComputableTidilyInPolyTime.snd' (ComputableTidilyInPolyTime.snd' foldPl_tidy)
theorem lev_len_le (n fuel i : ℕ) : (lev n fuel i).length ≤ fuel + 1 := by
  cases i with
  | zero => simp [lev]
  | succ i =>
    rw [lev_succ]; unfold levStep
    rw [List.length_take]; omega
theorem size_le_self (j : ℕ) : Nat.size j ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
theorem lev_enc_le (n fuel i : ℕ) :
    (encList (encList encNat) (lev n fuel i)).length ≤ (fuel + 1) * (2 * (i * (2 * n + 1)) + 1) := by
  rw [length_encList]
  refine (List.sum_le_card_nsmul _ (2 * (i * (2 * n + 1)) + 1) fun y hy => ?_).trans ?_
  · simp only [List.mem_map] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨hl, hlt⟩ := lev_mem hs
    have : (encList encNat s).length ≤ i * (2 * n + 1) := by
      rw [length_encList]
      refine (List.sum_le_card_nsmul _ (2 * n + 1) fun z hz => ?_).trans ?_
      · simp only [List.mem_map] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        have := hlt j hj
        have := size_le_self j
        rw [len_encNat]; omega
      · simp [hl]
    omega
  · simp only [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (lev_len_le n fuel i)
abbrev eLIn : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encUnary (encPair encUnary encUnary)
abbrev eLev : List (List ℕ) ↪ List Bool := encList (encList encNat)
open ComputableTidilyInPolyTime in
theorem levStep_tidy : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => levStep p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) eLev) eLev := by
  have hg : ComputableTidilyInPolyTime (fun r : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ => r.1.2 ++ [r.2])
      (encPair (encPair (encPair (encPair encUnary encUnary) eLev) (encList encNat)) encUnary)
      (encList encNat) :=
    listAppend' (by fun_prop) (cons' (unary_to_binary.comp (by fun_prop)) (const []))
  have hf : ComputableTidilyInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × List ℕ => (List.range q.1.1.1).map fun j => q.2 ++ [j])
      (encPair (encPair (encPair encUnary encUnary) eLev) (encList encNat)) eLev :=
    mapWithInput (range.comp (by fun_prop)) hg
  unfold levStep
  exact listTakeWithInput (flatMapWithInput (by fun_prop) hf) (by fun_prop)
theorem lev_tidy : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × ℕ => lev x.1 x.2.1 x.2.2) eLIn eLev := by
  unfold lev
  refine ComputableTidilyInPolyTime.iterateWith (par := fun x : ℕ × ℕ × ℕ => (x.1, x.2.1))
    (count := fun x => x.2.2) (init := fun _ => [[]]) (step := fun q l => levStep q.1 q.2 l)
    (by fun_prop) (by fun_prop) (ComputableTidilyInPolyTime.const _) levStep_tidy
    (bound := fun x => (x.2.1 + 1) * (2 * (x.2.2 * (2 * x.1 + 1)) + 1))
    (PolyBounded.of_forall_le 10 3 fun x => ?_) fun x i hi => ?_
  · have hx : (eLIn x).length = 2 * x.1 + 1 + (2 * x.2.1 + 1 + x.2.2) := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
    rw [hx]
    have h1 : x.2.1 + 1 ≤ 2 * x.1 + 1 + (2 * x.2.1 + 1 + x.2.2) + 1 := by omega
    have h2 : 2 * (x.2.2 * (2 * x.1 + 1)) + 1 ≤ 10 * (2 * x.1 + 1 + (2 * x.2.1 + 1 + x.2.2) + 1) ^ 2 := by
      obtain ⟨Z, hZ⟩ : ∃ Z, 2 * x.1 + 1 + (2 * x.2.1 + 1 + x.2.2) + 1 = Z := ⟨_, rfl⟩
      rw [hZ]
      have : x.2.2 ≤ Z := by omega
      have : 2 * x.1 + 1 ≤ Z := by omega
      nlinarith
    calc (x.2.1 + 1) * (2 * (x.2.2 * (2 * x.1 + 1)) + 1)
        ≤ (2 * x.1 + 1 + (2 * x.2.1 + 1 + x.2.2) + 1) *
          (10 * (2 * x.1 + 1 + (2 * x.2.1 + 1 + x.2.2) + 1) ^ 2) := Nat.mul_le_mul h1 h2
      _ = 10 * (2 * x.1 + 1 + (2 * x.2.1 + 1 + x.2.2) + 1) ^ 3 := by ring
  · have := lev_enc_le x.1 x.2.1 i
    have h3 : (x.2.1 + 1) * (2 * (i * (2 * x.1 + 1)) + 1) ≤ (x.2.1 + 1) * (2 * (x.2.2 * (2 * x.1 + 1)) + 1) := by
      gcongr
    exact this.trans h3
abbrev CIn := List ℕ × ℕ × ℕ × LInst
abbrev eCIn : CIn ↪ List Bool := encPair (encList encNat) (encPair encUnary (encPair encUnary encL))
abbrev eP2 : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
abbrev Q1 := CIn × (ℕ × ℕ)
abbrev eQ1 : Q1 ↪ List Bool := encPair eCIn eP2
abbrev Q2 := Q1 × List ℕ
abbrev eQ2 : Q2 ↪ List Bool := encPair eQ1 (encList encNat)
abbrev Q3 := Q2 × (ℕ × ℕ × ℕ)
abbrev eQ3 : Q3 ↪ List Bool := encPair eQ2 eT
open ComputableTidilyInPolyTime in
theorem candRaw_tidy :
    ComputableTidilyInPolyTime (fun x : CIn => candRaw x.1 x.2.1 x.2.2.1 x.2.2.2) eCIn (encList eP2) := by
  have hfold : ComputableTidilyInPolyTime (fun w : Q3 => fold (Tl w.1.1.1.2.2.2) w.2) eQ3 eP2 := by
    unfold fold
    have hTl : ComputableTidilyInPolyTime (fun w : Q3 => Tl w.1.1.1.2.2.2) eQ3 encNat :=
      Tl_tidy.comp (show ComputableTidilyInPolyTime (fun w : Q3 => w.1.1.1.2.2.2) eQ3 encL by fun_prop)
    have h1 : ComputableTidilyInPolyTime (fun w : Q3 => w.2.1) eQ3 encNat := by fun_prop
    have h2 : ComputableTidilyInPolyTime (fun w : Q3 => w.2.2.1) eQ3 encNat := by fun_prop
    have h3 : ComputableTidilyInPolyTime (fun w : Q3 => w.2.2.2) eQ3 encNat := by fun_prop
    exact h1.prod (binary_sub' h2 (binary_mul' h3 hTl))
  have hTl2 : ComputableTidilyInPolyTime (fun r : Q2 => Tl r.1.1.2.2.2) eQ2 encNat :=
    Tl_tidy.comp (show ComputableTidilyInPolyTime (fun r : Q2 => r.1.1.2.2.2) eQ2 encL by fun_prop)
  have hm : ComputableTidilyInPolyTime (fun r : Q2 => r.1.1.2.2.2.1) eQ2 encNat := by fun_prop
  have ha : ComputableTidilyInPolyTime (fun r : Q2 => r.1.2.1) eQ2 encNat := by fun_prop
  have hb : ComputableTidilyInPolyTime (fun r : Q2 => r.1.2.2) eQ2 encNat := by fun_prop
  have hL : ComputableTidilyInPolyTime (fun r : Q2 => r.1.1.2.2.2) eQ2 encL := by fun_prop
  have hs : ComputableTidilyInPolyTime (fun r : Q2 => r.2) eQ2 (encList encNat) := by fun_prop
  have htup := hTl2.prod (hm.prod (ha.prod (hb.prod (hL.prod hs))))
  have hpl0 := ComputableTidilyInPolyTime.comp' place_tidy htup
  have hpl : ComputableTidilyInPolyTime
      (fun r : Q2 => place (Tl r.1.1.2.2.2) r.1.1.2.2.2.1 r.1.2.1 r.1.2.2 r.1.1.2.2.2 r.2) eQ2 (encList eT) :=
    hpl0
  have hinner : ComputableTidilyInPolyTime
      (fun r : Q2 => (place (Tl r.1.1.2.2.2) r.1.1.2.2.2.1 r.1.2.1 r.1.2.2 r.1.1.2.2.2 r.2).map
        (fold (Tl r.1.1.2.2.2))) eQ2 (encList eP2) :=
    mapWithInput hpl hfold
  have hn : ComputableTidilyInPolyTime (fun q : Q1 => q.1.2.2.2.2.length) eQ1 encUnary :=
    (length_list eT).comp (show ComputableTidilyInPolyTime (fun q : Q1 => q.1.2.2.2.2) eQ1 (encList eT)
      by fun_prop)
  have hlev : ComputableTidilyInPolyTime (fun q : Q1 => lev q.1.2.2.2.2.length q.1.2.2.1 q.1.2.1) eQ1 eLev :=
    lev_tidy.comp (hn.prod (show ComputableTidilyInPolyTime (fun q : Q1 => (q.1.2.2.1, q.1.2.1)) eQ1
      (encPair encUnary encUnary) by fun_prop))
  have hmid := flatMapWithInput (f := fun (q : Q1) (s : List ℕ) =>
      (place (Tl q.1.2.2.2) q.1.2.2.2.1 q.2.1 q.2.2 q.1.2.2.2 s).map (fold (Tl q.1.2.2.2))) hlev hinner
  have hpts : ComputableTidilyInPolyTime (fun x : CIn => x.1) eCIn (encList encNat) := by fun_prop
  have hblocks : ComputableTidilyInPolyTime (fun x : CIn => x.1.zip x.1.tail) eCIn (encList eP2) :=
    (zip encNat encNat).comp (hpts.prod ((tail (encA := encNat)).comp hpts))
  unfold candRaw blocks
  exact flatMapWithInput (f := fun (x : CIn) (ab : ℕ × ℕ) =>
      (lev x.2.2.2.2.length x.2.2.1 x.2.1).flatMap fun s =>
        (place (Tl x.2.2.2) x.2.2.2.1 ab.1 ab.2 x.2.2.2 s).map (fold (Tl x.2.2.2))) hblocks hmid
abbrev XL := ℕ × ℕ × ℕ × LInst
abbrev eXL : XL ↪ List Bool := encPair encNat (encPair encUnary (encPair encUnary encL))
theorem candL_poly : ComputableInPolyTime candL eXL (encList (encPair encNat encNat)) := by
  have hproj : ComputableInPolyTime (fun x : XL => (x.1, x.2.2.2)) eXL (encPair encNat encL) := by fun_prop
  have hc0 := corP_spec.2.comp hproj
  have hc : ComputableInPolyTime (fun x : XL => corP (x.1, x.2.2.2)) eXL (encList encNat) := hc0
  have hrest : ComputableInPolyTime (fun x : XL => (x.2.1, x.2.2.1, x.2.2.2)) eXL
      (encPair encUnary (encPair encUnary encL)) := by fun_prop
  have htup := hc.prod hrest
  have hraw0 := (ComputableInPolyTime.of_tidy candRaw_tidy).comp htup
  have hraw : ComputableInPolyTime
      (fun x : XL => candRaw (corP (x.1, x.2.2.2)) x.2.1 x.2.2.1 x.2.2.2) eXL (encList eP2) := hraw0
  have hr0 : ComputableTidilyInPolyTime (fun p : (XL × (ℕ × ℕ)) × (ℕ × ℕ) => decide (p.1.2 = p.2))
      (encPair (encPair eXL eP2) eP2) encBool :=
    ComputableTidilyInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
  unfold candL
  exact ComputableInPolyTime.eraseDupsByWithInput (r := fun _ a b => decide (a = b)) hraw
    (ComputableInPolyTime.of_tidy hr0)
end CoordBoundaries.Throughput.LM1
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM1
open Alg LM
theorem size_aux (n K : ℕ) : n * (n ^ K * K) ≤ (n + 2) ^ (2 * K + 2) := by
  have h1 : n ≤ n + 2 := by omega
  have h2 : n ^ K ≤ (n + 2) ^ K := Nat.pow_le_pow_left h1 K
  have h3 : K ≤ (n + 2) ^ K :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) K)
  have h4 : (n + 2) ^ (2 * K + 2) = (n + 2) * ((n + 2) ^ K * (n + 2) ^ K) * (n + 2) := by
    rw [← pow_add, ← pow_succ', ← pow_succ]; congr 1; ring
  rw [h4]
  calc n * (n ^ K * K) ≤ (n + 2) * ((n + 2) ^ K * (n + 2) ^ K) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
theorem exists_cand : ∃ (candL : ℕ × ℕ × ℕ × LInst → List (ℕ × ℕ)) (K0 e : ℕ → ℕ),
    ComputableInPolyTime candL (encPair encNat (encPair encUnary (encPair encUnary encL)))
      (encList (encPair encNat encNat)) ∧
    (∀ x, CandOK x.2.2.2 (candL x)) ∧
    ∀ k : ℕ, 12 ≤ k → ∀ I : Instance, I.Valid → k ^ 3 ≤ OPT I → ∀ fuel : ℕ,
      (I.n + 2) ^ e k ≤ fuel →
      (candL (k, K0 k, fuel, ofInst I)).length ≤ (I.n + 2) ^ e k ∧
      ∃ S : List (ℕ × ℕ), (∀ x ∈ S, x ∈ candL (k, K0 k, fuel, ofInst I)) ∧ (S.map Prod.fst).Nodup ∧
        (∀ t, ((S.filter fun x => decide (x.2 ≤ t ∧ t < x.2 + (job (ofInst I) x.1).1)).length) ≤ I.m) ∧
        (1 - 6 / (k : ℝ)) * (OPT I : ℝ) ≤ S.length := by
  refine ⟨candL, K0, fun k => 2 * K0 k + 2, candL_poly, candL_ok, ?_⟩
  intro k hk I hI hopt fuel hfuel
  beta_reduce at hfuel ⊢
  have hn2 : I.n ^ K0 k ≤ fuel :=
    le_trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))) hfuel
  obtain ⟨hpts, -, hS⟩ := cand_main k I hk hI hopt fuel hn2
  refine ⟨?_, hS⟩
  have hlen := candL_length (k, K0 k, fuel, ofInst I)
  simp only [ofInst_len] at hlen
  exact hlen.trans ((Nat.mul_le_mul_right _ hpts).trans (size_aux _ _))
end CoordBoundaries.Throughput.LM1
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM
open Alg Smp
theorem exists_cand : ∃ (candL : ℕ × ℕ × ℕ × LInst → List (ℕ × ℕ)) (K0 e : ℕ → ℕ),
    ComputableInPolyTime candL (encPair encNat (encPair encUnary (encPair encUnary encL)))
      (encList (encPair encNat encNat)) ∧
    (∀ x, CandOK x.2.2.2 (candL x)) ∧
    ∀ k : ℕ, 12 ≤ k → ∀ I : Instance, I.Valid → k ^ 3 ≤ OPT I → ∀ fuel : ℕ,
      (I.n + 2) ^ e k ≤ fuel →
      (candL (k, K0 k, fuel, ofInst I)).length ≤ (I.n + 2) ^ e k ∧
      ∃ S : List (ℕ × ℕ), (∀ x ∈ S, x ∈ candL (k, K0 k, fuel, ofInst I)) ∧ (S.map Prod.fst).Nodup ∧
        (∀ t, ((S.filter fun x => decide (x.2 ≤ t ∧ t < x.2 + (job (ofInst I) x.1).1)).length) ≤ I.m) ∧
        (1 - 6 / (k : ℝ)) * (OPT I : ℝ) ≤ S.length := by
  first
  | exact @CoordBoundaries.Throughput.LM1.exists_cand
  | exact CoordBoundaries.Throughput.LM1.exists_cand
  | (apply CoordBoundaries.Throughput.LM1.exists_cand <;> assumption)
end CoordBoundaries.Throughput.LM
end


