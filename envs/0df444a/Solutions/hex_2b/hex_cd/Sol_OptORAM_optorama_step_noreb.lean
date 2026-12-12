-- Prove2me | solution 1 for OptORAM.optorama_step_noreb
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:26:06.522105+00:00
-- url     : https://prove2.me/submissions/e1a89a4a-67c9-498e-aafd-08acfb4eae21

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Definitions.hex_7c.hex_f2.Def_OptORAMReb
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
variable {σ : Type}
def lexec : List (LIns σ w) → σ → Mem w → σ × Mem w × List (LReq w)
  | [], s, m => (s, m, [])
  | .rd a u :: p, s, m =>
    let x := lexec p (u s (m (a s))) m
    (x.1, x.2.1, (false, a s, Word.zero w) :: x.2.2)
  | .wr a v u :: p, s, m =>
    let x := lexec p (u s) (Function.update m (a s) (v s))
    (x.1, x.2.1, (true, a s, v s) :: x.2.2)
  | .up u :: p, s, m => lexec p (u s) m
theorem cnt_append (p q : List (LIns σ w)) : cnt (p ++ q) = cnt p + cnt q := by
  induction p with
  | nil => simp [cnt]
  | cons i p ih => cases i <;> simp only [List.cons_append, cnt, ih] <;> omega
theorem lexec_append (p q : List (LIns σ w)) (s : σ) (m : Mem w) :
    lexec (p ++ q) s m =
      ((lexec q (lexec p s m).1 (lexec p s m).2.1).1,
        (lexec q (lexec p s m).1 (lexec p s m).2.1).2.1,
        (lexec p s m).2.2 ++ (lexec q (lexec p s m).1 (lexec p s m).2.1).2.2) := by
  induction p generalizing s m with
  | nil => rfl
  | cons i p ih => cases i <;> simp only [List.cons_append, lexec, ih]
theorem lexec_fst_append (p q : List (LIns σ w)) (s : σ) (m : Mem w) :
    (lexec (p ++ q) s m).1 = (lexec q (lexec p s m).1 (lexec p s m).2.1).1 := by
  rw [lexec_append]
theorem lexec_mem_append (p q : List (LIns σ w)) (s : σ) (m : Mem w) :
    (lexec (p ++ q) s m).2.1 = (lexec q (lexec p s m).1 (lexec p s m).2.1).2.1 := by
  rw [lexec_append]
theorem arr_length (m : Mem w) (base len : ℕ) : (arr m base len).length = len := by
  simp [arr]
theorem arr_getElem (m : Mem w) (base len j : ℕ) (hj : j < (arr m base len).length) :
    (arr m base len)[j] = entAt m base j := by
  simp [arr]
theorem key_entAt (m : Mem w) (base j : ℕ) : key (entAt m base j) = (m (base + 3 * j)).val := by
  simp [key, entAt]
def lbc (k : ℕ) (xs : List (Ent w)) : ℕ := (xs.takeWhile fun e => decide (key e < k)).length
theorem lbc_le (k : ℕ) (xs : List (Ent w)) : lbc k xs ≤ xs.length :=
  List.IsPrefix.length_le (List.takeWhile_prefix _)
theorem lt_iff_lbc (k : ℕ) : ∀ (xs : List (Ent w)), Sorted xs →
    ∀ j (hj : j < xs.length), (key xs[j] < k ↔ j < lbc k xs) := by
  intro xs
  induction xs with
  | nil => intro _ j hj; simp at hj
  | cons x t ih =>
    intro hs j hj
    have hs' : Sorted t := (List.pairwise_cons.mp hs).2
    have hx : ∀ y ∈ t, key x ≤ key y := (List.pairwise_cons.mp hs).1
    by_cases hk : key x < k
    · have : lbc k (x :: t) = lbc k t + 1 := by
        simp [lbc, hk]
      rw [this]
      rcases j with _ | j
      · simp [hk]
      · simp only [List.getElem_cons_succ]
        rw [ih hs' j (by simpa using hj)]; omega
    · have : lbc k (x :: t) = 0 := by
        simp [lbc, hk]
      rw [this]
      rcases j with _ | j
      · simp [hk]
      · have hj2 : j < t.length := by simpa using hj
        simp only [List.getElem_cons_succ]
        have := hx (t[j]'hj2) (List.getElem_mem _)
        constructor
        · intro h; omega
        · intro h; omega
theorem find_sorted (k : ℕ) : ∀ (xs : List (Ent w)), Sorted xs →
    xs.find? (fun e => decide (key e = k)) =
      (xs[lbc k xs]?).filter (fun e => decide (key e = k)) := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x t ih =>
    intro hs
    have hs' : Sorted t := (List.pairwise_cons.mp hs).2
    have hx : ∀ y ∈ t, key x ≤ key y := (List.pairwise_cons.mp hs).1
    by_cases hk : key x < k
    · have e1 : lbc k (x :: t) = lbc k t + 1 := by
        simp [lbc, hk]
      have hne : key x ≠ k := by omega
      rw [e1]
      simp only [List.find?_cons, hne, decide_false]
      rw [ih hs']
      simp
    · have e1 : lbc k (x :: t) = 0 := by
        simp [lbc, hk]
      rw [e1]
      by_cases he : key x = k
      · simp [Option.filter, he]
      · simp only [List.find?_cons, he, decide_false, List.getElem?_cons_zero]
        rw [show Option.filter (fun e => decide (key e = k)) (some x) = none by simp [Option.filter, he]]
        rw [List.find?_eq_none]
        intro y hy
        have := hx y hy
        simp; omega
theorem cnt_probes (base len b : ℕ) : cnt (probes (w := w) base len b) = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [probes, probe, cnt, ih]
theorem cnt_srch (base len nb : ℕ) : cnt (srch (w := w) base len nb) = nb + 3 := by
  simp [srch, cnt, cnt_append, cnt_probes, fetch]
theorem probes_spec (base len : ℕ) (m : Mem w) (k c : ℕ)
    (hc : ∀ j < len, ((m (base + 3 * j)).val < k ↔ j < c)) (hcl : c ≤ len) :
    ∀ (b : ℕ) (s : DS w), s.key = k → s.pos ≤ c → c + 1 ≤ s.pos + 2 ^ b →
      (lexec (probes base len b) s m).2.1 = m ∧
        (lexec (probes base len b) s m).1 = { s with pos := c } := by
  intro b
  induction b with
  | zero =>
    intro s _ h1 h2
    have : s.pos = c := by simp at h2; omega
    refine ⟨rfl, ?_⟩
    simp only [probes, lexec]
    cases s; simp_all
  | succ b ih =>
    intro s hk h1 h2
    have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; omega
    simp only [probes, probe, lexec]
    by_cases hj : s.pos + 2 ^ b - 1 < len
    · have hmin : min (s.pos + 2 ^ b - 1) (len - 1) = s.pos + 2 ^ b - 1 := by omega
      rw [hmin]
      by_cases hv : (m (base + 3 * (s.pos + 2 ^ b - 1))).val < s.key
      · rw [if_pos ⟨hj, hv⟩]
        have hlt : s.pos + 2 ^ b - 1 < c := (hc _ hj).1 (hk ▸ hv)
        obtain ⟨e1, e2⟩ := ih { s with pos := s.pos + 2 ^ b } hk (by simp; omega)
          (by simp; omega)
        exact ⟨e1, by rw [e2]⟩
      · rw [if_neg (fun h => hv h.2)]
        have hge : ¬ s.pos + 2 ^ b - 1 < c := fun h => hv (hk ▸ (hc _ hj).2 h)
        exact ih s hk h1 (by omega)
    · rw [if_neg (fun h => hj h.1)]
      exact ih s hk h1 (by omega)
theorem update3 (e : Ent w) (f : Fin 3 → Word w) :
    Function.update (Function.update (Function.update e 0 (f 0)) 1 (f 1)) 2 (f 2) = f := by
  funext i
  fin_cases i <;> simp [Function.update]
theorem srch_spec (base len nb : ℕ) (m : Mem w) (hs : Sorted (arr m base len))
    (hnb : len < 2 ^ nb) (s : DS w) :
    (lexec (srch base len nb) s m).2.1 = m ∧
      (lexec (srch base len nb) s m).1.key = s.key ∧
      (lexec (srch base len nb) s m).1.res =
        s.res.or ((arr m base len).find? fun e => decide (key e = s.key)) := by
  set xs := arr m base len with hxs
  set c := lbc s.key xs
  have hcl : c ≤ len := by have := lbc_le s.key xs; rwa [arr_length] at this
  have hc : ∀ j < len, ((m (base + 3 * j)).val < s.key ↔ j < c) := by
    intro j hj
    have hj' : j < xs.length := by rw [arr_length]; exact hj
    have := lt_iff_lbc s.key xs hs j hj'
    have e : xs[j] = entAt m base j := arr_getElem m base len j hj'
    rwa [e, key_entAt] at this
  obtain ⟨e1, e2⟩ := probes_spec base len m s.key c hc hcl nb { s with pos := 0 } rfl
    (Nat.zero_le _) (by simp; omega)
  simp only [srch, lexec]
  rw [lexec_append, e1, e2]
  simp only [fetch, lexec]
  set i := min c (len - 1)
  have hent : Function.update (Function.update (Function.update s.hx 0 (m (base + 3 * i + 0))) 1
      (m (base + 3 * i + 1))) 2 (m (base + 3 * i + 2)) = entAt m base i :=
    update3 s.hx (entAt m base i)
  refine ⟨by first | rfl | trivial, ?_, ?_⟩
  · simp only [accum, hent]; split_ifs <;> rfl
  · rw [find_sorted s.key xs hs]
    simp only [accum, hent]
    by_cases hlt : c < len
    · have hi : i = c := by omega
      have hcx : c < xs.length := by rw [arr_length]; exact hlt
      have e : xs[c] = entAt m base i := by rw [hi]; exact arr_getElem m base len c hcx
      rw [List.getElem?_eq_getElem hcx, e]
      rcases hr : s.res with _ | r
      · by_cases hk : key (entAt m base i) = s.key
        · rw [hi] at hk; simp [Option.filter, hk, hlt, hi]
        · rw [hi] at hk; simp [Option.filter, hk, hi]
      · simp
    · have hcx : ¬ c < xs.length := by rw [arr_length]; exact hlt
      rw [List.getElem?_eq_none (by omega)]
      simp [hlt]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
def mle (x y : Ent w) : Bool := decide (key x ≤ key y)
theorem sorted_merge {xs ys : List (Ent w)} (hx : Sorted xs) (hy : Sorted ys) :
    Sorted (xs.merge ys mle) := by
  have : Std.Total (fun a b : Ent w => key a ≤ key b) := ⟨fun a b => le_total _ _⟩
  have : IsTrans (Ent w) (fun a b => key a ≤ key b) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  exact List.Pairwise.merge hx hy
theorem find_none_of_gt {k : ℕ} {x : Ent w} {t : List (Ent w)} (hs : Sorted (x :: t))
    (hk : k < key x) : (x :: t).find? (fun e => decide (key e = k)) = none := by
  rw [List.find?_eq_none]
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · simp; omega
  · have := (List.pairwise_cons.mp hs).1 y hy
    simp; omega
theorem find_merge (k : ℕ) : ∀ (n : ℕ) (xs ys : List (Ent w)), xs.length + ys.length = n →
    Sorted xs → Sorted ys →
    (xs.merge ys mle).find? (fun e => decide (key e = k)) =
      (xs.find? fun e => decide (key e = k)).or (ys.find? fun e => decide (key e = k)) := by
  intro n
  induction n with
  | zero =>
    intro xs ys hn _ _
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx hy; simp
  | succ n ih =>
    intro xs ys hn hsx hsy
    rcases xs with _ | ⟨x, t⟩
    · simp
    rcases ys with _ | ⟨y, r⟩
    · simp
    rw [List.cons_merge_cons]
    have hst : Sorted t := (List.pairwise_cons.mp hsx).2
    have hsr : Sorted r := (List.pairwise_cons.mp hsy).2
    by_cases hle : key x ≤ key y
    · rw [if_pos (by simp [mle, hle])]
      by_cases hkx : key x = k
      · simp [List.find?_cons, hkx]
      · simp only [List.find?_cons, hkx, decide_false]
        exact ih t (y :: r) (by simp at hn ⊢; omega) hst hsy
    · rw [if_neg (by simp [mle, hle])]
      by_cases hky : key y = k
      · rw [find_none_of_gt hsx (by omega)]
        simp [List.find?_cons, hky]
      · simp only [List.find?_cons, hky, decide_false]
        rw [ih (x :: t) r (by simp at hn ⊢; omega) hsx hsr]
        simp only [List.find?_cons]
theorem cnt_mSteps (a la b lb d t : ℕ) : cnt (mSteps (w := w) a la b lb d t) = 6 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mSteps, cnt_append, ih]
    simp [mStep, emitW, rdH, cnt]; ring
theorem cnt_mergeP (a la b lb d : ℕ) :
    cnt (mergeP (w := w) a la b lb d) = 6 + 6 * (la + lb) := by
  simp only [mergeP, cnt_append, cnt_mSteps]
  simp [mInit, rdX, rdY, cnt]
def put3 (m : Mem w) (d o : ℕ) (e : Ent w) : Mem w :=
  Function.update (Function.update (Function.update m (d + 3 * o + 0) (e 0)) (d + 3 * o + 1) (e 1))
    (d + 3 * o + 2) (e 2)
theorem put3_apply (m : Mem w) (d o : ℕ) (e : Ent w) (x : ℕ) :
    put3 m d o e x = if x = d + 3 * o + 0 then e 0 else if x = d + 3 * o + 1 then e 1
      else if x = d + 3 * o + 2 then e 2 else m x := by
  unfold put3
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega
theorem entAt_put3_self (m : Mem w) (d o : ℕ) (e : Ent w) : entAt (put3 m d o e) d o = e := by
  funext c
  simp only [entAt, put3_apply]
  fin_cases c <;> simp
theorem entAt_put3_ne (m : Mem w) (d o o' : ℕ) (e : Ent w) (h : o' ≠ o) :
    entAt (put3 m d o e) d o' = entAt m d o' := by
  funext c
  simp only [entAt, put3_apply]
  have := c.isLt
  split_ifs <;> first | rfl | omega
theorem put3_out (m : Mem w) (d o : ℕ) (e : Ent w) (x : ℕ) (h : x < d + 3 * o ∨ d + 3 * o + 3 ≤ x) :
    put3 m d o e x = m x := by
  rw [put3_apply]; split_ifs <;> first | rfl | omega
def advXs (s : DS w) (e : Ent w) : DS w := { s with pos := s.pos + 1, fl := true, hx := e }
def advYs (s : DS w) (e : Ent w) : DS w := { s with j := s.j + 1, fl := false, hy := e }
theorem mStep_exec (a la b lb d : ℕ) (s : DS w) (m : Mem w) :
    (lexec (mStep a la b lb d) s m).2.1 = put3 m d (s.pos + s.j) (outE la lb s) ∧
    (lexec (mStep a la b lb d) s m).1 =
      if takeX la lb s then
        advXs s (entAt (put3 m d (s.pos + s.j) (outE la lb s)) a (min (s.pos + 1) (la - 1)))
      else
        advYs s (entAt (put3 m d (s.pos + s.j) (outE la lb s)) b (min (s.j + 1) (lb - 1))) := by
  refine ⟨rfl, ?_⟩
  cases h : takeX la lb s
  · simp only [mStep, lexec, emitW, rdH, advS, h, Bool.false_eq_true, if_false, id, advYs]
    congr 1
    exact update3 s.hy (entAt (put3 m d (s.pos + s.j) (outE la lb s)) b (min (s.j + 1) (lb - 1)))
  · simp only [mStep, lexec, emitW, rdH, advS, h, if_true, id, advXs]
    congr 1
    exact update3 s.hx (entAt (put3 m d (s.pos + s.j) (outE la lb s)) a (min (s.pos + 1) (la - 1)))
structure MInv (m0 : Mem w) (a la b lb d : ℕ) (s : DS w) (m : Mem w) : Prop where
  hi : s.pos ≤ la
  hj : s.j ≤ lb
  hx : s.pos < la → s.hx = entAt m0 a s.pos
  hy : s.j < lb → s.hy = entAt m0 b s.j
  hdrop : (List.merge (arr m0 a la) (arr m0 b lb) mle).drop (s.pos + s.j) =
    List.merge ((arr m0 a la).drop s.pos) ((arr m0 b lb).drop s.j) mle
  hout : ∀ o < s.pos + s.j,
    some (entAt m d o) = (List.merge (arr m0 a la) (arr m0 b lb) mle)[o]?
  hframe : ∀ x, x < d ∨ d + 3 * (la + lb) ≤ x → m x = m0 x
theorem drop_arr (m : Mem w) (a la i : ℕ) (hi : i < la) :
    (arr m a la).drop i = entAt m a i :: (arr m a la).drop (i + 1) := by
  have hl : i < (arr m a la).length := by rw [arr_length]; exact hi
  rw [List.drop_eq_getElem_cons hl, arr_getElem]
theorem drop_arr_end (m : Mem w) (a la : ℕ) : (arr m a la).drop la = [] := by
  apply List.drop_eq_nil_of_le; rw [arr_length]
theorem head_tail_of_drop {M t : List (Ent w)} {o : ℕ} {e : Ent w} (h : M.drop o = e :: t) :
    M[o]? = some e ∧ M.drop (o + 1) = t := by
  constructor
  · have := congrArg (fun l => l[0]?) h
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
    exact this
  · rw [← List.drop_drop, h]; rfl
theorem entAt_frame {m m0 : Mem w} {a la d n i : ℕ} (hf : ∀ x, x < d ∨ d + n ≤ x → m x = m0 x)
    (hdis : a + 3 * la ≤ d ∨ d + n ≤ a) (hi : i < la) : entAt m a i = entAt m0 a i := by
  funext c
  simp only [entAt]
  apply hf
  have := c.isLt
  omega
theorem mStep_inv (m0 : Mem w) (a la b lb d : ℕ)
    (hXd : a + 3 * la ≤ d ∨ d + 3 * (la + lb) ≤ a) (hYd : b + 3 * lb ≤ d ∨ d + 3 * (la + lb) ≤ b)
    (s : DS w) (m : Mem w) (hI : MInv m0 a la b lb d s m) (ho : s.pos + s.j < la + lb) :
    MInv m0 a la b lb d (lexec (mStep a la b lb d) s m).1 (lexec (mStep a la b lb d) s m).2.1 ∧
      (lexec (mStep a la b lb d) s m).1.pos + (lexec (mStep a la b lb d) s m).1.j =
        s.pos + s.j + 1 := by
  obtain ⟨e1, e2⟩ := mStep_exec a la b lb d s m
  rw [e1, e2]
  set o := s.pos + s.j with hoe
  set m1 := put3 m d o (outE la lb s) with hm1
  have hf1 : ∀ x, x < d ∨ d + 3 * (la + lb) ≤ x → m1 x = m0 x := by
    intro x hx
    rw [hm1, put3_out]
    · exact hI.hframe x hx
    · omega
  have hhead : (List.merge (arr m0 a la) (arr m0 b lb) mle).drop o =
      outE la lb s :: (if takeX la lb s then
        List.merge ((arr m0 a la).drop (s.pos + 1)) ((arr m0 b lb).drop s.j) mle
      else List.merge ((arr m0 a la).drop s.pos) ((arr m0 b lb).drop (s.j + 1)) mle) := by
    rw [hI.hdrop]
    by_cases hxl : s.pos < la
    · by_cases hyl : s.j < lb
      · rw [drop_arr m0 a la s.pos hxl, drop_arr m0 b lb s.j hyl, List.cons_merge_cons]
        have hX := hI.hx hxl
        have hY := hI.hy hyl
        by_cases hle : key s.hx ≤ key s.hy
        · have ht : takeX la lb s = true := by simp [takeX, hxl, hle]
          rw [if_pos (by simp [mle, ← hX, ← hY, hle])]
          simp only [outE, ht, if_true, hX]
        · have ht : takeX la lb s = false := by simp [takeX, hle]; omega
          rw [if_neg (by simp [mle, ← hX, ← hY, hle])]
          simp only [outE, ht, Bool.false_eq_true, if_false, hY]
      · have hyl' : s.j = lb := by have := hI.hj; omega
        have ht : takeX la lb s = true := by simp [takeX, hxl]; omega
        rw [hyl', drop_arr_end, List.merge_right, drop_arr m0 a la s.pos hxl]
        simp only [outE, ht, if_true, hI.hx hxl, drop_arr_end, List.merge_right]
    · have hxl' : s.pos = la := by have := hI.hi; omega
      have hyl : s.j < lb := by omega
      have ht : takeX la lb s = false := by simp [takeX, hxl]
      rw [hxl', drop_arr_end, List.nil_merge, drop_arr m0 b lb s.j hyl]
      simp only [outE, ht, Bool.false_eq_true, if_false, hI.hy hyl, drop_arr_end, List.nil_merge]
  obtain ⟨hget, hrest⟩ := head_tail_of_drop hhead
  have hout' : ∀ o' < o + 1, some (entAt m1 d o') =
      (List.merge (arr m0 a la) (arr m0 b lb) mle)[o']? := by
    intro o' ho'
    by_cases heq : o' = o
    · rw [heq, hm1, entAt_put3_self, hget]
    · rw [hm1, entAt_put3_ne _ _ _ _ _ heq]
      exact hI.hout o' (by omega)
  by_cases ht : takeX la lb s = true
  · rw [if_pos ht]
    rw [if_pos ht] at hrest
    have hxl : s.pos < la := by simp [takeX] at ht; exact ht.1
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [advXs, advYs]; omega
    · exact hI.hj
    · intro h
      simp only [advXs, advYs] at h ⊢
      rw [Nat.min_eq_left (by omega)]
      exact entAt_frame hf1 hXd h
    · exact hI.hy
    · simp only [advXs, advYs]; rw [show s.pos + 1 + s.j = o + 1 by omega, hrest]
    · simp only [advXs, advYs]; intro o' ho'; exact hout' o' (by omega)
    · exact hf1
    · simp only [advXs, advYs]; omega
  · rw [if_neg ht]
    rw [if_neg ht] at hrest
    have hyl : s.j < lb := by
      by_contra hc
      have hxl : s.pos < la := by omega
      apply ht; simp [takeX, hxl]; omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hI.hi
    · simp [advXs, advYs]; omega
    · exact hI.hx
    · intro h
      simp only [advXs, advYs] at h ⊢
      rw [Nat.min_eq_left (by omega)]
      exact entAt_frame hf1 hYd h
    · simp only [advXs, advYs]; rw [show s.pos + (s.j + 1) = o + 1 by omega, hrest]
    · simp only [advXs, advYs]; intro o' ho'; exact hout' o' (by omega)
    · exact hf1
    · simp only [advXs, advYs]; omega
theorem mSteps_inv (m0 : Mem w) (a la b lb d : ℕ)
    (hXd : a + 3 * la ≤ d ∨ d + 3 * (la + lb) ≤ a) (hYd : b + 3 * lb ≤ d ∨ d + 3 * (la + lb) ≤ b) :
    ∀ (t : ℕ) (s : DS w) (m : Mem w), MInv m0 a la b lb d s m → s.pos + s.j + t = la + lb →
      MInv m0 a la b lb d (lexec (mSteps a la b lb d t) s m).1
        (lexec (mSteps a la b lb d t) s m).2.1 ∧
      (lexec (mSteps a la b lb d t) s m).1.pos + (lexec (mSteps a la b lb d t) s m).1.j =
        la + lb := by
  intro t
  induction t with
  | zero => intro s m hI ht; exact ⟨hI, by simpa [mSteps, lexec] using ht⟩
  | succ t ih =>
    intro s m hI ht
    obtain ⟨hI', hpj⟩ := mStep_inv m0 a la b lb d hXd hYd s m hI (by omega)
    simp only [mSteps]
    rw [lexec_fst_append, lexec_mem_append]
    exact ih _ _ hI' (by omega)
theorem mInit_exec (a la b lb : ℕ) (s : DS w) (m : Mem w) :
    lexec (mInit a la b lb) s m = ({ s with pos := 0, j := 0, hx := entAt m a 0, hy := entAt m b 0 },
      m, (lexec (mInit a la b lb) s m).2.2) := by
  have hx := update3 s.hx (entAt m a (min 0 (la - 1)))
  have hy := update3 s.hy (entAt m b (min 0 (lb - 1)))
  rw [Nat.zero_min] at hx hy
  simp only [mInit, lexec, rdX, rdY, Nat.zero_min]
  simp only [entAt] at hx hy
  simp only [Prod.mk.injEq, and_true]
  congr 1
theorem mInit_inv (a la b lb d : ℕ) (s : DS w) (m : Mem w) :
    MInv m a la b lb d (lexec (mInit a la b lb) s m).1 (lexec (mInit a la b lb) s m).2.1 := by
  rw [mInit_exec]
  refine ⟨Nat.zero_le _, Nat.zero_le _, fun _ => rfl, fun _ => rfl, by simp, ?_, fun _ _ => rfl⟩
  intro o ho; simp at ho
theorem mergeP_spec (a la b lb d : ℕ) (s : DS w) (m : Mem w)
    (hXd : a + 3 * la ≤ d ∨ d + 3 * (la + lb) ≤ a) (hYd : b + 3 * lb ≤ d ∨ d + 3 * (la + lb) ≤ b) :
    arr (lexec (mergeP a la b lb d) s m).2.1 d (la + lb) =
        List.merge (arr m a la) (arr m b lb) mle ∧
      ∀ x, x < d ∨ d + 3 * (la + lb) ≤ x → (lexec (mergeP a la b lb d) s m).2.1 x = m x := by
  have h0 := mInit_inv (w := w) a la b lb d s m
  have hpj0 : (lexec (mInit a la b lb) s m).1.pos + (lexec (mInit a la b lb) s m).1.j = 0 := by
    rw [mInit_exec]; rfl
  obtain ⟨hI, _⟩ := mSteps_inv m a la b lb d hXd hYd (la + lb) _ _ h0 (by omega)
  simp only [mergeP]
  rw [lexec_mem_append]
  refine ⟨?_, hI.hframe⟩
  apply List.ext_getElem?
  intro o
  by_cases ho : o < la + lb
  · have hpj : (lexec (mSteps a la b lb d (la + lb)) (lexec (mInit a la b lb) s m).1
        (lexec (mInit a la b lb) s m).2.1).1.pos +
        (lexec (mSteps a la b lb d (la + lb)) (lexec (mInit a la b lb) s m).1
        (lexec (mInit a la b lb) s m).2.1).1.j = la + lb :=
      (mSteps_inv m a la b lb d hXd hYd (la + lb) _ _ h0 (by omega)).2
    rw [← hI.hout o (by omega)]
    simp [arr, ho]
  · rw [List.getElem?_eq_none (by rw [arr_length]; omega),
      List.getElem?_eq_none (by rw [List.length_merge, arr_length, arr_length]; omega)]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
theorem sA_eq (i : ℕ) : sA i = lA i + 3 * 2 ^ i := rfl
theorem lA_succ (i : ℕ) : lA (i + 1) = sA i + 3 * 2 ^ i := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simp only [lA, sA, pow_succ]; omega
theorem lA_mono {i j : ℕ} (h : i ≤ j) : lA i ≤ lA j := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  simp only [lA]; omega
theorem sA_mono {i j : ℕ} (h : i ≤ j) : sA i ≤ sA j := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simp only [sA]; omega
theorem lA_lt_sA (i : ℕ) : lA i < sA i := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [sA_eq]; omega
theorem sA_lt_lA_succ (i : ℕ) : sA i < lA (i + 1) := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [lA_succ]; omega
def AgreeL (m m' : Mem w) (n i : ℕ) : Prop :=
  ∀ j, i ≤ j → j < i + n → ∀ x, lA j ≤ x → x < sA j → m x = m' x
theorem arr_congr {m m' : Mem w} {base len : ℕ}
    (h : ∀ x, base ≤ x → x < base + 3 * len → m x = m' x) : arr m base len = arr m' base len := by
  simp only [arr]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  funext c
  simp only [entAt]
  apply h <;> have := c.isLt <;> omega
theorem AgreeL.tail {m m' : Mem w} {n i : ℕ} (h : AgreeL m m' (n + 1) i) : AgreeL m m' n (i + 1) :=
  fun j h1 h2 => h j (by omega) (by omega)
theorem AgreeL.level {m m' : Mem w} {n i : ℕ} (h : AgreeL m m' (n + 1) i) :
    arr m (lA i) (2 ^ i) = arr m' (lA i) (2 ^ i) :=
  arr_congr fun x h1 h2 => h i le_rfl (by omega) x h1 (by rw [sA_eq]; exact h2)
theorem viewL_congr {m m' : Mem w} : ∀ (n i c : ℕ), AgreeL m m' n i → viewL m n i c = viewL m' n i c
  | 0, _, _, _ => rfl
  | n + 1, i, c, h => by
    simp only [viewL, h.level, viewL_congr n (i + 1) (c / 2) h.tail]
theorem sortedL_congr {m m' : Mem w} : ∀ (n i c : ℕ), AgreeL m m' n i → SortedL m n i c →
    SortedL m' n i c
  | 0, _, _, _, _ => trivial
  | n + 1, i, c, h, hs => ⟨fun hc => h.level ▸ hs.1 hc, sortedL_congr n (i + 1) (c / 2) h.tail hs.2⟩
theorem agreeL_of_frame {m m' : Mem w} {n i lo hi : ℕ} (hf : ∀ x, x < lo ∨ hi ≤ x → m' x = m x)
    (hd : ∀ j, i ≤ j → j < i + n → sA j ≤ lo ∨ hi ≤ lA j) : AgreeL m m' n i := by
  intro j h1 h2 x hx1 hx2
  rcases hd j h1 h2 with h | h
  · exact (hf x (Or.inl (by omega))).symm
  · exact (hf x (Or.inr (by omega))).symm
theorem sorted_nil : Sorted ([] : List (Ent w)) := List.Pairwise.nil
theorem arr_zero (m : Mem w) (b : ℕ) : arr m b 0 = [] := rfl
theorem find_merge' (k : ℕ) {xs ys : List (Ent w)} (hx : Sorted xs) (hy : Sorted ys) :
    (xs.merge ys mle).find? (fk k) = (xs.find? (fk k)).or (ys.find? (fk k)) :=
  find_merge k _ xs ys rfl hx hy
theorem find_append (k : ℕ) (xs ys : List (Ent w)) :
    (xs ++ ys).find? (fk k) = (xs.find? (fk k)).or (ys.find? (fk k)) := List.find?_append
theorem insP_spec : ∀ (n i c : ℕ) (s : DS w) (m : Mem w), c + 1 < 2 ^ n →
    Sorted (arr m (sA i) (2 ^ i)) → SortedL m n i c →
    (∀ k, (viewL (lexec (insP n i c) s m).2.1 n i (c + 1)).find? (fk k) =
      (arr m (sA i) (2 ^ i) ++ viewL m n i c).find? (fk k)) ∧
    SortedL (lexec (insP n i c) s m).2.1 n i (c + 1) ∧
    (∀ x, x < lA i ∨ lA (i + n + 1) ≤ x → (lexec (insP n i c) s m).2.1 x = m x) := by
  intro n
  induction n with
  | zero => intro i c s m hc; simp at hc
  | succ n ih =>
    intro i c s m hc hX hL
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    by_cases hodd : c % 2 = 1
    ·
      simp only [insP, hodd, if_true]
      rw [lexec_mem_append]
      set m1 := (lexec (mergeP (sA i) (2 ^ i) (lA i) (2 ^ i) (sA (i + 1))) s m).2.1 with hm1
      set s1 := (lexec (mergeP (sA i) (2 ^ i) (lA i) (2 ^ i) (sA (i + 1))) s m).1
      have h2 : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; omega
      have hS : sA (i + 1) + 3 * 2 ^ (i + 1) = lA (i + 2) := (lA_succ (i + 1)).symm
      have hd1 : sA i + 3 * 2 ^ i ≤ sA (i + 1) := by
        rw [← lA_succ]; exact (lA_lt_sA (i + 1)).le
      have hd2 : lA i + 3 * 2 ^ i ≤ sA (i + 1) := by rw [← sA_eq]; exact sA_mono (by omega)
      obtain ⟨hm, hfr⟩ := mergeP_spec (sA i) (2 ^ i) (lA i) (2 ^ i) (sA (i + 1)) s m
        (Or.inl hd1) (Or.inl hd2)
      rw [h2, hS] at hfr
      rw [h2] at hm
      rw [← hm1] at hm hfr
      have hLi : Sorted (arr m (lA i) (2 ^ i)) := hL.1 hodd
      have hX' : Sorted (arr m1 (sA (i + 1)) (2 ^ (i + 1))) := by
        rw [hm]; exact sorted_merge hX hLi
      have hag : AgreeL m m1 n (i + 1) := by
        refine agreeL_of_frame (lo := sA (i + 1)) (hi := lA (i + 2)) hfr ?_
        intro j h1 _
        by_cases hj : j = i + 1
        · left; rw [hj]
        · right; exact lA_mono (by omega)
      have hL1 : SortedL m1 n (i + 1) (c / 2) := sortedL_congr n (i + 1) (c / 2) hag hL.2
      have hc' : c / 2 + 1 < 2 ^ n := by rw [pow_succ] at hc; omega
      obtain ⟨hf, hs, hfr2⟩ := ih (i + 1) (c / 2) s1 m1 hc' hX' hL1
      have hc2 : (c + 1) / 2 = c / 2 + 1 := by omega
      have hc3 : (c + 1) % 2 = 0 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro k
        have e1 : ∀ m' : Mem w, viewL m' (n + 1) i (c + 1) = viewL m' n (i + 1) (c / 2 + 1) := by
          intro m'; simp [viewL, hc3, hc2]
        have e2 : viewL m (n + 1) i c = arr m (lA i) (2 ^ i) ++ viewL m n (i + 1) (c / 2) := by
          simp [viewL, hodd]
        rw [e1, e2, hf k, find_append, hm, find_merge' k hX hLi,
          ← viewL_congr n (i + 1) (c / 2) hag, find_append, find_append, Option.or_assoc]
      · refine ⟨fun h => by omega, ?_⟩
        rw [hc2]; exact hs
      · intro x hx
        rw [hfr2 x (by
          rcases hx with hx | hx
          · left; exact lt_of_lt_of_le hx (lA_mono (by omega))
          · right; rw [show i + 1 + n + 1 = i + (n + 1) + 1 by omega]; exact hx)]
        apply hfr
        rcases hx with hx | hx
        · left; exact lt_of_lt_of_le hx (le_of_lt ((lA_lt_sA i).trans_le (sA_mono (by omega))))
        · right; exact le_trans (lA_mono (by omega)) hx
    ·
      have hev : c % 2 = 0 := by omega
      simp only [insP, hodd, if_false, copyP]
      obtain ⟨hm, hfr⟩ := mergeP_spec (sA i) (2 ^ i) (lA i) 0 (lA i) s m
        (Or.inr (by rw [sA_eq]; omega)) (Or.inl (by omega))
      simp only [Nat.add_zero, arr_zero, List.merge_right] at hm hfr
      have hag : AgreeL m (lexec (mergeP (sA i) (2 ^ i) (lA i) 0 (lA i)) s m).2.1 n (i + 1) := by
        refine agreeL_of_frame (lo := lA i) (hi := lA i + 3 * 2 ^ i) hfr ?_
        intro j h1 _
        right; rw [← sA_eq]; exact le_of_lt ((sA_lt_lA_succ i).trans_le (lA_mono h1))
      have hc2 : (c + 1) / 2 = c / 2 := by omega
      have hc3 : (c + 1) % 2 = 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro k
        simp only [viewL, hc3, hc2, hev, if_true, zero_ne_one, if_false, List.nil_append, hm]
        rw [viewL_congr n (i + 1) (c / 2) hag]
      · refine ⟨fun _ => by rw [hm]; exact hX, ?_⟩
        rw [hc2]; exact sortedL_congr n (i + 1) (c / 2) hag hL.2
      · intro x hx
        apply hfr
        rcases hx with hx | hx
        · left; exact hx
        · right
          have := lA_mono (show i + 1 ≤ i + (n + 1) + 1 by omega)
          rw [lA_succ, sA_eq] at this; omega
theorem insW_exec (s : DS w) (m : Mem w) :
    (lexec [insW 0, insW 1, insW 2] s m).1 = s ∧
      (lexec [insW 0, insW 1, insW 2] s m).2.1 = put3 m (sA 0) 0 s.ne := by
  refine ⟨rfl, ?_⟩
  simp only [lexec, insW, put3, id]
  rfl
theorem insert_spec (lv c bB nB : ℕ) (s : DS w) (m : Mem w) (hc : c + 1 < 2 ^ lv)
    (hB : lA (lv + 1) ≤ bB) (hI : DInv m lv c bB nB) :
    DInv (lexec (insertP lv c) s m).2.1 lv (c + 1) bB nB ∧
      (∀ k, (dview (lexec (insertP lv c) s m).2.1 lv (c + 1) bB nB).find? (fk k) =
        (s.ne :: dview m lv c bB nB).find? (fk k)) ∧
      arr (lexec (insertP lv c) s m).2.1 bB nB = arr m bB nB := by
  obtain ⟨e1, e2⟩ := insW_exec s m
  simp only [insertP]
  rw [lexec_mem_append, e1, e2]
  set m0 := put3 m (sA 0) 0 s.ne with hm0
  have h6 : 6 ≤ lA (lv + 1) := lA_mono (i := 1) (by omega)
  have hfr0 : ∀ x, x < sA 0 ∨ sA 0 + 3 ≤ x → m0 x = m x := by
    intro x hx; rw [hm0]; apply put3_out; simpa using hx
  have hag : AgreeL m m0 lv 0 := by
    refine agreeL_of_frame (lo := sA 0) (hi := sA 0 + 3) hfr0 ?_
    intro j _ _
    by_cases hj : j = 0
    · left; rw [hj]
    · right; exact le_trans (by decide) (lA_mono (i := 1) (by omega))
  have hX : arr m0 (sA 0) (2 ^ 0) = [s.ne] := by
    simp only [pow_zero, arr, List.range_one, List.map_cons, List.map_nil]
    rw [hm0, entAt_put3_self]
  have hXs : Sorted (arr m0 (sA 0) (2 ^ 0)) := by rw [hX]; exact List.pairwise_singleton _ _
  obtain ⟨hf, hs, hfr⟩ := insP_spec lv 0 c s m0 hc hXs (sortedL_congr lv 0 c hag hI.1)
  have hBe : arr (lexec (insP lv 0 c) s m0).2.1 bB nB = arr m bB nB := by
    apply arr_congr
    intro x hx _
    rw [hfr x (Or.inr (by simpa using le_trans hB hx)), hfr0 x (Or.inr (by
      have : sA 0 + 3 = 6 := rfl
      omega))]
  refine ⟨⟨hs, by rw [hBe]; exact hI.2⟩, ?_, hBe⟩
  intro k
  simp only [dview]
  rw [find_append, hf k, hBe, hX, ← viewL_congr lv 0 c hag,
    show s.ne :: (viewL m lv 0 c ++ arr m bB nB) = [s.ne] ++ viewL m lv 0 c ++ arr m bB nB from rfl,
    find_append, find_append]
  simp only [find_append]
theorem rep_insert (lv c bB nB : ℕ) (s : DS w) (m : Mem w) (L : List (Ent w))
    (hc : c + 1 < 2 ^ lv) (hB : lA (lv + 1) ≤ bB) (hR : Rep m lv c bB nB L) :
    Rep (lexec (insertP lv c) s m).2.1 lv (c + 1) bB nB (s.ne :: L) := by
  obtain ⟨h1, h2, _⟩ := insert_spec lv c bB nB s m hc hB hR.1
  refine ⟨h1, fun k => ?_⟩
  rw [h2 k, List.find?_cons, List.find?_cons, hR.2 k]
theorem lookL_spec : ∀ (n i c : ℕ) (s : DS w) (m : Mem w), SortedL m n i c →
    (lexec (lookL n i c) s m).2.1 = m ∧ (lexec (lookL n i c) s m).1.key = s.key ∧
      (lexec (lookL n i c) s m).1.res = s.res.or ((viewL m n i c).find? (fk s.key))
  | 0, _, _, s, m, _ => by simp [lookL, lexec, viewL]
  | n + 1, i, c, s, m, hL => by
    have hlen : (if c % 2 = 1 then 2 ^ i else 0) < 2 ^ (i + 1) := by
      split_ifs
      · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      · exact Nat.two_pow_pos _
    have harr : arr m (lA i) (if c % 2 = 1 then 2 ^ i else 0) =
        (if c % 2 = 1 then arr m (lA i) (2 ^ i) else []) := by
      split_ifs <;> rfl
    have hs : Sorted (arr m (lA i) (if c % 2 = 1 then 2 ^ i else 0)) := by
      rw [harr]; split_ifs with h
      · exact hL.1 h
      · exact sorted_nil
    obtain ⟨a1, a2, a3⟩ := srch_spec (lA i) _ (i + 1) m hs hlen s
    simp only [lookL]
    rw [lexec_append]
    simp only
    rw [a1]
    obtain ⟨b1, b2, b3⟩ := lookL_spec n (i + 1) (c / 2)
      (lexec (srch (lA i) (if c % 2 = 1 then 2 ^ i else 0) (i + 1)) s m).1 m hL.2
    refine ⟨b1, by rw [b2, a2], ?_⟩
    rw [b3, a2, a3, harr, Option.or_assoc]
    simp only [viewL, find_append]
    rfl
theorem lookup_spec (lv c bB nB nbB : ℕ) (s : DS w) (m : Mem w) (hI : DInv m lv c bB nB)
    (hnb : nB < 2 ^ nbB) :
    (lexec (lookupP lv c bB nB nbB) s m).2.1 = m ∧
      (lexec (lookupP lv c bB nB nbB) s m).1.res = (dview m lv c bB nB).find? (fk s.key) := by
  simp only [lookupP, lexec]
  rw [lexec_append]
  obtain ⟨a1, a2, a3⟩ := lookL_spec lv 0 c { s with res := none } m hI.1
  simp only
  rw [a1]
  obtain ⟨b1, b2, b3⟩ := srch_spec bB nB nbB m hI.2 hnb (lexec (lookL lv 0 c) { s with res := none } m).1
  refine ⟨b1, ?_⟩
  rw [b3, a3, a2]
  simp only [Option.none_or, dview, find_append]
  rfl
theorem rep_lookup (lv c bB nB nbB : ℕ) (s : DS w) (m : Mem w) (L : List (Ent w))
    (hR : Rep m lv c bB nB L) (hnb : nB < 2 ^ nbB) :
    (lexec (lookupP lv c bB nB nbB) s m).2.1 = m ∧
      (lexec (lookupP lv c bB nB nbB) s m).1.res = L.find? (fk s.key) := by
  obtain ⟨h1, h2⟩ := lookup_spec lv c bB nB nbB s m hR.1 hnb
  exact ⟨h1, by rw [h2, hR.2]⟩
theorem cnt_lookL : ∀ (n i c : ℕ), cnt (lookL (w := w) n i c) = lkc n i
  | 0, _, _ => rfl
  | n + 1, i, c => by
    simp only [lookL, cnt_append, cnt_srch, cnt_lookL n (i + 1) (c / 2), lkc]; try omega
theorem cnt_lookupP (lv c bB nB nbB : ℕ) :
    cnt (lookupP (w := w) lv c bB nB nbB) = lkc lv 0 + (nbB + 3) := by
  simp only [lookupP, cnt, cnt_append, cnt_lookL, cnt_srch]
theorem cnt_insP : ∀ (n i c : ℕ), cnt (insP (w := w) n i c) = icnt n i c
  | 0, _, _ => rfl
  | n + 1, i, c => by
    simp only [insP, icnt]
    split_ifs
    · rw [cnt_append, cnt_mergeP, cnt_insP n (i + 1) (c / 2)]
    · rw [copyP, cnt_mergeP]; ring
theorem cnt_insertP (lv c : ℕ) : cnt (insertP (w := w) lv c) = 3 + icnt lv 0 c := by
  simp only [insertP, cnt_append, cnt_insP]
  simp [insW, cnt]
theorem lkc_le : ∀ (n i : ℕ), lkc n i ≤ n * (i + n + 4)
  | 0, _ => by simp [lkc]
  | n + 1, i => by
    have := lkc_le n (i + 1)
    simp only [lkc]
    nlinarith
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ} {σ : Type}
def AddrAll (B : ℕ) (p : List (LIns σ w)) : Prop :=
  ∀ s m, ∀ q ∈ (lexec p s m).2.2, q.2.1 < B
theorem addrAll_nil (B : ℕ) : AddrAll B ([] : List (LIns σ w)) := by
  intro s m q hq; simp [lexec] at hq
theorem addrAll_rd {B : ℕ} {a : σ → ℕ} {u : σ → Word w → σ} {p : List (LIns σ w)}
    (ha : ∀ s, a s < B) (hp : AddrAll B p) : AddrAll B (.rd a u :: p) := by
  intro s m q hq
  simp only [lexec, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact ha s
  · exact hp _ _ q hq
theorem addrAll_wr {B : ℕ} {a : σ → ℕ} {v : σ → Word w} {u : σ → σ} {p : List (LIns σ w)}
    (ha : ∀ s, a s < B) (hp : AddrAll B p) : AddrAll B (.wr a v u :: p) := by
  intro s m q hq
  simp only [lexec, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact ha s
  · exact hp _ _ q hq
theorem addrAll_up {B : ℕ} {u : σ → σ} {p : List (LIns σ w)} (hp : AddrAll B p) :
    AddrAll B (.up u :: p) := fun s m q hq => hp (u s) m q hq
theorem addrAll_append {B : ℕ} {p q : List (LIns σ w)} (hp : AddrAll B p) (hq : AddrAll B q) :
    AddrAll B (p ++ q) := by
  intro s m x hx
  rw [lexec_append] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hp s m x hx
  · exact hq _ _ x hx
theorem addrAll_mono {B B' : ℕ} {p : List (LIns σ w)} (hp : AddrAll B p) (hB : B ≤ B') :
    AddrAll B' p := fun s m q hq => (hp s m q hq).trans_le hB
theorem clamp_lt (a la x : ℕ) (c : Fin 3) : a + 3 * min x (la - 1) + c < a + 3 * max la 1 := by
  have := c.isLt; omega
section merge
variable (a la b lb d B : ℕ) (hX : a + 3 * max la 1 ≤ B) (hY : b + 3 * max lb 1 ≤ B)
  (hD : d + 3 * (la + lb) ≤ B)
include hX hY in
theorem rdH_lt (c : Fin 3) (s : DS w) :
    (if s.fl then a + 3 * min s.pos (la - 1) + c else b + 3 * min s.j (lb - 1) + c) < B := by
  split_ifs
  · exact (clamp_lt a la _ c).trans_le hX
  · exact (clamp_lt b lb _ c).trans_le hY
theorem mStep_pj (s : DS w) (m : Mem w) :
    (lexec (mStep a la b lb d) s m).1.pos + (lexec (mStep a la b lb d) s m).1.j = s.pos + s.j + 1 := by
  rw [(mStep_exec a la b lb d s m).2]
  split_ifs <;> simp only [advXs, advYs] <;> omega
include hX hY hD in
theorem mStep_addr (s : DS w) (m : Mem w) (hs : s.pos + s.j < la + lb) :
    ∀ q ∈ (lexec (mStep a la b lb d) s m).2.2, q.2.1 < B := by
  have e : mStep (w := w) a la b lb d = [emitW d la lb 0, emitW d la lb 1, emitW d la lb 2] ++
      [.up (advS la lb), rdH a la b lb 0, rdH a la b lb 1, rdH a la b lb 2] := rfl
  have ht : AddrAll B ([.up (advS la lb), rdH a la b lb 0, rdH a la b lb 1, rdH a la b lb 2] :
      List (LIns (DS w) w)) :=
    addrAll_up (addrAll_rd (rdH_lt a la b lb B hX hY 0) (addrAll_rd (rdH_lt a la b lb B hX hY 1)
      (addrAll_rd (rdH_lt a la b lb B hX hY 2) (addrAll_nil B))))
  rw [e]
  intro q hq
  rw [lexec_append] at hq
  rcases List.mem_append.mp hq with hq | hq
  · simp only [lexec, emitW, id, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only <;> omega
  · exact ht _ _ q hq
include hX hY hD in
theorem mSteps_addr : ∀ (t : ℕ) (s : DS w) (m : Mem w), s.pos + s.j + t ≤ la + lb →
    ∀ q ∈ (lexec (mSteps a la b lb d t) s m).2.2, q.2.1 < B := by
  intro t
  induction t with
  | zero => intro s m _ q hq; simp [mSteps, lexec] at hq
  | succ t ih =>
    intro s m hs q hq
    simp only [mSteps] at hq
    rw [lexec_append] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact mStep_addr a la b lb d B hX hY hD s m (by omega) q hq
    · exact ih _ _ (by rw [mStep_pj]; omega) q hq
include hX hY hD in
theorem mergeP_addr : AddrAll B (mergeP (w := w) a la b lb d) := by
  intro s m q hq
  simp only [mergeP] at hq
  rw [lexec_append] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have hI : AddrAll B (mInit (w := w) a la b lb) :=
      addrAll_up (addrAll_rd (fun _ => (clamp_lt a la _ 0).trans_le hX)
        (addrAll_rd (fun _ => (clamp_lt a la _ 1).trans_le hX)
        (addrAll_rd (fun _ => (clamp_lt a la _ 2).trans_le hX)
        (addrAll_rd (fun _ => (clamp_lt b lb _ 0).trans_le hY)
        (addrAll_rd (fun _ => (clamp_lt b lb _ 1).trans_le hY)
        (addrAll_rd (fun _ => (clamp_lt b lb _ 2).trans_le hY) (addrAll_nil B)))))))
    exact hI s m q hq
  · refine mSteps_addr a la b lb d B hX hY hD _ _ _ (by rw [mInit_exec]; simp) q hq
end merge
theorem two_pow_succ' (i : ℕ) : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; omega
theorem lA_succ' (i : ℕ) : lA (i + 1) = lA i + 6 * 2 ^ i := by
  rw [lA_succ, sA_eq]; ring
theorem copyP_addr (i : ℕ) : AddrAll (lA (i + 1)) (copyP (w := w) i) := by
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have e := lA_succ' i
  refine mergeP_addr _ _ _ _ _ _ ?_ ?_ ?_
  · rw [sA_eq]; simp only [max_eq_left h1]; omega
  · simp; omega
  · omega
theorem insP_addr : ∀ (n i c : ℕ), AddrAll (lA (i + n + 1)) (insP (w := w) n i c)
  | 0, _, _ => addrAll_nil _
  | n + 1, i, c => by
    simp only [insP]
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    split_ifs
    · have ih := insP_addr n (i + 1) (c / 2)
      rw [show i + 1 + n + 1 = i + (n + 1) + 1 by omega] at ih
      refine addrAll_append ?_ ih
      refine addrAll_mono (B := lA (i + 2)) ?_ (lA_mono (by omega))
      have e1 := lA_succ' i
      have e2 := lA_succ' (i + 1)
      rw [show i + 1 + 1 = i + 2 by omega] at e2
      have e3 := two_pow_succ' i
      refine mergeP_addr _ _ _ _ _ _ ?_ ?_ ?_
      · rw [sA_eq]; simp only [max_eq_left h1]; omega
      · simp only [max_eq_left h1]; omega
      · rw [sA_eq]; omega
    · exact addrAll_mono (copyP_addr i) (lA_mono (by omega))
theorem insertP_addr (lv c : ℕ) : AddrAll (lA (lv + 1)) (insertP (w := w) lv c) := by
  have h6 : 6 ≤ lA (lv + 1) := lA_mono (i := 1) (by omega)
  have hw : ∀ k : Fin 3, ∀ s : DS w, sA 0 + (k : ℕ) < lA (lv + 1) := by
    intro k _; have := k.isLt; simp [sA]; omega
  refine addrAll_append (addrAll_wr (hw 0) (addrAll_wr (hw 1) (addrAll_wr (hw 2) (addrAll_nil _))))
    ?_
  simpa using insP_addr lv 0 c
theorem srch_addr (base len nb : ℕ) : AddrAll (base + 3 * max len 1) (srch (w := w) base len nb) := by
  have hp : ∀ b, AddrAll (base + 3 * max len 1) (probes (w := w) base len b) := by
    intro b
    induction b with
    | zero => exact addrAll_nil _
    | succ b ih =>
      exact addrAll_rd (fun s => by simpa using clamp_lt base len (s.pos + 2 ^ b - 1) 0) ih
  refine addrAll_up (addrAll_append (hp nb) ?_)
  exact addrAll_rd (fun _ => clamp_lt base len _ 0) (addrAll_rd (fun _ => clamp_lt base len _ 1)
    (addrAll_rd (fun _ => clamp_lt base len _ 2) (addrAll_nil _)))
theorem lookL_addr : ∀ (n i c : ℕ), AddrAll (lA (i + n)) (lookL (w := w) n i c)
  | 0, _, _ => addrAll_nil _
  | n + 1, i, c => by
    simp only [lookL]
    have ih := lookL_addr n (i + 1) (c / 2)
    rw [show i + 1 + n = i + (n + 1) by omega] at ih
    refine addrAll_append ?_ ih
    refine addrAll_mono (srch_addr _ _ _) ?_
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have e1 := lA_succ' i
    have := lA_mono (show i + 1 ≤ i + (n + 1) by omega)
    split_ifs
    · simp only [max_eq_left h1]; omega
    · simp; omega
theorem lookupP_addr (lv c bB nB nbB : ℕ) (hB : lA lv ≤ bB) :
    AddrAll (bB + 3 * max nB 1) (lookupP (w := w) lv c bB nB nbB) := by
  refine addrAll_up (addrAll_append (addrAll_mono (lookL_addr lv 0 c) ?_) (srch_addr _ _ _))
  simp only [Nat.zero_add]; omega
def seg (S : ℕ → Trace) : List (LIns σ w) → σ → Mem w → ℕ → Hist w
  | [], _, _, _ => []
  | .rd a u :: p, s, m, n0 => (m (a s), S n0) :: seg S p (u s (m (a s))) m (n0 + 1)
  | .wr a v u :: p, s, m, n0 =>
    (m (a s), S n0) :: seg S p (u s) (Function.update m (a s) (v s)) (n0 + 1)
  | .up u :: p, s, m, n0 => seg S p (u s) m n0
theorem aexec_seg (S : ℕ → Trace) : ∀ (p : List (LIns σ w)) (s : σ) (m : Mem w) (n0 : ℕ)
    (rest : List (Word w)),
    aexec p s ((seg S p s m n0).map Prod.fst ++ rest) = ((lexec p s m).1, (lexec p s m).2.2) := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons i p ih =>
    intro s m n0 rest
    cases i with
    | rd a u => simp only [seg, aexec, lexec, List.map_cons, List.cons_append, List.headD_cons,
        List.tail_cons, ih]
    | wr a v u => simp only [seg, aexec, lexec, List.map_cons, List.cons_append, List.tail_cons, ih]
    | up u => simp only [seg, aexec, lexec, ih]
theorem icnt_succ_le : ∀ (n i c : ℕ), icnt n (i + 1) c ≤ 2 * icnt n i c
  | 0, _, _ => by simp [icnt]
  | n + 1, i, c => by
    have ih := icnt_succ_le n (i + 1) (c / 2)
    have e := two_pow_succ' i
    simp only [icnt]
    split_ifs <;> omega
theorem icnt_even (n d : ℕ) : icnt (n + 1) 0 (2 * d) = 12 := by
  simp [icnt]
theorem icnt_odd (n d : ℕ) : icnt (n + 1) 0 (2 * d + 1) = 18 + icnt n 1 d := by
  simp only [icnt]
  rw [if_pos (by omega), show (2 * d + 1) / 2 = d by omega]
  simp
theorem sum_icnt_pairs (n : ℕ) : ∀ D : ℕ,
    ∑ c ∈ Finset.range (2 * D), icnt (n + 1) 0 c = 30 * D + ∑ d ∈ Finset.range D, icnt n 1 d := by
  intro D
  induction D with
  | zero => simp
  | succ D ih =>
    rw [show 2 * (D + 1) = 2 * D + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, icnt_even, icnt_odd]
    ring
theorem sum_icnt_le : ∀ (n C : ℕ), ∑ c ∈ Finset.range C, icnt n 0 c ≤ 30 * n * C
  | 0, C => by simp [icnt]
  | n + 1, C => by
    have hsh : ∀ D, ∑ d ∈ Finset.range D, icnt n 1 d ≤ 2 * (30 * n * D) := by
      intro D
      calc ∑ d ∈ Finset.range D, icnt n 1 d ≤ ∑ d ∈ Finset.range D, 2 * icnt n 0 d :=
            Finset.sum_le_sum fun d _ => icnt_succ_le n 0 d
        _ = 2 * ∑ d ∈ Finset.range D, icnt n 0 d := by rw [Finset.mul_sum]
        _ ≤ 2 * (30 * n * D) := by have := sum_icnt_le n D; omega
    obtain ⟨D, rfl | rfl⟩ := Nat.even_or_odd' C
    · rw [sum_icnt_pairs]
      have := hsh D
      nlinarith
    · rw [Finset.sum_range_succ, sum_icnt_pairs, icnt_even]
      have := hsh D
      nlinarith
end Headline.Dict
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
theorem close_zero_eq {α : Type*} {p q : PMF α} (h : Close p q 0) : p = q := by
  ext x
  have hx := h {x}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hx
  have : (p x).toReal = (q x).toReal := by
    have := abs_nonpos_iff.mp hx; linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top q x)).mp this
theorem realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N) (T : ℕ)
    (r : Regs w K) (m : Mem w) (h : Hist w) :
    realRun M fuel O A (T + 1) r m h =
      (M.run O fuel (setIn r (A h).encode) m).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)]) := rfl
theorem mem_support_realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w) :
    some h' ∈ (realRun M fuel O A (T + 1) r m h).support ↔
      ∃ r' m' tr, some (r', m', tr) ∈ (M.run O fuel (setIn r (A h).encode) m).support ∧
        some h' ∈ (realRun M fuel O A T r' m' (h ++ [(r' 0, tr)])).support := by
  rw [realRun_succ, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rcases x with _ | ⟨r', m', tr⟩
    · simp at hx'
    · exact ⟨r', m', tr, hx, hx'⟩
  · rintro ⟨r', m', tr, hx, hx'⟩
    exact ⟨_, hx, hx'⟩
theorem mem_support_realRun_zero (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (r : Regs w K) (m : Mem w) (h : Hist w) (x : Option (Hist w)) :
    x ∈ (realRun M fuel O A 0 r m h).support ↔ x = some h := by
  simp [realRun]
theorem prefix_of_mem_support_realRun (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (A : Adversary w N) : ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w),
      some h' ∈ (realRun M fuel O A T r m h).support → h <+: h' ∧ h'.length = h.length + T := by
  intro T
  induction T with
  | zero => intro r m h h' hh; rw [mem_support_realRun_zero] at hh; cases hh; simp
  | succ T ih =>
    intro r m h h' hh
    obtain ⟨r', m', tr, -, hh⟩ := (mem_support_realRun_succ _ _ _ _ _ _ _ _ _).mp hh
    obtain ⟨h1, h2⟩ := ih _ _ _ _ hh
    refine ⟨(List.prefix_append _ _).trans h1, ?_⟩
    simp at h2; omega
theorem mem_support_realExp (M : Machine w K) (fuel : ℕ) (A : Adversary w N) (T : ℕ)
    (x : Option (Hist w)) :
    x ∈ (realExp M fuel A T).support ↔
      ∃ O, x ∈ (realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support := by
  simp [realExp]
end OblivRAMLib
end
section
set_option autoImplicit false
namespace Headline.Regmap
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Dict
variable {w : ℕ}
theorem getDS_setDS (r : Regs w 1021) (s : DS w) (hs : DSOk s) (hw : 1 ≤ w) :
    getDS (setDS r s) = s := by
  have : (fun i : Fin 17 => setDS r s (dR i)) = encDS s := by
    funext i
    have hi := i.isLt
    have h1 : 963 ≤ (dR i).val ∧ (dR i).val < 980 :=
      ⟨Nat.le_add_right 963 i, by show 963 + i.val < 980; omega⟩
    have h3 : (⟨(dR i).val - 963, by omega⟩ : Fin 17) = i :=
      Fin.ext (by show 963 + i.val - 963 = i.val; omega)
    show setDS r s (dR i) = encDS s i
    unfold setDS
    rw [dif_pos h1]
    exact congrArg (encDS s) h3
  rw [getDS, this, decDS_encDS s hs hw]
end Headline.Regmap
end
section
set_option autoImplicit false
namespace Headline.PExec
open OblivRAM Headline.Dict
variable {w : ℕ} {σ : Type}
theorem allSt_append {P Q R : σ → Prop} : ∀ (p q : List (LIns σ w)) (s : σ),
    AllSt P R p s → (∀ t, R t → AllSt P Q q t) → AllSt P Q (p ++ q) s := by
  intro p
  induction p with
  | nil => intro q s h hq; exact hq s h
  | cons i p ih =>
    intro q s h hq
    cases i with
    | rd a u => exact ⟨h.1, fun v => ih q _ (h.2 v) hq⟩
    | wr a v u => exact ⟨h.1, ih q _ h.2 hq⟩
    | up u => exact ⟨h.1, ih q _ h.2 hq⟩
theorem allSt_of_pres {I : σ → Prop} : ∀ (p : List (LIns σ w)), (∀ i ∈ p, IPres I i) →
    ∀ s, I s → AllSt I I p s := by
  intro p
  induction p with
  | nil => intro _ s hs; exact hs
  | cons i p ih =>
    intro hp s hs
    have hi := hp i (by simp)
    have hp' : ∀ j ∈ p, IPres I j := fun j hj => hp j (by simp [hj])
    cases i with
    | rd a u => exact ⟨hs, fun v => ih hp' _ (hi s v hs)⟩
    | wr a v u => exact ⟨hs, ih hp' _ (hi s hs)⟩
    | up u => exact ⟨hs, ih hp' _ (hi s hs)⟩
theorem pres_probe {B base len b : ℕ} (hl : len ≤ B) : IPres (Bd B) (probe (w := w) base len b) := by
  intro s v h
  dsimp only
  split_ifs with hc
  · exact ⟨h.1, by simp only; have := Nat.one_le_two_pow (n := b); omega, h.2.2⟩
  · exact h
theorem pres_probes {B base len : ℕ} (hl : len ≤ B) :
    ∀ (b : ℕ), ∀ i ∈ probes (w := w) base len b, IPres (Bd B) i := by
  intro b
  induction b with
  | zero => intro i hi; simp [probes] at hi
  | succ b ih =>
    intro i hi
    simp only [probes, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact pres_probe hl
    · exact ih i hi
theorem bd_accum {B len : ℕ} (s : DS w) (h : Bd B s) : Bd B (accum len s) := by
  unfold accum; split_ifs
  · exact h
  · exact h
theorem pres_fetch {B base len : ℕ} : ∀ i ∈ fetch (w := w) base len, IPres (Bd B) i := by
  intro i hi
  simp only [fetch, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · intro s v h; exact h
  · intro s v h; exact h
  · intro s v h; exact bd_accum _ h
theorem pres_srch {B base len nb : ℕ} (hl : len ≤ B) :
    ∀ i ∈ srch (w := w) base len nb, IPres (Bd B) i := by
  intro i hi
  simp only [srch, List.mem_cons, List.mem_append] at hi
  rcases hi with rfl | hi | hi
  · intro s h; exact ⟨h.1, Nat.zero_le _, h.2.2⟩
  · exact pres_probes hl nb i hi
  · exact pres_fetch i hi
theorem pres_lookL {B : ℕ} : ∀ (n i c : ℕ), 2 ^ (i + n) ≤ B →
    ∀ x ∈ lookL (w := w) n i c, IPres (Bd B) x := by
  intro n
  induction n with
  | zero => intro i c _ x hx; simp [lookL] at hx
  | succ n ih =>
    intro i c hB x hx
    simp only [lookL, List.mem_append] at hx
    rcases hx with hx | hx
    · refine pres_srch ?_ x hx
      have : 2 ^ i ≤ 2 ^ (i + (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      split_ifs <;> omega
    · exact ih (i + 1) (c / 2) (by rw [show i + 1 + n = i + (n + 1) by omega]; exact hB) x hx
theorem allSt_lookupP {B lv c bB nB nbB : ℕ} (hlv : 2 ^ lv ≤ B) (hnB : nB ≤ B) (s : DS w)
    (h : Bd B s) : AllSt (Bd B) (Bd B) (lookupP lv c bB nB nbB) s := by
  refine allSt_of_pres _ (fun x hx => ?_) s h
  simp only [lookupP, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx
  · intro t ht; exact ht
  · exact pres_lookL lv 0 c (by simpa using hlv) x hx
  · exact pres_srch hnB x hx
theorem advS_kpj (la lb : ℕ) (s : DS w) :
    (advS la lb s).key = s.key ∧ (advS la lb s).pos + (advS la lb s).j = s.pos + s.j + 1 := by
  unfold advS; split_ifs <;> simp <;> omega
theorem rdH_kpj (c : Fin 3) (s : DS w) (v : Word w) :
    (if s.fl then { s with hx := Function.update s.hx c v }
      else { s with hy := Function.update s.hy c v }).key = s.key ∧
    (if s.fl then { s with hx := Function.update s.hx c v }
      else { s with hy := Function.update s.hy c v }).pos = s.pos ∧
    (if s.fl then { s with hx := Function.update s.hx c v }
      else { s with hy := Function.update s.hy c v }).j = s.j := by
  split_ifs <;> simp
theorem allSt_mStep {B a la b lb d : ℕ} (t : DS w) (hk : t.key < 2 ^ w)
    (hpj : t.pos + t.j + 1 ≤ B) :
    AllSt (Bd B) (fun t' => t'.key = t.key ∧ t'.pos + t'.j = t.pos + t.j + 1)
      (mStep a la b lb d) t := by
  have h0 : Bd B t := ⟨hk, by omega, by omega⟩
  obtain ⟨e1, e2⟩ := advS_kpj la lb t
  have h1 : Bd B (advS la lb t) := ⟨by rw [e1]; exact hk, by omega, by omega⟩
  simp only [mStep, emitW, rdH, AllSt, id]
  refine ⟨h0, h0, h0, h0, h1, fun v1 => ?_⟩
  obtain ⟨k1, p1, j1⟩ := rdH_kpj 0 (advS la lb t) v1
  refine ⟨⟨by rw [k1, e1]; exact hk, by rw [p1]; exact h1.2.1, by rw [j1]; exact h1.2.2⟩,
    fun v2 => ?_⟩
  obtain ⟨k2, p2, j2⟩ := rdH_kpj 1 _ v2
  refine ⟨⟨by rw [k2, k1, e1]; exact hk, by rw [p2, p1]; exact h1.2.1,
    by rw [j2, j1]; exact h1.2.2⟩, fun v3 => ?_⟩
  obtain ⟨k3, p3, j3⟩ := rdH_kpj 2 _ v3
  exact ⟨by rw [k3, k2, k1, e1], by rw [p3, j3, p2, j2, p1, j1, e2]⟩
theorem allSt_mSteps {B a la b lb d : ℕ} (hL : la + lb ≤ B) : ∀ (T : ℕ) (t : DS w),
    t.key < 2 ^ w → t.pos + t.j + T ≤ la + lb → AllSt (Bd B) (Bd B) (mSteps a la b lb d T) t := by
  intro T
  induction T with
  | zero =>
    intro t hk hpj
    exact ⟨hk, by omega, by omega⟩
  | succ T ih =>
    intro t hk hpj
    simp only [mSteps]
    refine allSt_append _ _ t (allSt_mStep t hk (by omega)) fun t' ht' => ih t' ?_ ?_
    · rw [ht'.1]; exact hk
    · omega
theorem allSt_mergeP {B a la b lb d : ℕ} (hL : la + lb ≤ B) (s : DS w) (h : Bd B s) :
    AllSt (Bd B) (Bd B) (mergeP a la b lb d) s := by
  simp only [mergeP]
  refine allSt_append (R := fun t : DS w => t.key = s.key ∧ t.pos = 0 ∧ t.j = 0) _ _ s ?_
    fun t ht => allSt_mSteps hL (la + lb) t (by rw [ht.1]; exact h.1)
      (by rw [ht.2.1, ht.2.2]; omega)
  have b0 : ∀ t : DS w, t.key = s.key → Bd B { t with pos := 0, j := 0 } :=
    fun t ht => ⟨by simp only; rw [ht]; exact h.1, Nat.zero_le _, Nat.zero_le _⟩
  simp only [mInit, rdX, rdY, AllSt]
  exact ⟨h, b0 s rfl, fun _ => ⟨b0 s rfl, fun _ => ⟨b0 s rfl, fun _ => ⟨b0 s rfl,
    fun _ => ⟨b0 s rfl, fun _ => ⟨b0 s rfl, fun _ => by simp⟩⟩⟩⟩⟩⟩
theorem allSt_insP {B : ℕ} : ∀ (n i c : ℕ), 2 ^ (i + n) ≤ B → ∀ s : DS w, Bd B s →
    AllSt (Bd B) (Bd B) (insP n i c) s := by
  intro n
  induction n with
  | zero => intro i c _ s h; exact h
  | succ n ih =>
    intro i c hB s h
    have h2 : 2 ^ i + 2 ^ i ≤ B := by
      have : 2 ^ (i + 1) ≤ 2 ^ (i + (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this; omega
    simp only [insP]
    split_ifs
    · exact allSt_append _ _ s (allSt_mergeP h2 s h) fun t ht =>
        ih (i + 1) (c / 2) (by rw [show i + 1 + n = i + (n + 1) by omega]; exact hB) t ht
    · exact allSt_mergeP (by omega) s h
theorem allSt_insertP {B lv c : ℕ} (hlv : 2 ^ lv ≤ B) (s : DS w) (h : Bd B s) :
    AllSt (Bd B) (Bd B) (insertP lv c) s := by
  simp only [insertP, insW]
  refine allSt_append _ _ s ?_ fun t ht => allSt_insP lv 0 c (by simpa using hlv) t ht
  exact ⟨h, h, h, h⟩
end Headline.PExec
end
section
set_option autoImplicit false
namespace Headline.GCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap
variable {w : ℕ}
theorem gcnt_lt (r : Regs w 1021) : gcnt r < 2 ^ w * 2 ^ w := by
  unfold gcnt
  have h1 := (r gHi).isLt
  have h2 := (r gLo).isLt
  calc (r gHi).val * 2 ^ w + (r gLo).val < (r gHi).val * 2 ^ w + 2 ^ w := by omega
    _ = ((r gHi).val + 1) * 2 ^ w := by ring
    _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h1
end Headline.GCall
end
section
set_option autoImplicit false
namespace Headline.CCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall
variable {w : ℕ}
theorem sv_succ (sb : ℕ) (r : Regs w 1021) (mem : Mem w) (j : ℕ) (hj : j < 990) :
    Function.update (svMem sb r mem j) (sb + j) (r (wI j)) = svMem sb r mem (j + 1) := by
  funext x
  simp only [svMem, Function.update_apply]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | omega | (subst h1; congr 2; omega)
theorem setLx_wI (r : Regs w 1021) (i j : ℕ) (hj : j < 990) : setLx r i (wI j) = r (wI j) := by
  simp only [setLx]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; rw [wI_val hj] at this; simp [lxR, cR] at this; omega
section loops
variable (N : Machine w 1021) (O : Oracle w) (sb : ℕ) (nxt : Regs w 1021 → Regs w 1021)
  (hw : 990 < 2 ^ w)
include hw in
theorem det_sv (r0 : Regs w 1021) (mem : Mem w)
    (hS : ∀ i ≤ 990, N.step (setLx r0 i) = svOp sb nxt (setLx r0 i)) :
    DetExec N O (setLx r0 0) mem (nxt (setLx r0 990)) (svMem sb r0 mem 990) (svTr sb 990) 991 := by
  have hit : ∀ j < 990, DetExec N O (setLx r0 j) (svMem sb r0 mem j)
      (setLx r0 (j + 1)) (svMem sb r0 mem (j + 1)) [(true, sb + j)] 1 := by
    intro j hj
    have hx := lx_setLx r0 (i := j) (by omega)
    have hst : N.step (setLx r0 j) = .write (sb + j) (r0 (wI j)) (setLx r0 (j + 1)) := by
      rw [hS j (by omega), svOp, if_pos (by omega), hx, setLx_wI r0 j j hj]
      simp only [setLx, Function.update_idem]
    have := DetExec.write (O := O) (m := svMem sb r0 mem j) hst (DetExec.refl _ _)
    rw [sv_succ sb r0 mem j hj] at this
    exact this
  have h1 := DetExec.iter (M := N) (O := O) (fun j => setLx r0 j) (fun j => svMem sb r0 mem j)
    (fun j => [(true, sb + j)]) 1 990 hit
  have hst : N.step (setLx r0 990) = .sample 1 Nat.one_pos (fun _ => nxt (setLx r0 990)) := by
    rw [hS 990 le_rfl, svOp, if_neg (by rw [lx_setLx _ (by omega)]; omega)]
  have h2 := DetExec.skip (O := O) hst (DetExec.refl _ (svMem sb r0 mem 990))
  have h0 : svMem sb r0 mem 0 = mem := by funext x; simp only [svMem]; rw [if_neg (by omega)]
  have := h1.trans h2
  simp only [h0] at this
  refine this.cast ?_ (by norm_num)
  rw [List.append_nil, flatMap_single]; rfl
end loops
theorem rd_setLx (r : Regs w 1021) (i : ℕ) : rd hC9 (setLx r i) = rd hC9 r := by
  funext j
  simp only [rd, setLx]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; have := j.isLt; simp [lxR, cR] at *; omega
theorem svMem_out (sb : ℕ) (r : Regs w 1021) (M : Mem w) (x : ℕ) (hx : x < sb ∨ sb + 990 ≤ x) :
    svMem sb r M 990 x = M x := by
  simp only [svMem]; rw [if_neg (by omega)]
section call
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
noncomputable def ccW (c : GCallS w 990) (sb F : ℕ) (nxt2 : Regs w 1021 → Regs w 1021)
    (rL : Regs w 1021) (mem : Mem w) (f : ℕ) : PMF (Option (Regs w 1021 × Mem w × Trace)) :=
  (c.M.run O f (rd hC9 rL) (view c.base c.Sp mem)).bind fun
    | none => PMF.pure none
    | some (ri, mi, ti) =>
      if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt rL + ti.length ≤ c.C then
        (N.run O F (nxt2 (setLx (gpost c rL ri ti.length) 990))
          (svMem sb (gpost c rL ri ti.length) (merge c.base c.Sp mem mi) 990)).map
          (Machine.appendOut (ldTr sb 990 ++ (relT c.base ti ++ svTr sb 990)))
      else PMF.pure none
include hsel hdep in
theorem ccall_ge (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (hw : 990 < 2 ^ w)
    (sb F f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021) (r0 : Regs w 1021) (mem : Mem w)
    (hL : ∀ i ≤ 990, N.step (setLx (ldW sb r0 mem i) i) = ldOp sb nxt (setLx (ldW sb r0 mem i) i))
    (hselL : sel (nxt (setLx (ldW sb r0 mem 990) 990)) = some c)
    (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
    (hS : ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
      N.step (setLx (gpost c (nxt (setLx (ldW sb r0 mem 990) 990)) ri k) i) =
        svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r0 mem 990) 990)) ri k) i)) :
    LeS (ccW N O c sb F nxt2 (nxt (setLx (ldW sb r0 mem 990) 990)) mem f)
      (N.run O (991 + (f + 1 + (991 + F))) (setLx r0 0) mem) := by
  set rL := nxt (setLx (ldW sb r0 mem 990) 990) with hrL
  rw [run_det (det_ld N O sb nxt hw r0 mem hL)]
  have hge := run_gcall_ge hC9 (le_refl 990) N sel hsel hdep O c hC (991 + F) f rL mem hselL
  have e : ccW N O c sb F nxt2 rL mem f =
      ((c.M.run O f (rd hC9 rL) (view c.base c.Sp mem)).bind (gcontK N O (991 + F) c rL mem)).map
        (Machine.appendOut (ldTr sb 990)) := by
    rw [PMF.map_bind]
    simp only [ccW]
    congr 1; funext o
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp [gcontK, Machine.appendOut, PMF.pure_map]
    · simp only [gcontK]
      split_ifs with hg
      · have h0 : setLx (gpost c rL ri ti.length) 0 = gpost c rL ri ti.length := by
          simp only [setLx, gpost]; rw [← hret]; exact Function.update_eq_self _ _
        have hd := det_sv N O sb nxt2 hw (gpost c rL ri ti.length) (merge c.base c.Sp mem mi)
          (hS ri ti.length)
        rw [h0] at hd
        rw [run_det hd, PMF.map_comp, PMF.map_comp, appendOut_appendOut, appendOut_appendOut,
          List.append_assoc]
      · simp [Machine.appendOut, PMF.pure_map]
  rw [e]
  exact leS_map _ _ hge _
end call
end Headline.CCall
end
section
set_option autoImplicit false
namespace Headline.XLoop
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall
variable {w : ℕ}
noncomputable def glK (G : Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))) :
    GOp w → ℕ → Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))
  | .rd a u, j, r, m => (G (nxL r j (u (getDS r) (m a))) m).map (Machine.appendOut [(false, a)])
  | .wr a v, j, r, m => (G (nxL r j (getDS r)) (Function.update m a (v (getDS r)))).map
      (Machine.appendOut [(true, a)])
  | .nop, j, r, m => G (nxL r j (getDS r)) m
theorem glue_run (N : Machine w 1021) (O : Oracle w) (g : GOp w) (j F : ℕ) (r : Regs w 1021)
    (m : Mem w) (hs : N.step r = glOp g j r) :
    N.run O (1 + F) r m = glK (N.run O F) g j r m := by
  cases g with
  | rd a u =>
    have h := run_det (DetExec.read (O := O) (m := m) hs (DetExec.refl _ m)) F
    rw [show 0 + 1 + F = 1 + F by omega] at h
    exact h
  | wr a v =>
    have h := run_det (DetExec.write (O := O) (m := m) hs (DetExec.refl _ _)) F
    rw [show 0 + 1 + F = 1 + F by omega] at h
    exact h
  | nop =>
    have h := run_det (DetExec.skip (O := O) (m := m) hs (DetExec.refl _ m)) F
    rw [show 0 + 1 + F = 1 + F by omega, appendOut_nil, PMF.map_id] at h
    exact h
theorem glK_mono (G G' : Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace)))
    (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w)
    (h : ∀ s m', LeS (G (nxL r j s) m') (G' (nxL r j s) m')) :
    LeS (glK G g j r m) (glK G' g j r m) := by
  cases g with
  | rd a u => exact leS_map _ _ (h _ _) _
  | wr a v => exact leS_map _ _ (h _ _) _
  | nop => exact h _ _
theorem lx_stab {r r' : Regs w 1021} (h : Stab r r') : lxOf r = lxOf r' := by
  simp only [lxOf]; rw [h lxR (by decide) (by decide) (by decide) (by decide) (by decide)]
theorem stab_setLx_iff (r : Regs w 1021) (i : ℕ) : pcOf (setLx r i) = pcOf r ∧
    mdOf (setLx r i) = mdOf r := by
  simp only [pcOf, mdOf, setLx]
  exact ⟨by rw [Function.update_of_ne (by decide)], by rw [Function.update_of_ne (by decide)]⟩
theorem lx_nxL (r : Regs w 1021) {j : ℕ} (hj : j + 1 < 2 ^ w) (s : DS w) :
    lxOf (nxL r j s) = j + 1 := by
  simp only [nxL, lxOf, setPc]; rw [Function.update_of_ne (by decide)]
  exact lx_setLx _ hj
theorem pc_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : pcOf (nxL r j s) = 0 := by
  simp only [nxL]; exact pc_setPc _ (Nat.two_pow_pos w)
theorem md_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : mdOf (nxL r j s) = mdOf r := by
  simp only [nxL]; rw [md_setPc, (stab_setLx_iff _ _).2, md_setDS]
theorem lx_ext (r : Regs w 1021) (x : Regs w 960) : lxOf (ext r x) = lxOf r := by
  simp only [lxOf]; rw [ext_hi r x lxR (by decide)]
section loop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w) (F : ℕ)
noncomputable def lpW : ℕ → ℕ → Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))
  | 0, _, r, mem => N.run O F r mem
  | k + 1, j, r, mem =>
    (pexec MP O fP NP hNP (q j) (getDS r) (rd hP r) (view base Sp mem)).bind
      (dkG base Sp C (fun r' m' => glK (lpW k (j + 1)) (g j) j r' m') (q j) r mem)
def lfuel : ℕ → ℕ → ℕ
  | 0, _ => F
  | k + 1, j => dfuel (1 + lfuel k (j + 1)) fP (q j)
variable (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP base Sp C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
include hInP hInX in
theorem inP_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) (h : InP r) : InP (nxL r j s) := by
  simp only [nxL]
  exact hInP _ _ (stab_setPc _ _) (hInX _ _ (hInP _ _ (stab_setDS _ _) h))
include hInP hInX hst hgl hw hlen hn hC hI in
theorem loop_ge : ∀ (k j : ℕ) (r : Regs w 1021) (mem : Mem w), j + k = n → InP r → lxOf r = j →
    pcOf r = 0 → mdOf r = 0 →
    LeS (lpW N O fP MP base Sp C NP hNP q g F k j r mem) (N.run O (lfuel fP q F k j) r mem) := by
  intro k
  induction k with
  | zero => intro j r mem _ _ _ _ _; exact leS_refl _
  | succ k ih =>
    intro j r mem hjk hP hx hpc hm
    have hj : j < n := by omega
    have hD := dop_ge_pexec N O (1 + lfuel fP q F k (j + 1)) fP MP base Sp C NP hNP (q j)
      (fun r => InP r ∧ lxOf r = j)
      (fun r r' hs h => ⟨hInP r r' hs h.1, (lx_stab hs).trans h.2⟩)
      (fun r h1 h2 => hst j r hj h1.1 h1.2 h2) hw (hlen j hj) hC (q j) r mem ⟨hP, hx⟩ hm
      (by rw [hpc]; rfl) (hI j hj _ (bd_getDS r))
    refine leS_trans ?_ hD
    rw [dk_eq]
    simp only [lpW]
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨rP, mP, hs⟩
    · exact leS_refl _
    · simp only [dkG]
      split_ifs
      · refine leS_map _ _ ?_ _
        obtain ⟨d1, d2, d3⟩ := dctl_props (q j) r hs (by rw [hpc]; simpa using hlen j hj)
        set r' := ext (dctl (q j) r hs) rP
        have e1 : InP r' := hInP _ _ (stab_ext _ _) (hInP _ _ d1 hP)
        have e2 : lxOf r' = j := by rw [lx_ext, lx_stab d1, hx]
        have e3 : pcOf r' = (q j).length := by rw [pc_ext, d2, hpc, Nat.zero_add]
        have e4 : mdOf r' = 0 := by rw [md_ext]; exact d3 hm
        rw [glue_run N O (g j) j _ r' _ (hgl j r' hj e1 e2 e3 e4)]
        refine glK_mono _ _ (g j) j r' _ fun s m' => ?_
        exact ih (j + 1) _ m' (by omega) (inP_nxL InP hInP hInX r' j s e1)
          (lx_nxL r' (by omega) s) (pc_nxL r' j s) (by rw [md_nxL, e4])
      · exact leS_refl _
end loop
theorem allSt_qX (a0 j : ℕ) (s : DS w) (h : Bd (2 ^ w - 1) s) :
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (qX a0 j) s :=
  ⟨h, fun _ => h⟩
theorem allSt_qB (bB j : ℕ) (s : DS w) (h : Bd (2 ^ w - 1) s) :
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (qB bB j) s := by
  cases j with
  | zero => exact h
  | succ j => exact ⟨h, h⟩
end Headline.XLoop
end
section
set_option autoImplicit false
namespace Headline.Flat
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop
variable {w : ℕ}
theorem bd_lt : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
theorem getDS_dctl (hw : 1 ≤ w) : ∀ (q : List (LIns (DS w) w)) (R : Regs w 1021) (hs : Hist w),
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) q (getDS R) →
      getDS (dctl q R hs) = (aexec q (getDS R) (hs.map Prod.fst)).1 := by
  intro q
  induction q with
  | nil => intros; rfl
  | cons i q ih =>
    intro R hs h
    have hh : (hs.map Prod.fst).headD (Word.zero w) = (hs.headD (Word.zero w, [])).1 := by
      cases hs <;> rfl
    have ht : (hs.map Prod.fst).tail = hs.tail.map Prod.fst := by
      cases hs <;> rfl
    cases i with
    | up u =>
      have e : getDS (setPc (setDS R (u (getDS R))) (pcOf R + 1)) = u (getDS R) := by
        rw [getDS_setPc, getDS_setDS']
        exact nrm_eq_of_bd bd_lt hw _ (allSt_head _ _ h.2)
      simp only [dctl, aexec]
      rw [ih _ _ (by rw [e]; exact h.2), e]
    | rd a u =>
      have e : getDS (dstepR R (u (getDS R) (hs.headD (Word.zero w, [])).1)
          (gcnt R + (hs.headD (Word.zero w, [])).2.length) (pcOf R + 1)) =
          u (getDS R) (hs.headD (Word.zero w, [])).1 := by
        rw [getDS_dstepR]; exact nrm_eq_of_bd bd_lt hw _ (allSt_head _ _ (h.2 _))
      simp only [dctl, aexec]
      rw [ih _ _ (by rw [e]; exact h.2 _), e, hh, ht]
    | wr a v u =>
      have e : getDS (dstepR R (u (getDS R))
          (gcnt R + (hs.headD (Word.zero w, [])).2.length) (pcOf R + 1)) = u (getDS R) := by
        rw [getDS_dstepR]; exact nrm_eq_of_bd bd_lt hw _ (allSt_head _ _ h.2)
      simp only [dctl, aexec]
      rw [ih _ _ (by rw [e]; exact h.2), e, ht]
end Headline.Flat
end
section
set_option autoImplicit false
namespace Headline.BCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.CCall
variable {w : ℕ}
theorem z_succ (r : Regs w 1021) (j : ℕ) (hj : j < 990) :
    setLx (Function.update (setLx (zW r j) j) (wI j) (Word.zero w)) (j + 1) =
      setLx (zW r (j + 1)) (j + 1) :=
  ld_succ 0 r (fun _ => Word.zero w) j hj
section zloop
variable (N : Machine w 1021) (O : Oracle w) (nxt : Regs w 1021 → Regs w 1021) (hw : 990 < 2 ^ w)
include hw in
theorem det_z (r0 : Regs w 1021) (mem : Mem w)
    (hZ : ∀ i ≤ 990, N.step (setLx (zW r0 i) i) = zOp nxt (setLx (zW r0 i) i)) :
    DetExec N O (setLx r0 0) mem (nxt (setLx (zW r0 990) 990)) mem [] 991 := by
  have hit : ∀ j < 990, DetExec N O (setLx (zW r0 j) j) mem
      (setLx (zW r0 (j + 1)) (j + 1)) mem [] 1 := by
    intro j hj
    have hx := lx_setLx (zW r0 j) (i := j) (by omega)
    have hst : N.step (setLx (zW r0 j) j) = .sample 1 Nat.one_pos
        (fun _ => setLx (Function.update (setLx (zW r0 j) j) (wI j) (Word.zero w)) (j + 1)) := by
      rw [hZ j (by omega), zOp, if_pos (by omega), hx]
    have := DetExec.skip (O := O) hst (DetExec.refl _ mem)
    rw [z_succ r0 j hj] at this
    exact this
  have h1 := DetExec.iter (M := N) (O := O) (fun j => setLx (zW r0 j) j) (fun _ => mem)
    (fun _ => []) 1 990 hit
  have hst : N.step (setLx (zW r0 990) 990) =
      .sample 1 Nat.one_pos (fun _ => nxt (setLx (zW r0 990) 990)) := by
    rw [hZ 990 le_rfl, zOp, if_neg (by rw [lx_setLx _ (by omega)]; omega)]
  have h2 := DetExec.skip (O := O) hst (DetExec.refl _ mem)
  have := h1.trans h2
  have e0 : zW r0 0 = r0 := ldW_zero 0 r0 _
  simp only [e0] at this
  refine this.cast ?_ (by norm_num)
  simp
end zloop
end Headline.BCall
end
section
namespace PerfORAM
open OblivRAM OblivRAMLib
variable {w K : ℕ}
def prependOut (t : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t ++ x.2.2)
theorem prependOut_nil : (prependOut (w := w) (K := K) []) = id := by
  funext x; cases x <;> simp [prependOut]
theorem prependOut_append (t1 t2 : Trace) :
    (prependOut (w := w) (K := K) t1) ∘ prependOut t2 = prependOut (t1 ++ t2) := by
  funext x; cases x <;> simp [prependOut]
theorem _root_.OblivRAMLib.DetExec.run_prefix {M : Machine w K} {O : Oracle w} {r m r' m' t k}
    (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (k + f) r m = (M.run O f r' m').map (prependOut t) := by
  induction h with
  | refl r m => intro f; simp [prependOut_nil, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
end PerfORAM
end
section
namespace PerfORAM.EmbedR
open OblivRAM OblivRAMLib
variable {w : ℕ}
def KeptR (i : Fin (1021 + 3)) : Prop := ¬ Scratch i ∧ i ≠ iG ∧ i ≠ iGh
instance instNeZeroNatMWord_solutions (g : G w) : NeZero g.m := ⟨g.m_pos.ne'⟩
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem vReg_val {j : ℕ} (hj : j < 1021) : (vReg j).val = 3 + j := by
  simp [vReg, Nat.mod_eq_of_lt (show 3 + j < 1024 by omega)]
theorem vReg_scratch {j : ℕ} (hj : j < 512) : Scratch (vReg j) := by
  left; rw [vReg_val (by omega)]; omega
theorem vReg_ne_J {j : ℕ} (hj : j < 512) : vReg j ≠ iJ := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iJ] at this; omega
theorem vReg_ne_R {j : ℕ} (hj : j < 512) : vReg j ≠ iR := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iR] at this; omega
theorem vReg_ne_G {j : ℕ} (hj : j < 512) : vReg j ≠ iG := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iG] at this; omega
theorem vReg_ne_Gh {j : ℕ} (hj : j < 512) : vReg j ≠ iGh := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iGh] at this; omega
theorem vReg_inj {i j : ℕ} (hi : i < 512) (hj : j < 512) (h : vReg i = vReg j) : i = j := by
  have := congrArg Fin.val h; rw [vReg_val (by omega), vReg_val (by omega)] at this; omega
theorem kept_ne_scratch {i j : Fin (1021 + 3)} (hi : KeptR i) (hj : Scratch j) : i ≠ j := by
  rintro rfl; exact hi.1 hj
theorem idx_upd (r : Rg w) (i : Fin (1021 + 3)) (v : Word w) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    idx (Function.update r i v) = idx r := by
  unfold idx; rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
theorem scratch_ne_G {i : Fin (1021 + 3)} (h : Scratch i) : i ≠ iG := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iG] at h
  · decide
  · decide
theorem scratch_ne_Gh {i : Fin (1021 + 3)} (h : Scratch i) : i ≠ iGh := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iGh] at h
  · decide
  · decide
theorem idx_setIdx (r : Rg w) (n : ℕ) (hn : n < 2 ^ w * 2 ^ w) : idx (setIdx r n) = n := by
  unfold idx setIdx
  rw [Function.update_self, Function.update_of_ne (by decide : iG ≠ iGh), Function.update_self]
  rw [ofNat_val (Nat.mod_lt _ (Nat.two_pow_pos w)), ofNat_val (Nat.div_lt_of_lt_mul hn)]
  exact Nat.div_add_mod' n (2 ^ w)
theorem setIdx_idx (r : Rg w) : setIdx r (idx r) = r := by
  have hlt : (r iG).val < 2 ^ w := (r iG).isLt
  have h1 : idx r % 2 ^ w = (r iG).val := by unfold idx; rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hlt
  have h2 : idx r / 2 ^ w = (r iGh).val := by
    unfold idx; rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt, add_zero]
  funext i
  unfold setIdx
  by_cases hi : i = iGh
  · subst hi; rw [Function.update_self, h2]; exact Fin.ext (ofNat_val (r iGh).isLt)
  · rw [Function.update_of_ne hi]
    by_cases hi' : i = iG
    · subst hi'; rw [Function.update_self, h1]; exact Fin.ext (ofNat_val hlt)
    · rw [Function.update_of_ne hi']
theorem setIdx_setIdx (r : Rg w) (a b : ℕ) : setIdx (setIdx r a) b = setIdx r b := by
  funext i; unfold setIdx
  by_cases hi : i = iGh
  · subst hi; simp
  · by_cases hi' : i = iG
    · subst hi'; simp [Function.update_of_ne (by decide : iG ≠ iGh)]
    · simp [Function.update_of_ne hi, Function.update_of_ne hi']
theorem setIdx_kept (r : Rg w) (n : ℕ) (i : Fin (1021 + 3)) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    setIdx r n i = r i := by
  unfold setIdx; rw [Function.update_of_ne h2, Function.update_of_ne h1]
def Clean (r : Rg w) : Prop := ∀ i, Scratch i → r i = Word.zero w
noncomputable def memW (g : G w) (mem : Mem w) (ρ : Fin g.m) : ℕ → Mem w
  | 0 => mem
  | j + 1 => if h : j < g.k then
      Function.update (memW g mem ρ j) (g.addr ⟨j, h⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, h⟩)
    else memW g mem ρ j
theorem memW_apply (g : G w) (mem : Mem w) (ρ : Fin g.m) :
    ∀ j ≤ g.k, ∀ a, memW g mem ρ j a =
      if h : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a then
        g.f (fun i => mem (g.addr i)) ρ (Classical.choose h) else mem a := by
  intro j
  induction j with
  | zero => intro _ a; simp [memW]
  | succ j ih =>
    intro hj a
    simp only [memW, dif_pos (show j < g.k by omega)]
    by_cases ha : g.addr ⟨j, by omega⟩ = a
    · subst ha
      rw [Function.update_self]
      have hex : ∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = g.addr ⟨j, by omega⟩ :=
        ⟨⟨j, by omega⟩, by simp, rfl⟩
      rw [dif_pos hex]
      have := (Classical.choose_spec hex).2
      rw [g.addr_inj this]
    · rw [Function.update_of_ne (Ne.symm ha), ih (by omega) a]
      have hiff : (∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a) ↔
          (∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = a) := by
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          refine ⟨i, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply ha; rw [← h]; congr 1; exact Fin.ext hi.symm
      by_cases hex : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a
      · rw [dif_pos hex, dif_pos (hiff.mp hex)]
        congr 1
        exact g.addr_inj ((Classical.choose_spec hex).2.trans (Classical.choose_spec (hiff.mp hex)).2.symm)
      · rw [dif_neg hex, dif_neg (fun h => hex (hiff.mpr h))]
theorem memW_full (g : G w) (mem : Mem w) (ρ : Fin g.m) : memW g mem ρ g.k = g.apply mem ρ := by
  funext a
  rw [memW_apply g mem ρ g.k le_rfl a]
  unfold OblivCircuit.Gate.apply
  have hiff : (∃ i : Fin g.k, (i : ℕ) < g.k ∧ g.addr i = a) ↔ (∃ i, g.addr i = a) :=
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  by_cases hex : ∃ i, g.addr i = a
  · rw [dif_pos (hiff.mpr hex), dif_pos hex]
    congr 1
    exact g.addr_inj ((Classical.choose_spec (hiff.mpr hex)).2.trans (Classical.choose_spec hex).symm)
  · rw [dif_neg (fun h => hex (hiff.mp h)), dif_neg hex]
section run
variable (c : Circ w) (M : Machine w 1021) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)
include hQ hM in
theorem gate_run (g : G w) (gi : ℕ) (hg : gateAt c gi = some g) (hk : g.k ≤ 512)
    (hm : g.m ≤ 2 ^ w) (h2k : 2 * g.k + 2 < 2 ^ w) (_hgi : gi + 1 < 2 ^ w * 2 ^ w)
    (r : Rg w) (mem : Mem w) (hQr : Q r) (hC : Clean r) (hG : idx r = gi) :
    ∀ f, M.run O (2 * g.k + 2 + f) r mem =
      (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
        (M.run O f (setIdx r (gi + 1)) (g.apply mem ρ)).map (prependOut (gateTrace g)) := by
  have hJGh : iJ ≠ iGh := by decide
  have hJG : iJ ≠ iG := by decide
  have hRG : iR ≠ iG := by decide
  have hRGh : iR ≠ iGh := by decide
  have hRJ : iR ≠ iJ := by decide
  have hgn : gateAt c gi ≠ none := by rw [hg]; simp
  have hJ0 : (r iJ).val = 0 := by rw [hC iJ (Or.inr (Or.inr rfl))]; rfl
  have hread : ∀ j ≤ g.k, ∃ rj, DetExec M O r mem rj mem
      ((List.range j).map (fun i => (false, addrN g i))) j ∧ idx rj = gi ∧ (rj iJ).val = j ∧
      (∀ i < j, rj (vReg i) = mem (addrN g i)) ∧ (∀ i, i ≠ iJ → (∀ i' < j, i ≠ vReg i') → rj i = r i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨r, by simpa using DetExec.refl _ _, hG, hJ0, fun i hi => by omega,
        fun _ _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV, hKp⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => hKp i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
      have hs : M.step rj = .read (g.addr ⟨j, by omega⟩)
          (fun v => Function.update (Function.update rj (vReg j) v) iJ (Word.ofNat w (j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hj' : (rj iJ).val < g.k := by omega
        simp only [embedStep, hG', hg, dif_pos hj']
        simp only [hJ']
      refine ⟨_, (hex.trans (DetExec.read hs (DetExec.refl _ _))).cast ?_ rfl, ?_, ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ (vReg_ne_G (by omega)) (vReg_ne_Gh (by omega)), hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi
        rw [Function.update_of_ne (vReg_ne_J (by omega))]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; simp [addrN, show i < g.k by omega]
        · rw [Function.update_of_ne, hV i (by omega)]
          intro h; exact hij (vReg_inj (by omega) (by omega) h)
      · intro i hi1 hi2
        rw [Function.update_of_ne hi1, Function.update_of_ne (hi2 j (by omega)),
          hKp i hi1 (fun i' hi' => hi2 i' (by omega))]
  obtain ⟨rk, hexk, hGk, hJk, hVk, hKk⟩ := hread g.k le_rfl
  have hQk : Q rk := hQ r rk (fun i hi => hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
    (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
  have hsamp : M.step rk = .sample g.m g.m_pos (fun ρ => Function.update (Function.update rk iR
      (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))) := by
    rw [hM rk hQk (by rw [hGk]; exact hgn)]
    simp only [embedStep, hGk, hg, dif_neg (show ¬ (rk iJ).val < g.k by omega), dif_pos hJk]
  intro f
  rw [show 2 * g.k + 2 + f = g.k + ((g.k + 1 + f) + 1) by omega, hexk.run_prefix,
    Machine.run_succ_sample M O _ _ _ hsamp, PMF.map_bind]
  congr 1; funext ρ
  set r0 := Function.update (Function.update rk iR (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))
    with hr0
  have hrho : rhoOf g r0 = ρ := by
    unfold rhoOf
    have : (r0 iR).val = ρ.val := by
      rw [hr0, Function.update_of_ne hRJ, Function.update_self]; exact ofNat_val (lt_of_lt_of_le ρ.isLt hm)
    rw [dif_pos (by rw [this]; exact ρ.isLt)]; exact Fin.ext this
  have hwrite : ∀ j ≤ g.k, ∃ r', DetExec M O r0 mem r' (memW g mem ρ j)
      ((List.range j).map (fun i => (true, addrN g i))) j ∧ idx r' = gi ∧
      (r' iJ).val = g.k + 1 + j ∧ ∀ i, i ≠ iJ → r' i = r0 i := by
    intro j
    induction j with
    | zero => intro _; refine ⟨r0, by simpa [memW] using DetExec.refl _ _, ?_, ?_, fun _ _ => rfl⟩
              · rw [hr0, idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ hRG hRGh, hGk]
              · rw [hr0, Function.update_self]; exact ofNat_val (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => by
        rw [hV i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
          hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
            (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
      have hvals : vals rj g.k = fun i => mem (g.addr i) := by
        funext i; simp only [vals]
        rw [hV _ (vReg_ne_J (by omega)), hr0, Function.update_of_ne (vReg_ne_J (by omega)),
          Function.update_of_ne (vReg_ne_R (by omega)), hVk i i.isLt]; simp [addrN]
      have hrj : rhoOf g rj = ρ := by
        rw [← hrho]; unfold rhoOf; rw [hV iR hRJ]
      have hs : M.step rj = .write (g.addr ⟨j, by omega⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩)
          (Function.update rj iJ (Word.ofNat w (g.k + 1 + j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hfin : (⟨(rj iJ).val - g.k - 1, by omega⟩ : Fin g.k) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
        simp only [embedStep, hG', hg, dif_neg (show ¬ (rj iJ).val < g.k by omega),
          dif_neg (show ¬ (rj iJ).val = g.k by omega), dif_pos (show (rj iJ).val < 2 * g.k + 1 by omega)]
        rw [hfin, hvals, hrj, hJ']
      have hm' : memW g mem ρ (j + 1) = Function.update (memW g mem ρ j) (g.addr ⟨j, by omega⟩)
          (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩) := by
        simp [memW, show j < g.k by omega]
      rw [hm']
      refine ⟨_, (hex.trans (DetExec.write hs (DetExec.refl _ _))).cast ?_ (by omega), ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi; rw [Function.update_of_ne hi, hV i hi]
  obtain ⟨rw', hexw, hGw, hJw, hKw⟩ := hwrite g.k le_rfl
  have hQw : Q rw' := hQ r rw' (fun i hi => by
    rw [hKw i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
      hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
  have hskip : M.step rw' = .sample 1 Nat.one_pos (fun _ => advance rw') := by
    rw [hM rw' hQw (by rw [hGw]; exact hgn)]
    simp only [embedStep, hGw, hg, dif_neg (show ¬ (rw' iJ).val < g.k by omega),
      dif_neg (show ¬ (rw' iJ).val = g.k by omega), dif_neg (show ¬ (rw' iJ).val < 2 * g.k + 1 by omega)]
  have hadv : advance rw' = setIdx r (gi + 1) := by
    funext i
    unfold advance
    by_cases hs : Scratch i
    · rw [if_pos hs, setIdx_kept _ _ _ (scratch_ne_G hs) (scratch_ne_Gh hs), hC i hs]
    · rw [if_neg hs, hGw]
      by_cases h1 : i = iG
      · subst h1; unfold setIdx; rw [Function.update_of_ne (by decide), Function.update_self,
          Function.update_of_ne (by decide), Function.update_self]
      · by_cases h2 : i = iGh
        · subst h2; unfold setIdx; rw [Function.update_self, Function.update_self]
        · rw [setIdx_kept _ _ _ h1 h2, setIdx_kept _ _ _ h1 h2, hKw i (fun e => hs (Or.inr (Or.inr e))),
            hr0, Function.update_of_ne (fun e => hs (Or.inr (Or.inr e))),
            Function.update_of_ne (fun e => hs (Or.inr (Or.inl e))),
            hKk i (fun e => hs (Or.inr (Or.inr e))) (fun i' hi' e => hs (e ▸ vReg_scratch (by omega)))]
  rw [show g.k + 1 + f = g.k + (f + 1) by omega, hexw.run_prefix, Machine.run_succ_skip M O _ _ _ hskip, hadv, memW_full, PMF.map_comp,
    prependOut_append]
  rfl
include hQ hM in
theorem circuit_run (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w) :
    ∀ n gi (r : Rg w) (mem : Mem w) (d : Circ w), gi + n = c.length → c.drop gi = d →
      Q r → Clean r → idx r = gi → ∀ f,
      M.run O (2 * OblivCircuit.Circuit.cost d + 2 * d.length + f) r mem =
        (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d)).bind fun t =>
          (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run d t mem)).map
            (prependOut (circTrace d)) := by
  intro n
  induction n with
  | zero =>
    intro gi r mem d hn hd hQr hC hG f
    have : d = [] := by rw [← hd]; simp; omega
    subst this
    have hr : setIdx r c.length = r := by rw [← hn, add_zero, ← hG, setIdx_idx]
    simp only [OblivCircuit.Circuit.cost, List.map_nil, List.sum_nil, List.length_nil, mul_zero,
      zero_add, hr, circTrace, List.flatMap_nil, prependOut_nil, PMF.map_id]
    exact (PMF.bind_const _ _).symm
  | succ n ih =>
    intro gi r mem d hn hd hQr hC hG f
    obtain ⟨g, d', rfl⟩ : ∃ g d', d = g :: d' := by
      cases d with
      | nil => exfalso; have := congrArg List.length hd; simp at this; omega
      | cons g d' => exact ⟨g, d', rfl⟩
    have hgmem : g ∈ c := List.mem_of_mem_drop (by rw [hd]; simp)
    have hg : gateAt c gi = some g := by simp [gateAt, hd]
    have hd' : c.drop (gi + 1) = d' := by rw [← List.drop_drop, hd]; rfl
    have hcost : 2 * OblivCircuit.Circuit.cost (g :: d') + 2 * (g :: d').length + f =
        2 * g.k + 2 + (2 * OblivCircuit.Circuit.cost d' + 2 * d'.length + f) := by
      simp [OblivCircuit.Circuit.cost]; ring
    rw [hcost, gate_run c M O Q hQ hM g gi hg (hk g hgmem) (hm g hgmem) (h2k g hgmem) (by omega)
      r mem hQr hC hG]
    have hQ' : Q (setIdx r (gi + 1)) := hQ r _ (fun i hi => setIdx_kept _ _ _ hi.2.1 hi.2.2) hQr
    have hC' : Clean (setIdx r (gi + 1)) := fun i hi => by
      rw [setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]; exact hC i hi
    have hG' : idx (setIdx r (gi + 1)) = gi + 1 := idx_setIdx _ _ (by omega)
    simp_rw [ih (gi + 1) _ _ d' (by omega) hd' hQ' hC' hG' f, setIdx_setIdx]
    have hu : ∀ {β : Type} (F : Fin g.m × OblivCircuit.Circuit.Tape d' → PMF β),
        (PMF.uniformOfFintype (Fin g.m × OblivCircuit.Circuit.Tape d')).bind F =
          (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
            (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d')).bind fun t => F (ρ, t) := by
      intro β F
      rw [uniform_prod, PMF.bind_bind]
      congr 1; funext ρ; rw [PMF.bind_map]; rfl
    rw [eq_comm]
    refine (hu (fun t => PMF.map (prependOut (circTrace (g :: d')))
      (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run (g :: d') t mem)))).trans ?_
    congr 1; funext ρ
    rw [PMF.map_bind]
    congr 1; funext t
    rw [PMF.map_comp, prependOut_append]
    rfl
end run
end PerfORAM.EmbedR
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
theorem renC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxSample M := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
end PerfORAM.Circ
end
section
set_option autoImplicit false
namespace Headline.CPhase
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe Headline.Regmap Headline.GCall Headline.CCall Headline.BCall PerfORAM.EmbedR
variable {w : ℕ}
theorem kept_cR (i : ℕ) (h : i < 27) : KeptR (cR i h) := by
  have hc : (cR i h : Fin (1021 + 3)).val = 993 + i := rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro (h1 | h1 | h1)
    · rw [hc] at h1; omega
    · have := congrArg Fin.val h1; rw [hc, show (iR : Fin (1021 + 3)).val = 1020 from rfl] at this
      omega
    · have := congrArg Fin.val h1; rw [hc, show (iJ : Fin (1021 + 3)).val = 1022 from rfl] at this
      omega
  · intro h1; have := congrArg Fin.val h1
    rw [hc, show (iG : Fin (1021 + 3)).val = 1023 from rfl] at this; omega
  · intro h1; have := congrArg Fin.val h1
    rw [hc, show (iGh : Fin (1021 + 3)).val = 1021 from rfl] at this; omega
theorem idx_cpre (r : Regs w 1021) : idx (cpre r) = 0 :=
  idx_setIdx _ _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w))
theorem zW_win (r : Regs w 1021) (i : Fin (1021 + 3)) (h1 : 3 ≤ i.val) (h2 : i.val < 993) :
    zW r 990 i = Word.zero w := by
  simp only [zW, ldW]; rw [if_pos ⟨h1, by omega⟩]
theorem clean_cpre_zW (r : Regs w 1021) (k : ℕ) : Clean (cpre (setLx (zW r 990) k)) := by
  intro i hi
  rw [cpre, setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]
  rcases hi with h | h | h
  · rw [Function.update_of_ne (by rintro rfl; simp [iJ] at h),
      Function.update_of_ne (by rintro rfl; simp [iR] at h)]
    simp only [setLx]
    rw [Function.update_of_ne (by rintro rfl; simp [lxR, cR] at h)]
    exact zW_win r i h.1 (by omega)
  · subst h; rw [Function.update_of_ne (by decide), Function.update_self]
  · subst h; rw [Function.update_self]
theorem cpre_kept (r : Regs w 1021) (i : Fin (1021 + 3)) (h : KeptR i) : cpre r i = r i := by
  rw [cpre, setIdx_kept _ _ _ h.2.1 h.2.2, Function.update_of_ne (fun e => h.1 (Or.inr (Or.inr e))),
    Function.update_of_ne (fun e => h.1 (Or.inr (Or.inl e)))]
section run
variable (c : Circ w) (N : Machine w 1021) (O : Oracle w) (Q : Regs w 1021 → Prop)
  (hQ : ∀ r r' : Regs w 1021, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → N.step r = embedStep c r)
  (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
  (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
include hQ hM hlen hk hm h2k in
theorem cphase_run (r0 rC : Regs w 1021) (mem : Mem w) (kpre : ℕ) (tpre : Trace)
    (hpre : DetExec N O r0 mem rC mem tpre kpre) (hQr : Q rC) (hCl : Clean rC) (hG : idx rC = 0)
    (f : ℕ) :
    N.run O (kpre + (2 * OblivCircuit.Circuit.cost c + 2 * c.length + f)) r0 mem =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape c)).bind fun t =>
        (N.run O f (setIdx rC c.length) (OblivCircuit.Circuit.run c t mem)).map
          (Machine.appendOut (tpre ++ circTrace c)) := by
  rw [run_det hpre, circuit_run c N O Q hQ hM hlen hk hm h2k c.length 0 rC mem c (by omega)
    List.drop_zero hQr hCl hG f, PMF.map_bind]
  congr 1; funext t
  rw [PMF.map_comp, ← appendOut_appendOut]
  rfl
end run
end Headline.CPhase
end
section
set_option autoImplicit false
namespace Headline.Seg
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat
variable {w : ℕ}
section circ
open PerfORAM.EmbedR
noncomputable def PhS.circ (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop)
    (c : Circ w) (Qc : Regs w 1021 → Prop)
    (hQc : ∀ r r' : Regs w 1021, (∀ i, KeptR i → r' i = r i) → Qc r → Qc r')
    (hM : ∀ r, Qc r → gateAt c (idx r) ≠ none → N.step r = embedStep c r)
    (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
    (kpre : ℕ) (d : Regs w 1021 → Mem w → Regs w 1021 × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 m (d r m).2 kpre)
    (hdQ : ∀ r m, P r → Qc (d r m).1 ∧ Clean (d r m).1 ∧ idx (d r m).1 = 0)
    (hQ : ∀ r m, P r → Q (setIdx (d r m).1 c.length)) : PhS N O P Q where
  W G r m := (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape c)).bind fun t =>
    (G (setIdx (d r m).1 c.length) (OblivCircuit.Circuit.run c t m)).map
      (Machine.appendOut ((d r m).2 ++ circTrace c))
  k := kpre + (2 * OblivCircuit.Circuit.cost c + 2 * c.length)
  mono G G' h r m hp := leS_bind _ _ _ fun t => leS_map _ _ (h _ _ (hQ r m hp)) _
  dom F r m hp := by
    rw [Nat.add_assoc, CPhase.cphase_run c N O Qc hQc hM hlen hk hm h2k r (d r m).1 m kpre
      (d r m).2 (hd r m hp) (hdQ r m hp).1 (hdQ r m hp).2.1 (hdQ r m hp).2.2 F]
    exact leS_refl _
end circ
section loop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
noncomputable def lpWG (G : Cont w) : ℕ → ℕ → Cont w
  | 0, _, r, mem => G r mem
  | k + 1, j, r, mem =>
    (pexec MP O fP NP hNP (q j) (getDS r) (rd hP r) (view base Sp mem)).bind
      (dkG base Sp C (fun r' m' => glK (lpWG G k (j + 1)) (g j) j r' m') (q j) r mem)
theorem lpW_eq (F : ℕ) : ∀ (k j : ℕ) (r : Regs w 1021) (mem : Mem w),
    lpW N O fP MP base Sp C NP hNP q g F k j r mem =
      lpWG O fP MP base Sp C NP hNP q g (N.run O F) k j r mem := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro j r mem
    simp only [lpW, lpWG]
    rw [show lpW N O fP MP base Sp C NP hNP q g F k (j + 1) =
      lpWG O fP MP base Sp C NP hNP q g (N.run O F) k (j + 1) from
        funext fun r => funext fun m => ih (j + 1) r m]
theorem lfuel_add (F : ℕ) : ∀ (k j : ℕ), lfuel fP q F k j = lfuel fP q 0 k j + F := by
  intro k
  induction k with
  | zero => intro j; simp [lfuel]
  | succ k ih =>
    intro j
    simp only [lfuel]
    rw [dfuel_add fP (1 + lfuel fP q F k (j + 1)), dfuel_add fP (1 + lfuel fP q 0 k (j + 1)), ih]
    omega
variable (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
def LoopEnd (r : Regs w 1021) : Prop := InP r ∧ lxOf r = n ∧ pcOf r = 0 ∧ mdOf r = 0
include hInP hInX hlen hn in
theorem lpWG_mono (G G' : Cont w) (hG : ∀ r m, LoopEnd n InP r → LeS (G r m) (G' r m)) :
    ∀ (k j : ℕ) (r : Regs w 1021) (mem : Mem w), j + k = n → InP r → lxOf r = j → pcOf r = 0 →
      mdOf r = 0 → LeS (lpWG O fP MP base Sp C NP hNP q g G k j r mem)
        (lpWG O fP MP base Sp C NP hNP q g G' k j r mem) := by
  intro k
  induction k with
  | zero => intro j r mem hj h1 h2 h3 h4; exact hG r mem ⟨h1, by rw [h2]; omega, h3, h4⟩
  | succ k ih =>
    intro j r mem hjk hP hx hpc hm
    have hj : j < n := by omega
    simp only [lpWG]
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨rP, mP, hs⟩
    · exact leS_refl _
    · simp only [dkG]
      split_ifs
      · refine leS_map _ _ ?_ _
        obtain ⟨d1, d2, d3⟩ := dctl_props (q j) r hs (by rw [hpc]; simpa using hlen j hj)
        set r' := ext (dctl (q j) r hs) rP
        have e1 : InP r' := hInP _ _ (stab_ext _ _) (hInP _ _ d1 hP)
        have e4 : mdOf r' = 0 := by rw [md_ext]; exact d3 hm
        refine glK_mono _ _ (g j) j r' _ fun s m' => ?_
        exact ih (j + 1) _ m' (by omega) (inP_nxL InP hInP hInX r' j s e1)
          (lx_nxL r' (by omega) s) (pc_nxL r' j s) (by rw [md_nxL, e4])
      · exact leS_refl _
variable (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP base Sp C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
include hst hgl hw hC hI in
noncomputable def PhS.loop : PhS N O (fun r => InP r ∧ lxOf r = 0 ∧ pcOf r = 0 ∧ mdOf r = 0)
    (LoopEnd n InP) where
  W G r m := lpWG O fP MP base Sp C NP hNP q g G n 0 r m
  k := lfuel fP q 0 n 0
  mono G G' h r m hp := lpWG_mono O fP MP base Sp C NP hNP q g n InP hInP hInX hlen hn G G' h n 0 r m
    (by omega) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  dom F r m hp := by
    rw [← lpW_eq N O fP MP base Sp C NP hNP q g F, ← lfuel_add]
    exact loop_ge N O fP MP base Sp C NP hNP q g F n InP hInP hInX hst hgl hw hlen hn hC hI n 0 r m
      (by omega) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
end loop
section comb
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
noncomputable def ccWG (c : GCallS w 990) (sb : ℕ) (nxt2 : Regs w 1021 → Regs w 1021) (G : Cont w)
    (rL : Regs w 1021) (mem : Mem w) (f : ℕ) : PMF (Option (Regs w 1021 × Mem w × Trace)) :=
  (c.M.run O f (rd hC9 rL) (view c.base c.Sp mem)).bind fun
    | none => PMF.pure none
    | some (ri, mi, ti) =>
      if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt rL + ti.length ≤ c.C then
        (G (nxt2 (setLx (gpost c rL ri ti.length) 990))
          (svMem sb (gpost c rL ri ti.length) (merge c.base c.Sp mem mi) 990)).map
          (Machine.appendOut (ldTr sb 990 ++ (relT c.base ti ++ svTr sb 990)))
      else PMF.pure none
theorem ccW_eq (c : GCallS w 990) (sb F : ℕ) (nxt2 : Regs w 1021 → Regs w 1021) (rL : Regs w 1021)
    (mem : Mem w) (f : ℕ) : ccW N O c sb F nxt2 rL mem f = ccWG O c sb nxt2 (N.run O F) rL mem f :=
  rfl
variable (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
include hsel hdep hC hw hx hL hselL hret hS hQ in
noncomputable def PhS.ccall : PhS N O Pc Qc where
  W G r m := ccWG O c sb nxt2 G (nxt (setLx (ldW sb r m 990) 990)) m f
  k := 991 + (f + 1 + 991)
  mono G G' h r m hp := by
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨ri, mi, ti⟩
    · exact leS_refl _
    · simp only
      split_ifs
      · exact leS_map _ _ (h _ _ (hQ r m hp ri ti.length)) _
      · exact leS_refl _
  dom F r m hp := by
    have h := ccall_ge N sel hsel hdep O c hC hw sb F f nxt nxt2 r m (hL r m hp) (hselL r m hp) hret
      (hS r m hp)
    rw [setLx_self r (hx r hp), ccW_eq] at h
    rw [show 991 + (f + 1 + 991) + F = 991 + (f + 1 + (991 + F)) by omega]
    exact h
end comb
end Headline.Seg
end
section
set_option autoImplicit false
namespace Headline.Access
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg
variable {w : ℕ}
theorem disp_refl (r : Regs w 1021) : Disp r r := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem disp_setPc (r : Regs w 1021) (i : ℕ) : Disp (setPc r i) r :=
  disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem disp_setMd (r : Regs w 1021) (i : ℕ) : Disp (setMd r i) r :=
  disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem disp_saveG (r : Regs w 1021) : Disp (saveG r) r :=
  disp_trans (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_restoreG (r : Regs w 1021) : Disp (restoreG r) r :=
  disp_trans (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_setDS (r : Regs w 1021) (s : DS w) : Disp (setDS r s) r :=
  disp_hi _ _ fun i hi _ _ _ _ _ => setDS_out r s i (Or.inr (by omega))
theorem disp_fdan (r : Regs w 1021) (x y : Word w) :
    Disp (Function.update (Function.update r fdR x) anR y) r :=
  disp_trans (disp_upd (Function.update r fdR x) anR y (by decide) (by decide) (by decide) (by decide)
    (by decide)) (disp_upd r fdR x (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_ansL (r : Regs w 1021) : Disp (ansL r) r := by
  unfold ansL
  split_ifs
  · exact disp_refl r
  · exact disp_fdan r _ _
  · exact disp_fdan r _ _
  · exact disp_refl r
theorem disp_of_stab {r r' : Regs w 1021} (h : Stab r r') : Disp r r' :=
  disp_of r r' fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      exact h _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem ctr_set (r : Regs w 1021) {x : ℕ} (hx : x < 2 ^ w * 2 ^ w) : ctrOf (setCtr r x) = x := by
  unfold ctrOf setCtr
  rw [Function.update_self, Function.update_of_ne (by decide), Function.update_self]
  simp only [Word.ofNat]
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have : x / 2 ^ w < 2 ^ w := (Nat.div_lt_iff_lt_mul hp).mpr hx
  rw [Nat.mod_eq_of_lt this]
  exact Nat.div_add_mod' x (2 ^ w)
theorem dead_setCtr (r : Regs w 1021) (x : ℕ) : IsDead (setCtr r x) ↔ IsDead r := by
  simp only [IsDead, setCtr]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
section steps
variable (a : APar w) (r : Regs w 1021) (hd : ¬ IsDead r)
include hd
theorem step_0 (h : phOf r = 0) (h1 : (r 1).val ≠ 2 ^ w - 1) : (oramM a).step r = skipOp (entU r) := by
  rw [step_nd a r hd]; simp only [accStep]; rw [if_pos h, if_neg h1]
theorem step_1 (h : phOf r = 1) (hp : pcOf r < (a.pL (ctrOf r)).length ∨ mdOf r = 1) :
    (oramM a).step r = dopOp a.MP a.baseP a.SpP (a.CP (ctrOf r)) a.NP a.hNP (a.pL (ctrOf r)) r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_pos hp]
theorem step_1g (h : phOf r = 1) (hp : ¬ (pcOf r < (a.pL (ctrOf r)).length ∨ mdOf r = 1)) :
    (oramM a).step r = skipOp (lkU r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_neg hp]
theorem step_2 (h : phOf r = 2) : (oramM a).step r = svOp a.sbP spU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_3 (h : phOf r = 3) : (oramM a).step r = skipOp (lvU a r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_4 (h : phOf r = 4) : (oramM a).step r = ldOp (a.csb (lvOf r)) ldU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_5 (h : phOf r = 5) : (oramM a).step r = gcallOp hC9 (cLev a (ctrOf r) (lvOf r)) r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_6 (h : phOf r = 6) : (oramM a).step r = svOp (a.csb (lvOf r)) svU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_7 (h : phOf r = 7) : (oramM a).step r = ldOp a.sbP riU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_8 (h : phOf r = 8) (hp : pcOf r < (a.pI (ctrOf r)).length ∨ mdOf r = 1) :
    (oramM a).step r = dopOp a.MP a.baseP a.SpP (a.CP (ctrOf r)) a.NP a.hNP (a.pI (ctrOf r)) r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_pos hp]
theorem step_8g (h : phOf r = 8) (hp : ¬ (pcOf r < (a.pI (ctrOf r)).length ∨ mdOf r = 1)) :
    (oramM a).step r = skipOp (finU r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_neg hp]
theorem step_9 (h : phOf r = 9) : (oramM a).step r = skipOp (dueU a r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_11 (h : phOf r = 11) : (oramM a).step r = skipOp (ansU r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
end steps
theorem disp_u3 (r : Regs w 1021) (x y z : Word w) :
    Disp (Function.update (Function.update (Function.update r opR x) adR y) daR z) r :=
  disp_of _ _ fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true})
theorem disp_u5 (r : Regs w 1021) (x1 x2 x3 x4 x5 : Word w) :
    Disp (Function.update (Function.update (Function.update (Function.update (Function.update r rhR x1)
      rtR x2) rvR x3) fdR x4) anR x5) r :=
  disp_of _ _ fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true})
theorem disp_u01 (r : Regs w 1021) (x y : Word w) :
    Disp (Function.update (Function.update r 0 x) 1 y) r :=
  disp_of _ _ fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true})
def InD (k c : ℕ) (r : Regs w 1021) : Prop := phOf r = k ∧ Ok c r
def P2 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 2 ∧ lxOf r = 0 ∧ lvOf r = 0 ∧ Ok c r
def I3 (c j : ℕ) (r : Regs w 1021) : Prop := phOf r = 3 ∧ lxOf r = 0 ∧ lvOf r = j ∧ Ok c r
def P4 (c j : ℕ) (r : Regs w 1021) : Prop := phOf r = 4 ∧ lxOf r = 0 ∧ lvOf r = j ∧ Ok c r
def P7 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 7 ∧ lxOf r = 0 ∧ Ok c r
def P9 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 9 ∧ Ok c r
def P11 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 11 ∧ Ok c r
theorem inD_stab (k c : ℕ) (r r' : Regs w 1021) (h : Stab r r') (h' : InD k c r') : InD k c r :=
  ⟨(disp_of_stab h).ph.trans h'.1, ok_of_disp (disp_of_stab h) h'.2⟩
noncomputable def sel (a : APar w) (r : Regs w 1021) : Option (GCallS w 990) :=
  if phOf r = 5 ∧ ¬ IsDead r then some (cLev a (ctrOf r) (lvOf r)) else none
theorem sel_spec (a : APar w) (r : Regs w 1021) (cc : GCallS w 990) (h : sel a r = some cc) :
    (oramM a).step r = gcallOp hC9 cc r := by
  unfold sel at h
  split_ifs at h with hh
  cases h
  exact step_5 a r hh.2 hh.1
theorem sel_dep (a : APar w) (r r' : Regs w 1021) (h : HiEqG 990 r r') : sel a r = sel a r' := by
  have d := disp_of_hiEqG h
  simp only [sel, d.ph, d.ctr, d.lv, d.dead]
section seg
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
theorem one_le_w : 1 ≤ w := by
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h; norm_num at hw
  · exact h
include hw in
theorem entU_props (c : ℕ) (r : Regs w 1021) (hp : P0 c r) :
    InD 1 c (entU r) ∧ pcOf (entU r) = 0 ∧ mdOf (entU r) = 0 := by
  have hX := disp_trans (disp_setDS (Function.update (Function.update (Function.update r opR (r 0))
    adR (r 1)) daR (r 2)) { getDS r with key := (r 1).val }) (disp_u3 r (r 0) (r 1) (r 2))
  set X := setDS (Function.update (Function.update (Function.update r opR (r 0)) adR (r 1)) daR (r 2))
    { getDS r with key := (r 1).val }
  have hD := disp_trans (disp_setPc (setMd (setPh X 1) 0) 0) (disp_setMd (setPh X 1) 0)
  have e : entU r = setPc (setMd (setPh X 1) 0) 0 := rfl
  rw [e]
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ (ok_of_disp hX hp.2.2))⟩,
    pc_setPc _ (by omega), ?_⟩
  rw [md_setPc, md_setMd _ (by omega)]
noncomputable def sEnt (c : ℕ) : PhS (oramM a) O (P0 c) (fun r => InD 1 c r ∧ pcOf r = 0 ∧ mdOf r = 0) :=
  PhS.skip _ O _ _ entU (fun r hp => step_0 a r hp.2.2.1 hp.1 hp.2.1) (entU_props hw c)
noncomputable def sLk (fP c : ℕ) (hCP : a.CP c < 2 ^ w * 2 ^ w) (hlL : (a.pL c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s) :
    PhS (oramM a) O (fun r => InD 1 c r ∧ pcOf r = 0 ∧ mdOf r = 0)
      (fun r => InD 1 c r ∧ pcOf r = (a.pL c).length ∧ mdOf r = 0) :=
  PhS.dop (oramM a) O fP a.MP a.baseP a.SpP (a.CP c) a.NP a.hNP (a.pL c) (InD 1 c) (inD_stab 1 c)
    (fun r h hp => by
      have e := step_1 a r h.2.1 h.1 (by rw [h.2.2]; exact hp)
      rw [h.2.2] at e; exact e)
    (one_le_w hw) hlL hCP hIL
include hw in
theorem lkU_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : P2 c (lkU r) := by
  simp only [lkU]
  refine ⟨ph_set _ (by omega), by rw [lx_setPh, lx_setLx'], ?_, ?_⟩
  · rw [lv_setPh, (disp_setLx _ 0).lv, lv_set _ (by omega)]
  · exact ok_setPh _ _ (ok_of_disp (disp_setLx _ 0) (ok_setLv _ _ (ok_of_disp (disp_u5 r _ _ _ _ _) h)))
noncomputable def sLkG (c : ℕ) : PhS (oramM a) O
    (fun r => InD 1 c r ∧ pcOf r = (a.pL c).length ∧ mdOf r = 0) (P2 c) :=
  PhS.skip _ O _ _ lkU (fun r h => step_1g a r h.1.2.1 h.1.1 (by rw [h.1.2.2]; omega))
    (fun r h => lkU_props hw c r h.1.2)
include hw in
theorem spU_props (c : ℕ) (r : Regs w 1021) (h : P2 c r) : I3 c 0 (spU (setLx r 990)) := by
  have hD := disp_trans (disp_setLx (saveG (setLx r 990)) 0)
    (disp_trans (disp_saveG (setLx r 990)) (disp_setLx r 990))
  refine ⟨ph_set _ (by omega), by simp only [spU]; rw [lx_setPh, lx_setLx'], ?_, ?_⟩
  · simp only [spU]; rw [lv_setPh, hD.lv, h.2.2.1]
  · exact ok_setPh _ _ (ok_of_disp hD h.2.2.2)
include hw in
theorem sp_det (c : ℕ) (r : Regs w 1021) (m : Mem w) (hp : P2 c r) :
    DetExec (oramM a) O r m (spU (setLx r 990)) (svMem a.sbP r m 990) (svTr a.sbP 990) 991 := by
  have h := det_sv (oramM a) O a.sbP spU hw r m (fun i _ => step_2 a _
    (fun hd => hp.2.2.2.1 ((disp_setLx r i).dead.1 hd)) ((disp_setLx r i).ph.trans hp.1))
  have e := setLx_self r hp.2.1
  rw [e] at h
  exact h
noncomputable def sSp (c : ℕ) : PhS (oramM a) O (P2 c) (I3 c 0) :=
  PhS.det _ O _ _ 991 (fun r m => (spU (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))
    (fun r m hp => by dsimp only; exact sp_det a O hw c r m hp) (fun r _ hp => spU_props hw c r hp)
include hw in
theorem riU_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) :
    InD 8 c (riU r) ∧ pcOf (riU r) = 0 ∧ mdOf (riU r) = 0 := by
  set X := setDS (restoreG r) { getDS r with ne := neOf r }
  have hX := disp_trans (disp_setDS (restoreG r) { getDS r with ne := neOf r }) (disp_restoreG r)
  have hD := disp_trans (disp_setPc (setMd (setPh X 8) 0) 0) (disp_setMd (setPh X 8) 0)
  have e : riU r = setPc (setMd (setPh X 8) 0) 0 := rfl
  rw [e]
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ (ok_of_disp hX h))⟩,
    pc_setPc _ (by omega), ?_⟩
  rw [md_setPc, md_setMd _ (by omega)]
include hw in
theorem rl_det (c : ℕ) (r : Regs w 1021) (m : Mem w) (hp : P7 c r) :
    DetExec (oramM a) O r m (riU (setLx (ldW a.sbP r m 990) 990)) m (ldTr a.sbP 990) 991 := by
  have h := det_ld (oramM a) O a.sbP riU hw r m (fun i hi => by
    have hD := disp_trans (disp_setLx (ldW a.sbP r m i) i) (disp_ldW a.sbP r m hi)
    exact step_7 a _ (fun hd => hp.2.2.1 (hD.dead.1 hd)) (hD.ph.trans hp.1))
  have e := setLx_self r hp.2.1
  rw [e] at h
  exact h
noncomputable def sRl (c : ℕ) : PhS (oramM a) O (P7 c)
    (fun r => InD 8 c r ∧ pcOf r = 0 ∧ mdOf r = 0) :=
  PhS.det _ O _ _ 991 (fun r m => (riU (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))
    (fun r m hp => by dsimp only; exact rl_det a O hw c r m hp)
    (fun r m hp => riU_props hw c _ (ok_of_disp (disp_trans (disp_setLx _ 990)
      (disp_ldW a.sbP r m le_rfl)) hp.2.2))
noncomputable def sIn (fP c : ℕ) (hCP : a.CP c < 2 ^ w * 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    PhS (oramM a) O (fun r => InD 8 c r ∧ pcOf r = 0 ∧ mdOf r = 0)
      (fun r => InD 8 c r ∧ pcOf r = (a.pI c).length ∧ mdOf r = 0) :=
  PhS.dop (oramM a) O fP a.MP a.baseP a.SpP (a.CP c) a.NP a.hNP (a.pI c) (InD 8 c) (inD_stab 8 c)
    (fun r h hp => by
      have e := step_8 a r h.2.1 h.1 (by rw [h.2.2]; exact hp)
      rw [h.2.2] at e; exact e)
    (one_le_w hw) hlI hCP hII
include hw in
theorem finU_props (c : ℕ) (hc : c + 1 < 2 ^ w * 2 ^ w) (r : Regs w 1021) (h : Ok c r) :
    P9 (c + 1) (finU r) := by
  refine ⟨ph_set _ (by omega), fun hd => h.1 ((dead_setCtr r _).1 ((dead_setPh _ _).1 hd)), ?_⟩
  simp only [finU]; rw [ctr_setPh, ctr_set _ (by rw [h.2]; exact hc), h.2]
noncomputable def sFin (c : ℕ) (hc : c + 1 < 2 ^ w * 2 ^ w) : PhS (oramM a) O
    (fun r => InD 8 c r ∧ pcOf r = (a.pI c).length ∧ mdOf r = 0) (P9 (c + 1)) :=
  PhS.skip _ O _ _ finU (fun r h => step_8g a r h.1.2.1 h.1.1 (by rw [h.1.2.2]; omega))
    (fun r h => finU_props hw c hc r h.1.2)
end seg
section lev
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
theorem ldU_props (c : ℕ) (x : Regs w 1021) (h : Ok c x) :
    phOf (ldU x) = 5 ∧ lvOf (ldU x) = lvOf x ∧ Ok c (ldU x) := by
  have hG := disp_setG (setPh (setIn x (cmdOf x)) 5) 0
  have e : ldU x = setG (setPh (setIn x (cmdOf x)) 5) 0 := rfl
  rw [e]
  exact ⟨hG.ph.trans (ph_set _ (by omega)), hG.lv.trans ((lv_setPh _ _).trans (disp_setIn x _).lv),
    ok_of_disp hG (ok_setPh _ _ (ok_of_disp (disp_setIn _ _) h))⟩
include hw in
theorem post_props (c j : ℕ) (rL : Regs w 1021) (ri : Regs w 990) (k i : ℕ) (h : Ok c rL) :
    phOf (setLx (gpost (cLev a c j) rL ri k) i) = 6 ∧
      lvOf (setLx (gpost (cLev a c j) rL ri k) i) = lvOf rL ∧
      Ok c (setLx (gpost (cLev a c j) rL ri k) i) := by
  have e : setLx (gpost (cLev a c j) rL ri k) i =
      setLx (setLx (setPh (setG (ext rL ri) (gcnt rL + k)) 6) 0) i := rfl
  rw [e]
  have hD := disp_trans (disp_setLx (setLx (setPh (setG (ext rL ri) (gcnt rL + k)) 6) 0) i)
    (disp_setLx (setPh (setG (ext rL ri) (gcnt rL + k)) 6) 0)
  have hE := disp_trans (disp_setG (ext rL ri) (gcnt rL + k)) (disp_ext (le_refl 990) rL ri)
  exact ⟨hD.ph.trans (ph_set _ (by omega)), hD.lv.trans ((lv_setPh _ _).trans hE.lv),
    ok_of_disp hD (ok_setPh _ _ (ok_of_disp hE h))⟩
theorem call_hL (c j : ℕ) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r) (i : ℕ) (hi : i ≤ 990) :
    (oramM a).step (setLx (ldW (a.csb j) r mem i) i) =
      ldOp (a.csb j) ldU (setLx (ldW (a.csb j) r mem i) i) := by
  have hD := disp_trans (disp_setLx (ldW (a.csb j) r mem i) i) (disp_ldW (a.csb j) r mem hi)
  rw [step_4 a _ (fun hd => h.2.2.2.1 (hD.dead.1 hd)) (hD.ph.trans h.1), hD.lv, h.2.2.1]
include hw in
theorem call_sel (c j : ℕ) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r) :
    sel a (ldU (setLx (ldW (a.csb j) r mem 990) 990)) = some (cLev a c j) := by
  have hD : Disp (setLx (ldW (a.csb j) r mem 990) 990) r :=
    disp_trans (disp_setLx _ 990) (disp_ldW _ r mem le_rfl)
  obtain ⟨h5, hlv, hok⟩ := ldU_props hw c _ (ok_of_disp hD h.2.2.2)
  simp only [sel]; rw [if_pos ⟨h5, hok.1⟩, hok.2, hlv, hD.lv, h.2.2.1]
include hw in
theorem call_hS (c j : ℕ) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r) (ri : Regs w 990)
    (k i : ℕ) (_hi : i ≤ 990) :
    (oramM a).step (setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) i) =
      svOp (a.csb j) svU
        (setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) i) := by
  have hD : Disp (setLx (ldW (a.csb j) r mem 990) 990) r :=
    disp_trans (disp_setLx _ 990) (disp_ldW _ r mem le_rfl)
  obtain ⟨_, hlv, hok⟩ := ldU_props hw c _ (ok_of_disp hD h.2.2.2)
  obtain ⟨h6, hlv', hok'⟩ := post_props a hw c j _ ri k i hok
  rw [step_6 a _ hok'.1 h6, hlv', hlv, hD.lv, h.2.2.1]
include hw in
theorem call_hQ (c j : ℕ) (hj : j + 1 < 2 ^ w) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r)
    (ri : Regs w 990) (k : ℕ) :
    I3 c (j + 1)
      (svU (setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) 990)) := by
  have hD : Disp (setLx (ldW (a.csb j) r mem 990) 990) r :=
    disp_trans (disp_setLx _ 990) (disp_ldW _ r mem le_rfl)
  obtain ⟨_, hlv, hok⟩ := ldU_props hw c _ (ok_of_disp hD h.2.2.2)
  obtain ⟨_, hlv', hok'⟩ := post_props a hw c j _ ri k 990 hok
  set s := setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) 990
  have hs : lvOf s = j := by rw [hlv', hlv, hD.lv, h.2.2.1]
  simp only [svU]
  refine ⟨ph_set _ (by omega), by rw [lx_setPh, lx_setLx'], ?_, ?_⟩
  · rw [lv_setPh, (disp_setLx _ 0).lv, hs, lv_set _ hj]
  · exact ok_setPh _ _ (ok_of_disp (disp_setLx _ 0) (ok_setLv _ _ (ok_of_disp (disp_ansL s) hok')))
noncomputable def sCall (fC : ℕ → ℕ) (c j : ℕ) (hC : a.cC j < 2 ^ w * 2 ^ w) (hj : j + 1 < 2 ^ w) :
    PhS (oramM a) O (P4 c j) (I3 c (j + 1)) :=
  PhS.ccall (oramM a) (sel a) (sel_spec a) (sel_dep a) O (P4 c j) (I3 c (j + 1)) (cLev a c j) hC hw
    (a.csb j) (fC j) ldU svU (fun _ h => h.2.1) (call_hL a c j) (call_sel a hw c j)
    (fun r => by simp only [cLev, setLx, Function.update_self]) (call_hS a hw c j)
    (call_hQ a hw c j hj)
noncomputable def sGo (c j : ℕ) (hj : j < a.L) (hf : a.full c j = true) :
    PhS (oramM a) O (I3 c j) (P4 c j) :=
  PhS.skip _ O _ _ (lvU a) (fun r h => step_3 a r h.2.2.2.1 h.1) (fun r h => by
    have e : lvU a r = setPh r 4 := by
      simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_pos hf]
    rw [e]
    exact ⟨ph_set _ (by omega), by rw [lx_setPh, h.2.1], by rw [lv_setPh, h.2.2.1],
      ok_setPh _ _ h.2.2.2⟩)
noncomputable def sEmp (c j : ℕ) (hj : j < a.L) (hf : a.full c j = false) (hj' : j + 1 < 2 ^ w) :
    PhS (oramM a) O (I3 c j) (I3 c (j + 1)) :=
  PhS.skip _ O _ _ (lvU a) (fun r h => step_3 a r h.2.2.2.1 h.1) (fun r h => by
    have e : lvU a r = setLv r (j + 1) := by
      simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_neg (by simp [hf])]
    rw [e]
    exact ⟨by rw [ph_setLv, h.1], by rw [lx_setLv, h.2.1], lv_set _ hj', ok_setLv _ _ h.2.2.2⟩)
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
noncomputable def sLev (c j : ℕ) : PhS (oramM a) O (I3 c j) (I3 c (j + 1)) :=
  if hj : j < a.L then
    (if hf : a.full c j = true then (sGo a O hw c j hj hf).comp
      (sCall a O hw fC c j (hcC j hj) (by omega))
    else sEmp a O c j hj (by simpa using hf) (by omega))
  else PhS.bot _ O _ _
noncomputable def sEnd (c : ℕ) : PhS (oramM a) O (I3 c a.L) (P7 c) :=
  PhS.skip _ O _ _ (lvU a) (fun r h => step_3 a r h.2.2.2.1 h.1) (fun r h => by
    have e : lvU a r = setLx (setPh r 7) 0 := by
      simp only [lvU]; rw [if_neg (by rw [h.2.2.1]; omega)]
    rw [e]
    exact ⟨(disp_setLx _ 0).ph.trans (ph_set _ (by omega)), lx_setLx' _,
      ok_of_disp (disp_setLx _ 0) (ok_setPh _ _ h.2.2.2)⟩)
noncomputable def sLoop (c : ℕ) : PhS (oramM a) O (I3 c 0) (P7 c) :=
  (PhS.chain (I3 c) (sLev a O hw fC hLw hcC c) a.L).comp (sEnd a O hw c)
end lev
section acc
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ)
  (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
noncomputable def accS : PhS (oramM a) O (P0 c) (P9 (c + 1)) :=
  (sEnt a O hw c).comp ((sLk a O hw fP c hCP hlL hIL).comp ((sLkG a O hw c).comp
    ((sSp a O hw c).comp ((sLoop a O hw fC hLw hcC c).comp ((sRl a O hw c).comp
      ((sIn a O hw fP c hCP hlI hII).comp (sFin a O hw c hc)))))))
end acc
section fin
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
noncomputable def sNo (c : ℕ) (hdue : a.due c = false) : PhS (oramM a) O (P9 c) (P11 c) :=
  PhS.skip _ O _ _ (dueU a) (fun r h => step_9 a r h.2.1 h.1) (fun r h => by
    have e : dueU a r = setPh r 11 := by simp only [dueU]; rw [h.2.2, hdue]; rfl
    rw [e]; exact ⟨ph_set _ (by omega), ok_setPh _ _ h.2⟩)
noncomputable def sReb (c : ℕ) (hdue : a.due c = true) :
    PhS (oramM a) O (P9 c) (fun r => phOf r = 10 ∧ Ok c r) :=
  PhS.skip _ O _ _ (dueU a) (fun r h => step_9 a r h.2.1 h.1) (fun r h => by
    have e : dueU a r = setPh r 10 := by simp only [dueU]; rw [h.2.2, hdue]; rfl
    rw [e]; exact ⟨ph_set _ (by omega), ok_setPh _ _ h.2⟩)
include hw in
theorem ansU_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : Halted c (ansU r) := by
  have hD := disp_u01 r (r anR) (Word.ofNat w (2 ^ w - 1))
  refine ⟨ph_set _ (by omega), ?_, ok_setPh _ _ (ok_of_disp hD h)⟩
  have e : ansU r 1 = Word.ofNat w (2 ^ w - 1) := by
    simp only [ansU, setPh]
    rw [Function.update_of_ne (by decide), Function.update_self]
  rw [e]; exact ofNat_val (by have := Nat.two_pow_pos w; omega)
noncomputable def sAns (c : ℕ) : PhS (oramM a) O (P11 c) (Halted c) :=
  PhS.skip _ O _ _ ansU (fun r h => step_11 a r h.2.1 h.1) (fun r h => ansU_props hw c r h.2)
end fin
section whole
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ)
  (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
  (hdue : a.due (c + 1) = false)
noncomputable def accF : PhS (oramM a) O (P0 c) (Halted (c + 1)) :=
  (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII).comp
    ((sNo a O hw (c + 1) hdue).comp (sAns a O hw (c + 1)))
end whole
end Headline.Access
end
section
set_option autoImplicit false
namespace Headline.Frame
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access
variable {w : ℕ}
section lev
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
def OutC (x : ℕ) : Prop :=
  ∀ j < a.L, (x < a.cbase j ∨ a.cbase j + a.cSp j ≤ x) ∧ (x < a.csb j ∨ a.csb j + 990 ≤ x)
end lev
section mid
theorem lkU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 993) : lkU r i = r i := by
  have hne : ∀ j : Fin (1021 + 3), 993 ≤ j.val → i ≠ j := fun j hj e => by subst e; omega
  have e1 := hne phR (by decide)
  have e2 := hne lxR (by decide)
  have e3 := hne lvR (by decide)
  have e4 := hne rhR (by decide)
  have e5 := hne rtR (by decide)
  have e6 := hne rvR (by decide)
  have e7 := hne fdR (by decide)
  have e8 := hne anR (by decide)
  simp only [lkU, setPh, setLx, setLv, Function.update_apply, e1, e2, e3, e4, e5, e6, e7, e8, if_false]
theorem riU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : riU r i = r i := by
  have hne : ∀ j : Fin (1021 + 3), 963 ≤ j.val → i ≠ j := fun j hj e => by subst e; omega
  have e1 := hne phR (by decide)
  have e2 := hne pcR (by decide)
  have e3 := hne mdR (by decide)
  have e4 := hne gLo (by decide)
  have e5 := hne gHi (by decide)
  simp only [riU, setPh, setPc, setMd, Function.update_apply, e1, e2, e3, if_false]
  rw [setDS_out _ _ i (Or.inl hi)]
  simp only [restoreG, Function.update_apply, e4, e5, if_false]
end mid
end Headline.Frame
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section ccall
open Headline.CCall
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
variable (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r')
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
  (hlay : ∀ x, ((sb ≤ x ∧ x < sb + 990) ∨ (c.base ≤ x ∧ x < c.base + c.Sp)) →
    (x < bP ∨ bP + SpP ≤ x) ∧ (x < sbP ∨ sbP + 960 ≤ x))
  (hnxt : ∀ x x' : Regs w 1021, (∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) → nxt x = nxt x')
include hlay in
theorem mem_after_spl {rP : Regs w 960} {m mh mP : Mem w} (hm : m = ovl sbP rP (merge bP SpP mh mP))
    (X : Regs w 1021) (mi : Mem w) :
    svMem sb X (merge c.base c.Sp m mi) 990 =
      ovl sbP rP (merge bP SpP (svMem sb X (merge c.base c.Sp mh mi) 990) mP) := by
  funext x
  by_cases hs : sb ≤ x ∧ x < sb + 990
  · have := hlay x (Or.inl hs)
    simp only [svMem, ovl, merge]
    rw [if_pos hs, dif_neg (by omega), if_neg (by omega), if_pos hs]
  by_cases hc : c.base ≤ x ∧ x < c.base + c.Sp
  · have := hlay x (Or.inr hc)
    simp only [svMem, ovl, merge]
    rw [if_neg hs, if_pos hc, dif_neg (by omega), if_neg (by omega), if_neg hs, if_pos hc]
  · have e : svMem sb X (merge c.base c.Sp m mi) 990 x = m x := by
      simp only [svMem, merge]; rw [if_neg hs, if_neg hc]
    have e' : svMem sb X (merge c.base c.Sp mh mi) 990 x = mh x := by
      simp only [svMem, merge]; rw [if_neg hs, if_neg hc]
    rw [e, hm]
    simp only [ovl]
    split_ifs with h1
    · rfl
    · simp only [merge]; split_ifs with h2
      · rfl
      · exact e'.symm
end ccall
end Headline.PForm
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section sat
open Headline.Access
theorem inD_hi (k c : ℕ) (n : ℕ) (r r' : Regs w 1021) (h : HiEq r r')
    (hq : InD k c r ∧ pcOf r = n ∧ mdOf r = 0) : InD k c r' ∧ pcOf r' = n ∧ mdOf r' = 0 := by
  have d := disp_hiEq h
  refine ⟨⟨d.ph.symm.trans hq.1.1, fun hd => hq.1.2.1 (d.dead.2 hd), d.ctr.symm.trans hq.1.2.2⟩, ?_, ?_⟩
  · unfold pcOf; rw [← h pcR (by decide)]; exact hq.2.1
  · unfold mdOf; rw [← h mdR (by decide)]; exact hq.2.2
theorem ldU_hi (x x' : Regs w 1021) (h : ∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) :
    ldU x = ldU x' := by
  have e1 : cmdOf x = cmdOf x' := by
    simp only [cmdOf, flagK, lvOf, h fdR (by decide), h rhR (by decide), h rtR (by decide),
      h lvR (by decide), h adR (by decide)]
    congr
  simp only [ldU]
  rw [e1, setIn_R0 (K := 1021) h]
end sat
section spill
open Headline.CCall
theorem jr_spill (bP SpP sbP : ℕ) (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP) (e : ℕ)
    (u : Regs w 1021 → Regs w 1021) (hu : ∀ r r', HiEq r r' → HiEq (u r) (u r'))
    {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP (.win e) rh mh rP mP r m) :
    JR bP SpP sbP .spl (u (setLx rh 990)) (svMem sbP rh mh 990) rP mP (u (setLx r 990))
      (svMem sbP r m 990) := by
  refine ⟨hu _ _ fun i hi => ?_, funext fun x => ?_⟩
  · simp only [setLx, Function.update_apply]
    split_ifs
    · rfl
    · exact hJ.1 i hi
  · by_cases h1 : sbP ≤ x ∧ x < sbP + 960
    · simp only [svMem, ovl]
      rw [if_pos ⟨h1.1, by omega⟩, dif_pos h1]
      have hv : (wI (x - sbP)).val = x - sbP + 3 := by rw [wI_val (by omega)]; omega
      rw [hJ.2.2.1 (wI (x - sbP)) (by rw [hv]; omega)]
      congr 1; exact Fin.ext hv
    by_cases h2 : sbP ≤ x ∧ x < sbP + 990
    · simp only [svMem, ovl, merge]
      rw [if_pos h2, dif_neg h1, if_neg (by omega), if_pos h2]
      exact hJ.1 _ (by rw [wI_val (by omega)]; omega)
    · simp only [svMem, ovl]
      rw [if_neg h2, dif_neg h1, hJ.2.2.2 x (by omega)]
      simp only [merge, svMem]
      split_ifs <;> first | rfl | omega
theorem jr_reload (bP SpP sbP : ℕ) (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
    (u : Regs w 1021 → Regs w 1021) (hu : ∀ r r', HiEq r r' → HiEq (u r) (u r'))
    (hlo : ∀ r (i : Fin (1021 + 3)), i.val < 963 → u r i = r i)
    {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP .spl rh mh rP mP r m) :
    JR bP SpP sbP (.win 0) (u (setLx (ldW sbP rh mh 990) 990)) mh rP mP
      (u (setLx (ldW sbP r m 990) 990)) m := by
  have hm := hJ.2
  refine ⟨hu _ _ fun i hi => ?_, fun i hi _ => absurd hi (Nat.not_lt_zero _), fun i h => ?_,
    fun x hx => ?_⟩
  · simp only [setLx, Function.update_apply]
    split_ifs
    · rfl
    · simp only [ldW]
      split_ifs with h3
      · rw [hm]; simp only [ovl, merge]
        rw [dif_neg (by omega), if_neg (by omega)]
      · exact hJ.1 i hi
  · rw [hlo _ i h.2]
    simp only [setLx, Function.update_apply]
    rw [if_neg (fun e => by subst e; revert h; decide)]
    simp only [ldW]; rw [if_pos ⟨h.1, by omega⟩, hm]
    simp only [ovl]; rw [dif_pos ⟨by omega, by omega⟩]
    congr 1; apply Fin.ext; simp only; omega
  · rw [hm]; simp only [ovl]; rw [dif_neg (by omega)]
end spill
section mid
open Headline.Access Headline.CCall
theorem lvU_hu (a : APar w) (r r' : Regs w 1021) (h : HiEq r r') : HiEq (lvU a r) (lvU a r') := by
  have d := disp_hiEq h
  intro i hi
  simp only [lvU, d.lv, d.ctr]
  split_ifs <;> simp only [CCall.setPh, setLv, setLx, Function.update_apply] <;>
    split_ifs <;> first | rfl | exact h i hi
theorem lvU_lo (a : APar w) (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : lvU a r i = r i := by
  simp only [lvU]
  split_ifs <;> simp only [CCall.setPh, setLv, setLx] <;>
    simp only [Function.update_of_ne (ne_hi i phR hi (by decide)), Function.update_of_ne (ne_hi i lvR hi (by decide)),
      Function.update_of_ne (ne_hi i lxR hi (by decide))]
theorem lkU_hu (r r' : Regs w 1021) (h : HiEq r r') : HiEq (lkU r) (lkU r') := by
  intro i hi
  simp only [lkU, CCall.setPh, setLx, setLv, Function.update_apply, getDS_hi h]
  split_ifs <;> first | rfl | exact h i hi
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem qi_I3 (md : Md) (j : ℕ) : QI a.baseP a.SpP a.sbP md (I3 (w := w) c j) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e5 c hq.2.2.2⟩
theorem qi_P4 (md : Md) (j : ℕ) : QI a.baseP a.SpP a.sbP md (P4 (w := w) c j) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e5 c hq.2.2.2⟩
theorem qi_P7 (md : Md) : QI a.baseP a.SpP a.sbP md (P7 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, -, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e5 c hq.2.2⟩
theorem qi_P2 (md : Md) : QI a.baseP a.SpP a.sbP md (P2 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e5 c hq.2.2.2⟩
theorem entU_hu (r r' : Regs w 1021) (h : HiEq r r') (hl : ∀ i : Fin (1021 + 3), i.val < 3 → r i = r' i) :
    HiEq (entU r) (entU r') := by
  have e0 := hl 0 (by decide)
  have e1 := hl 1 (by decide)
  have e2 := hl 2 (by decide)
  intro i hi
  simp only [entU, setPc, setMd, setPh, Function.update_apply, e0, e1, e2, getDS_hi h]
  split_ifs
  · rfl
  · rfl
  · rfl
  · simp only [setDS, Function.update_apply]
    split_ifs <;> first | rfl | exact h i hi
theorem entU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : entU r i = r i := by
  simp only [entU, setPc, setMd, setPh]
  rw [Function.update_of_ne (ne_hi i pcR hi (by decide)), Function.update_of_ne (ne_hi i mdR hi (by decide)),
    Function.update_of_ne (ne_hi i phR hi (by decide)), setDS_out _ _ i (Or.inl hi),
    Function.update_of_ne (ne_hi i daR hi (by decide)), Function.update_of_ne (ne_hi i adR hi (by decide)),
    Function.update_of_ne (ne_hi i opR hi (by decide))]
theorem finU_hu (r r' : Regs w 1021) (h : HiEq r r') : HiEq (finU r) (finU r') := by
  have d := disp_hiEq h
  intro i hi
  simp only [finU, setPh, setCtr, Function.update_apply, d.ctr]
  split_ifs <;> first | rfl | exact h i hi
theorem finU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : finU r i = r i := by
  simp only [finU, setPh, setCtr]
  rw [Function.update_of_ne (ne_hi i phR hi (by decide)), Function.update_of_ne (ne_hi i ctHi hi (by decide)),
    Function.update_of_ne (ne_hi i ctLo hi (by decide))]
theorem qi_D (md : Md) (k c n : ℕ) :
    QI a.baseP a.SpP a.sbP md (fun r : Regs w 1021 => InD k c r ∧ pcOf r = n ∧ mdOf r = 0) :=
  qi_hi _ _ _ _ _ fun r r' h hq => inD_hi k c n r r' h hq
theorem qi_P9 (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (P9 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e5 c hq.2⟩
end mid
end Headline.PForm
end
section
set_option autoImplicit false
namespace Headline.RSeg
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.CCall Headline.BCall Headline.Seg
variable {w : ℕ}
section inst
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (P Q : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (hw : 990 < 2 ^ w)
  (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021) (hx : ∀ r, P r → lxOf r = 0)
include hsel hdep hC hw hx in
noncomputable def PhS.bcall
    (hZ : ∀ r, P r → ∀ i ≤ 990, N.step (setLx (zW r i) i) = zOp nxt (setLx (zW r i) i))
    (hselL : ∀ r, P r → sel (nxt (setLx (zW r 990) 990)) = some c)
    (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
    (hS : ∀ r, P r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
      N.step (setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) i) =
        svOp sb nxt2 (setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) i))
    (hQ : ∀ r, P r → ∀ (ri : Regs w 990) (k : ℕ),
      Q (nxt2 (setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) 990))) : PhS N O P Q :=
  PhS.pcall N sel hsel hdep O P Q c hC 991 991 f (fun r m => (nxt (setLx (zW r 990) 990), m, []))
    (fun r m hp => by
      dsimp only
      have h := det_z N O nxt hw r m (hZ r hp)
      rw [setLx_self r (hx r hp)] at h
      exact h)
    (fun r _ hp => hselL r hp) (fun r m => (nxt2 (setLx r 990), svMem sb r m 990, svTr sb 990))
    (fun r m hp ri k m' => by
      dsimp only
      have h0 : setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) 0 =
          gpost c (nxt (setLx (zW r 990) 990)) ri k := by
        simp only [setLx, gpost]; rw [← hret]; exact Function.update_eq_self _ _
      have hd := det_sv N O sb nxt2 hw (gpost c (nxt (setLx (zW r 990) 990)) ri k) m' (hS r hp ri k)
      rw [h0] at hd
      exact hd)
    (fun r _ hp ri k _ => hQ r hp ri k)
end inst
end Headline.RSeg
end
section
set_option autoImplicit false
namespace Headline.Rebuild
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access Headline.BCall Headline.RSeg
variable {w : ℕ}
section steps
variable (a : APar w) (p : RPar w) (r : Regs w 1021) (hd : ¬ IsDead r)
include hd
theorem step_10 (h : phOf r = 10) : (oramM (withR a p)).step r = skipOp (r10U r) := by
  rw [step_rb a p r hd (Or.inl h)]; simp (config := {decide := true}) only [rbStep, h, ite_true]
theorem step_12d (h : phOf r = 12) (hx : lxOf r < p.nX)
    (hp : pcOf r < (qX (w := w) p.xa0 (lxOf r)).length ∨ mdOf r = 1) :
    (oramM (withR a p)).step r =
      dopOp a.MP a.baseP a.SpP (p.CX (ctrOf r)) a.NP a.hNP (qX p.xa0 (lxOf r)) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_pos hp]
theorem step_12g (h : phOf r = 12) (hx : lxOf r < p.nX)
    (hp : ¬ (pcOf r < (qX (w := w) p.xa0 (lxOf r)).length ∨ mdOf r = 1)) :
    (oramM (withR a p)).step r = glOp (gX p.xout (lxOf r)) (lxOf r) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_neg hp]
theorem step_12e (h : phOf r = 12) (hx : ¬ lxOf r < p.nX) :
    (oramM (withR a p)).step r = skipOp (setLx (setPh r 13) 0) := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_neg hx]
theorem step_13 (h : phOf r = 13) : (oramM (withR a p)).step r = svOp a.sbP spR r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_14 (h : phOf r = 14) : (oramM (withR a p)).step r = zC 14 r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_15 (h : phOf r = 15) : (oramM (withR a p)).step r =
    cOp (p.cA (ctrOf r)) (fun r => setLv (setLx (setPh r 16) 0) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_19 (h : phOf r = 19) : (oramM (withR a p)).step r = zC 19 r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_20 (h : phOf r = 20) : (oramM (withR a p)).step r =
    cOp (p.cB (ctrOf r)) (fun r => setLx (setPh r 21) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_21 (h : phOf r = 21) : (oramM (withR a p)).step r = zOp bnx r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_23 (h : phOf r = 23) : (oramM (withR a p)).step r =
    svOp (a.csb (p.tj (ctrOf r))) (fun r => setLx (setPh r 24) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_24 (h : phOf r = 24) : (oramM (withR a p)).step r = zC 24 r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_25 (h : phOf r = 25) : (oramM (withR a p)).step r =
    cOp (p.cC (ctrOf r)) (fun r => setLx (setPh r 26) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_26 (h : phOf r = 26) : (oramM (withR a p)).step r = ldOp a.sbP bI r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_27d (h : phOf r = 27) (hx : lxOf r < p.nB (ctrOf r) + 1)
    (hp : pcOf r < (qB (w := w) p.bB (lxOf r)).length ∨ mdOf r = 1) :
    (oramM (withR a p)).step r =
      dopOp a.MP a.baseP a.SpP (p.CB (ctrOf r)) a.NP a.hNP (qB p.bB (lxOf r)) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_pos hp]
theorem step_27g (h : phOf r = 27) (hx : lxOf r < p.nB (ctrOf r) + 1)
    (hp : ¬ (pcOf r < (qB (w := w) p.bB (lxOf r)).length ∨ mdOf r = 1)) :
    (oramM (withR a p)).step r = glOp (gB p.src (lxOf r)) (lxOf r) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_neg hp]
theorem step_27e (h : phOf r = 27) (hx : ¬ lxOf r < p.nB (ctrOf r) + 1) :
    (oramM (withR a p)).step r = skipOp (setPh r 11) := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_neg hx]
end steps
theorem lx_setMd (r : Regs w 1021) (k : ℕ) : lxOf (setMd r k) = lxOf r := by
  simp only [lxOf, setMd]; rw [Function.update_of_ne (by decide)]
theorem lx_setPc (r : Regs w 1021) (k : ℕ) : lxOf (setPc r k) = lxOf r := by
  simp only [lxOf, setPc]; rw [Function.update_of_ne (by decide)]
theorem disp_zW (r : Regs w 1021) {k : ℕ} (hk : k ≤ 990) : Disp (zW r k) r := disp_ldW 0 r _ hk
theorem disp_kept (r r' : Regs w 1021) (h : ∀ i, PerfORAM.EmbedR.KeptR i → r i = r' i) : Disp r r' :=
  disp_of r r' fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact h _ (CPhase.kept_cR 2 (by norm_num))
    · exact h _ (CPhase.kept_cR 4 (by norm_num))
    · exact h _ (CPhase.kept_cR 5 (by norm_num))
    · exact h _ (CPhase.kept_cR 6 (by norm_num))
    · exact h _ (CPhase.kept_cR 26 (by norm_num))
theorem disp_cpre (r : Regs w 1021) : Disp (CPhase.cpre r) r :=
  disp_kept _ _ fun i hi => CPhase.cpre_kept r i hi
theorem disp_setIdx (r : Regs w 1021) (n : ℕ) : Disp (PerfORAM.EmbedR.setIdx r n) r :=
  disp_kept _ _ fun _ hi => PerfORAM.EmbedR.setIdx_kept _ _ _ hi.2.1 hi.2.2
def R10 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 10 ∧ Ok c r
def InL (k c : ℕ) (r : Regs w 1021) : Prop := phOf r = k ∧ Ok c r
def L0 (k c : ℕ) (r : Regs w 1021) : Prop := InL k c r ∧ lxOf r = 0 ∧ pcOf r = 0 ∧ mdOf r = 0
def CE (k : ℕ) (cc : PerfORAM.EmbedR.Circ w) (c : ℕ) (r : Regs w 1021) : Prop :=
  phOf r = k ∧ Ok c r ∧ (PerfORAM.EmbedR.gateAt cc (PerfORAM.EmbedR.idx r)).isSome = false
theorem inL_stab (k c : ℕ) (r r' : Regs w 1021) (h : Stab r r') (h' : InL k c r') : InL k c r :=
  ⟨(disp_of_stab h).ph.trans h'.1, ok_of_disp (disp_of_stab h) h'.2⟩
theorem inL_setLx (k c : ℕ) (r : Regs w 1021) (i : ℕ) (h : InL k c r) : InL k c (setLx r i) :=
  ⟨(disp_setLx r i).ph.trans h.1, ok_of_disp (disp_setLx r i) h.2⟩
section gen
variable (N : Machine w 1021) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
noncomputable def sCirc (k : ℕ) (hk : k + 1 < 2 ^ w) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (hz : ∀ r, ¬ IsDead r → phOf r = k → N.step r = zC k r)
    (hcs : ∀ r, ¬ IsDead r → phOf r = k + 1 →
      (PerfORAM.EmbedR.gateAt (cf (ctrOf r)) (PerfORAM.EmbedR.idx r)).isSome = true →
      N.step r = PerfORAM.EmbedR.embedStep (cf (ctrOf r)) r)
    (hcc : COk (cf c)) : PhS N O (Z k c) (CE (k + 1) (cf c) c) :=
  PhS.circ N O (Z k c) (CE (k + 1) (cf c) c) (cf c) (InL (k + 1) c)
    (fun r r' hk' h => ⟨(disp_kept r' r hk').ph.trans h.1, ok_of_disp (disp_kept r' r hk') h.2⟩)
    (fun r h hg => by
      have e := hcs r h.2.1 h.1 (by rw [h.2.2]; exact Option.isSome_iff_ne_none.mpr hg)
      rw [h.2.2] at e; exact e)
    hcc.1 hcc.2.1 hcc.2.2.1 hcc.2.2.2 991
    (fun r _ => (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1), []))
    (fun r m hp => by
      have h := det_z N O (fun r => setPh (CPhase.cpre r) (k + 1)) hw r m (fun i hi => by
        have hD := disp_trans (disp_setLx (zW r i) i) (disp_zW r hi)
        exact hz _ (fun hd => hp.2.2.1 (hD.dead.1 hd)) (hD.ph.trans hp.1))
      rw [setLx_self r hp.2.1] at h
      exact h)
    (fun r m hp => by
      have hD := disp_trans (disp_cpre _) (disp_trans (disp_setLx (zW r 990) 990) (disp_zW r le_rfl))
      refine ⟨⟨ph_set _ hk, ok_setPh _ _ (ok_of_disp hD hp.2.2)⟩, fun i hi => ?_, ?_⟩
      · simp only [setPh]
        rw [Function.update_of_ne (fun e => (CPhase.kept_cR 2 (by norm_num)).1 (e ▸ hi))]
        exact CPhase.clean_cpre_zW r 990 i hi
      · have e1 : setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1) PerfORAM.EmbedR.iG =
            CPhase.cpre (setLx (zW r 990) 990) PerfORAM.EmbedR.iG := by
          simp only [setPh]; rw [Function.update_of_ne (by decide)]
        have e2 : setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1) PerfORAM.EmbedR.iGh =
            CPhase.cpre (setLx (zW r 990) 990) PerfORAM.EmbedR.iGh := by
          simp only [setPh]; rw [Function.update_of_ne (by decide)]
        simp only [PerfORAM.EmbedR.idx]; rw [e1, e2]; exact CPhase.idx_cpre _)
    (fun r m hp => by
      dsimp only
      have hD' := disp_setIdx (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1)) (cf c).length
      refine ⟨hD'.ph.trans (ph_set _ hk), ?_, ?_⟩
      · exact ok_of_disp hD' (ok_setPh _ _ (ok_of_disp (disp_trans (disp_cpre _)
          (disp_trans (disp_setLx (zW r 990) 990) (disp_zW r le_rfl))) hp.2.2))
      · rw [PerfORAM.EmbedR.idx_setIdx _ _ hcc.1]
        simp [PerfORAM.EmbedR.gateAt])
noncomputable def sCEnd (k : ℕ) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (nx : Regs w 1021 → Regs w 1021) (Q : Regs w 1021 → Prop)
    (hs : ∀ r, ¬ IsDead r → phOf r = k → N.step r = cOp (cf (ctrOf r)) nx r)
    (hQ : ∀ r, phOf r = k → Ok c r → Q (nx r)) : PhS N O (CE k (cf c) c) Q :=
  PhS.skip N O _ Q nx (fun r h => by
    rw [hs r h.2.1.1 h.1, h.2.1.2]; simp only [cOp]; rw [if_neg (by rw [h.2.2]; simp)])
    (fun r h => hQ r h.1 h.2.1)
end gen
section seg
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
theorem r10U_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : L0 12 c (r10U r) := by
  have hD := disp_trans (disp_setMd (setPc (setLx (setPh r 12) 0) 0) 0)
    (disp_trans (disp_setPc (setLx (setPh r 12) 0) 0) (disp_setLx (setPh r 12) 0))
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ h)⟩, ?_, ?_, ?_⟩
  · simp only [r10U]; rw [lx_setMd, lx_setPc, lx_setLx']
  · simp only [r10U]; rw [pc_setMd, pc_setPc _ (by omega)]
  · simp only [r10U]; rw [md_setMd _ (by omega)]
noncomputable def sEntR (c : ℕ) : PhS (oramM (withR a p)) O (R10 c) (L0 12 c) :=
  PhS.skip _ O _ _ r10U (fun r h => step_10 a p r h.2.1 h.1) (fun r h => r10U_props hw c r h.2)
noncomputable def sXl (fP c : ℕ) (hnX : p.nX < 2 ^ w) (hCX : p.CX c < 2 ^ w * 2 ^ w) :
    PhS (oramM (withR a p)) O (L0 12 c) (LoopEnd p.nX (InL 12 c)) :=
  PhS.loop (oramM (withR a p)) O fP a.MP a.baseP a.SpP (p.CX c) a.NP a.hNP (qX p.xa0) (gX p.xout)
    p.nX (InL 12 c) (inL_stab 12 c) (inL_setLx 12 c)
    (fun j _ => by
      simp only [qX, List.length_singleton]; exact Nat.one_lt_two_pow (by have := one_le_w hw; omega))
    hnX
    (fun j r hj h1 h2 h3 => by
      have e := step_12d a p r h1.2.1 h1.1 (by rw [h2]; exact hj) (by rw [h2]; exact h3)
      rw [h1.2.2, h2] at e; exact e)
    (fun j r hj h1 h2 h3 h4 => by
      have e := step_12g a p r h1.2.1 h1.1 (by rw [h2]; exact hj) (by rw [h2, h3, h4]; omega)
      rw [h2] at e; exact e)
    (one_le_w hw) hCX (fun j _ s h => allSt_qX p.xa0 j s h)
noncomputable def sXe (c : ℕ) : PhS (oramM (withR a p)) O (LoopEnd p.nX (InL 12 c)) (Z 13 c) :=
  PhS.skip _ O _ _ (fun r => setLx (setPh r 13) 0)
    (fun r h => step_12e a p r h.1.2.1 h.1.1 (by rw [h.2.1]; omega))
    (fun r h => z_of (by omega) r h.1.2)
include hw in
theorem spR_props (c : ℕ) (r : Regs w 1021) (h : Z 13 c r) : Z 14 c (spR (setLx r 990)) := by
  have hD := disp_trans (disp_setLx (saveG (setLx r 990)) 0)
    (disp_trans (disp_saveG (setLx r 990)) (disp_setLx r 990))
  exact ⟨ph_set _ (by omega), by simp only [spR]; rw [lx_setPh, lx_setLx'],
    ok_setPh _ _ (ok_of_disp hD h.2.2)⟩
include hw in
theorem spR_det (c : ℕ) (r : Regs w 1021) (m : Mem w) (hp : Z 13 c r) :
    DetExec (oramM (withR a p)) O r m (spR (setLx r 990)) (svMem a.sbP r m 990) (svTr a.sbP 990) 991 := by
  have h := det_sv (oramM (withR a p)) O a.sbP spR hw r m (fun i _ => step_13 a p _
    (fun hd => hp.2.2.1 ((disp_setLx r i).dead.1 hd)) ((disp_setLx r i).ph.trans hp.1))
  rw [setLx_self r hp.2.1] at h
  exact h
noncomputable def sSpR (c : ℕ) : PhS (oramM (withR a p)) O (Z 13 c) (Z 14 c) :=
  PhS.det _ O _ _ 991 (fun r m => (spR (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))
    (fun r m hp => by dsimp only; exact spR_det a p O hw c r m hp) (fun r _ hp => spR_props hw c r hp)
noncomputable def sCA (c : ℕ) (hcc : COk (p.cA c)) :
    PhS (oramM (withR a p)) O (Z 14 c) (CE 15 (p.cA c) c) :=
  sCirc _ O hw 14 (by omega) p.cA c (fun r hd h => step_14 a p r hd h)
    (fun r hd h hg => by rw [step_15 a p r hd h]; simp only [cOp]; rw [if_pos hg]) hcc
include hw in
theorem i16_0 (c : ℕ) (r : Regs w 1021) (h : Ok c r) : I16 c 0 (setLv (setLx (setPh r 16) 0) 0) :=
  ⟨by rw [ph_setLv, (disp_setLx _ 0).ph, ph_set _ (by omega)], by rw [lx_setLv, lx_setLx'],
    lv_set _ (by have := Nat.two_pow_pos w; omega),
    ok_setLv _ _ (ok_of_disp (disp_setLx _ 0) (ok_setPh _ _ h))⟩
noncomputable def sCAe (c : ℕ) : PhS (oramM (withR a p)) O (CE 15 (p.cA c) c) (I16 c 0) :=
  sCEnd _ O 15 p.cA c (fun r => setLv (setLx (setPh r 16) 0) 0) (I16 c 0)
    (fun r hd h => step_15 a p r hd h) (fun r _ h => i16_0 hw c r h)
end seg
section bld
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w)
noncomputable def sCB (c : ℕ) (hcc : COk (p.cB c)) :
    PhS (oramM (withR a p)) O (Z 19 c) (CE 20 (p.cB c) c) :=
  sCirc _ O hw 19 (by omega) p.cB c (fun r hd h => step_19 a p r hd h)
    (fun r hd h hg => by rw [step_20 a p r hd h]; simp only [cOp]; rw [if_pos hg]) hcc
noncomputable def sCBe (c : ℕ) : PhS (oramM (withR a p)) O (CE 20 (p.cB c) c) (Z 21 c) :=
  sCEnd _ O 20 p.cB c (fun r => setLx (setPh r 21) 0) (Z 21 c)
    (fun r hd h => step_20 a p r hd h) (fun r _ h => z_of (by omega) r h)
include hw in
theorem bnx_props (c : ℕ) (x : Regs w 1021) (h : Ok c x) : phOf (bnx x) = 22 ∧ Ok c (bnx x) := by
  have hG := disp_setG (setPh (setIn x OblivHT.buildCmd) 22) 0
  have e : bnx x = setG (setPh (setIn x OblivHT.buildCmd) 22) 0 := rfl
  rw [e]
  exact ⟨hG.ph.trans (ph_set _ (by omega)), ok_of_disp hG (ok_setPh _ _ (ok_of_disp (disp_setIn _ _) h))⟩
include hw in
theorem bld_post (c : ℕ) (r : Regs w 1021) (h : Z 21 c r) (ri : Regs w 990) (k i : ℕ) :
    phOf (setLx (gpost (cBld a p c) (bnx (setLx (zW r 990) 990)) ri k) i) = 23 ∧
      Ok c (setLx (gpost (cBld a p c) (bnx (setLx (zW r 990) 990)) ri k) i) := by
  have hD : Disp (setLx (zW r 990) 990) r := disp_trans (disp_setLx _ 990) (disp_zW r le_rfl)
  obtain ⟨_, hok⟩ := bnx_props hw c _ (ok_of_disp hD h.2.2)
  set X := bnx (setLx (zW r 990) 990)
  set Y := setG (ext X ri) (gcnt X + k)
  have hY : Disp Y X := disp_trans (disp_setG _ _) (disp_ext (le_refl 990) X ri)
  have e : gpost (cBld a p c) X ri k = setLx (setPh Y 23) 0 := rfl
  rw [e]
  have hE := disp_trans (disp_setLx (setLx (setPh Y 23) 0) i) (disp_setLx (setPh Y 23) 0)
  exact ⟨hE.ph.trans (ph_set _ (by omega)), ok_of_disp hE (ok_setPh _ _ (ok_of_disp hY hok))⟩
noncomputable def sBld (fB : ℕ → ℕ) (c : ℕ) (hC : p.cCB (p.tj c) < 2 ^ w * 2 ^ w) :
    PhS (oramM (withR a p)) O (Z 21 c) (Z 24 c) :=
  PhS.bcall (oramM (withR a p)) (selR a p) (selR_spec a p) (selR_dep a p) O (Z 21 c) (Z 24 c)
    (cBld a p c) hC hw (a.csb (p.tj c)) (fB (p.tj c)) bnx (fun r => setLx (setPh r 24) 0) (fun _ h => h.2.1)
    (fun r h i hi => by
      have hD := disp_trans (disp_setLx (zW r i) i) (disp_zW r hi)
      exact step_21 a p _ (fun hd => h.2.2.1 (hD.dead.1 hd)) (hD.ph.trans h.1))
    (fun r h => by
      have hD : Disp (setLx (zW r 990) 990) r := disp_trans (disp_setLx _ 990) (disp_zW r le_rfl)
      obtain ⟨h22, hok⟩ := bnx_props hw c _ (ok_of_disp hD h.2.2)
      simp only [selR]; rw [if_neg (by omega), if_pos ⟨hok.1, h22⟩, hok.2])
    (fun r => by simp only [cBld, setLx, Function.update_self])
    (fun r h ri k i _ => by
      obtain ⟨h23, hok⟩ := bld_post a p hw c r h ri k i
      rw [step_23 a p _ hok.1 h23, hok.2])
    (fun r h ri k => z_of (by omega) _ (bld_post a p hw c r h ri k 990).2)
noncomputable def sCC (c : ℕ) (hcc : COk (p.cC c)) :
    PhS (oramM (withR a p)) O (Z 24 c) (CE 25 (p.cC c) c) :=
  sCirc _ O hw 24 (by omega) p.cC c (fun r hd h => step_24 a p r hd h)
    (fun r hd h hg => by rw [step_25 a p r hd h]; simp only [cOp]; rw [if_pos hg]) hcc
noncomputable def sCCe (c : ℕ) : PhS (oramM (withR a p)) O (CE 25 (p.cC c) c) (Z 26 c) :=
  sCEnd _ O 25 p.cC c (fun r => setLx (setPh r 26) 0) (Z 26 c)
    (fun r hd h => step_25 a p r hd h) (fun r _ h => z_of (by omega) r h)
include hw in
theorem bI_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : L0 27 c (bI r) := by
  have hD := disp_trans (disp_setMd (setPc (setLx (restoreG (setPh r 27)) 0) 0) 0)
    (disp_trans (disp_setPc (setLx (restoreG (setPh r 27)) 0) 0)
      (disp_trans (disp_setLx (restoreG (setPh r 27)) 0) (disp_restoreG (setPh r 27))))
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ h)⟩, ?_, ?_, ?_⟩
  · simp only [bI]; rw [lx_setMd, lx_setPc, lx_setLx']
  · simp only [bI]; rw [pc_setMd, pc_setPc _ (by omega)]
  · simp only [bI]; rw [md_setMd _ (by omega)]
noncomputable def sZP (c : ℕ) : PhS (oramM (withR a p)) O (Z 26 c) (L0 27 c) :=
  PhS.det _ O _ _ 991 (fun r m => (bI (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))
    (fun r m hp => by
      dsimp only
      have h := det_ld (oramM (withR a p)) O a.sbP bI hw r m (fun i hi => by
        have hD := disp_trans (disp_setLx (ldW a.sbP r m i) i) (disp_ldW a.sbP r m hi)
        exact step_26 a p _ (fun hd => hp.2.2.1 (hD.dead.1 hd)) (hD.ph.trans hp.1))
      rw [setLx_self r hp.2.1] at h
      exact h)
    (fun r m hp => bI_props hw c _ (ok_of_disp (disp_trans (disp_setLx _ 990) (disp_ldW a.sbP r m le_rfl))
      hp.2.2))
noncomputable def sBl (fP c : ℕ) (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w) :
    PhS (oramM (withR a p)) O (L0 27 c) (LoopEnd (p.nB c + 1) (InL 27 c)) :=
  PhS.loop (oramM (withR a p)) O fP a.MP a.baseP a.SpP (p.CB c) a.NP a.hNP (qB p.bB) (gB p.src)
    (p.nB c + 1) (InL 27 c) (inL_stab 27 c) (inL_setLx 27 c)
    (fun j _ => lt_of_le_of_lt (show (qB (w := w) p.bB j).length ≤ 1 by cases j <;> simp [qB])
      (Nat.one_lt_two_pow (by have := one_le_w hw; omega)))
    hnB
    (fun j r hj h1 h2 h3 => by
      have e := step_27d a p r h1.2.1 h1.1 (by rw [h2, h1.2.2]; exact hj) (by rw [h2]; exact h3)
      rw [h1.2.2, h2] at e; exact e)
    (fun j r hj h1 h2 h3 h4 => by
      have e := step_27g a p r h1.2.1 h1.1 (by rw [h2, h1.2.2]; exact hj) (by rw [h2, h3, h4]; omega)
      rw [h2] at e; exact e)
    (one_le_w hw) hCB (fun j _ s h => allSt_qB p.bB j s h)
noncomputable def sBe (c : ℕ) :
    PhS (oramM (withR a p)) O (LoopEnd (p.nB c + 1) (InL 27 c)) (P11 c) :=
  PhS.skip _ O _ _ (fun r => setPh r 11)
    (fun r h => step_27e a p r h.1.2.1 h.1.1 (by rw [h.2.1, h.1.2.2]; omega))
    (fun r h => ⟨ph_set _ (by omega), ok_setPh _ _ h.1.2⟩)
end bld
section whole
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE : ℕ → ℕ) (c : ℕ)
  (H : RHyp a p c)
noncomputable def rbS : PhS (oramM (withR a p)) O (R10 c) (P11 c) :=
  (sEntR a p O H.hw c).comp ((sXl a p O H.hw fP c H.hnX H.hCX).comp ((sXe a p O H.hw c).comp
    ((sSpR a p O H.hw c).comp ((sCA a p O H.hw c H.hA).comp ((sCAe a p O H.hw c).comp
    ((PhS.chain (I16 c) (sLevX a p O H.hw fE H.hLw H.hcCE c) a.L).comp ((sXEnd a p O H.hw c).comp
    ((sCB a p O H.hw c H.hB).comp ((sCBe a p O H.hw c).comp ((sBld a p O H.hw fB c H.hcCB).comp
    ((sCC a p O H.hw c H.hC).comp ((sCCe a p O H.hw c).comp ((sZP a p O H.hw c).comp
    ((sBl a p O H.hw fP c H.hnB H.hCB).comp (sBe a p O H.hw c)))))))))))))))
end whole
section acc
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ) (c : ℕ)
  (H : AHyp a c)
noncomputable def accR (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true) :
    PhS (oramM (withR a p)) O (P0 c) (Halted (c + 1)) :=
  (accS (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII).comp
    ((sReb (withR a p) O H.hw (c + 1) hdue).comp
      ((rbS a p O fP fB fE (c + 1) Hr).comp (sAns (withR a p) O H.hw (c + 1))))
noncomputable def accX (Hr : a.due (c + 1) = true → RHyp a p (c + 1)) :
    PhS (oramM (withR a p)) O (P0 c) (Halted (c + 1)) :=
  if hd : a.due (c + 1) = true then accR a p O fP fB fE fC c H (Hr hd) hd
  else accF (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII
    (by simp only [Bool.not_eq_true] at hd; exact hd)
end acc
open Classical in
noncomputable def haltK (Q : Regs w 1021 → Prop) : Cont w := fun r m =>
  if Q r then PMF.pure (some (r, m, [])) else PMF.pure none
section oram
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
open Classical in
noncomputable def accFam (c : ℕ) : PhS (oramM (withR a p)) O (P0 c) (Halted (c + 1)) :=
  if h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)) then
    accX a p O fP fB fE fC c h.1 h.2
  else PhS.bot _ O _ _
end oram
end Headline.Rebuild
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw
variable {w : ℕ}
noncomputable def bindOut (G : Cont w) :
    Option (Regs w 1021 × Mem w × Trace) → PMF (Option (Regs w 1021 × Mem w × Trace))
  | none => PMF.pure none
  | some (r, m, t) => (G r m).map (Machine.appendOut t)
theorem bindOut_appendOut (G : Cont w) (t1 : Trace) (z : Option (Regs w 1021 × Mem w × Trace)) :
    bindOut G (Machine.appendOut t1 z) = (bindOut G z).map (Machine.appendOut t1) := by
  rcases z with _ | ⟨r, m, t⟩
  · simp [bindOut, Machine.appendOut, PMF.pure_map]
  · simp only [bindOut, Machine.appendOut, Option.map_some, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp
noncomputable def stopC : Cont w := fun r m => PMF.pure (some (r, m, []))
theorem bindOut_stop (o : Option (Regs w 1021 × Mem w × Trace)) :
    bindOut stopC o = PMF.pure o := by
  rcases o with _ | ⟨r, m, t⟩
  · rfl
  · simp [bindOut, stopC, PMF.pure_map, Machine.appendOut]
section lin
variable {N : Machine w 1021} {O : Oracle w}
def Lin {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) : Prop :=
  ∃ L : Cont w, (∀ r m, P r → ∀ r' m' t, some (r', m', t) ∈ (L r m).support → Q r') ∧
    ∀ G r m, P r → S.W G r m = (L r m).bind (bindOut G)
theorem Lin.comp {P Q R : Regs w 1021 → Prop} {s1 : PhS N O P Q} {s2 : PhS N O Q R}
    (h1 : Lin s1) (h2 : Lin s2) : Lin (s1.comp s2) := by
  obtain ⟨L1, q1, e1⟩ := h1
  obtain ⟨L2, q2, e2⟩ := h2
  refine ⟨fun r m => (L1 r m).bind (bindOut L2), ?_, ?_⟩
  · intro r m hp r' m' t h
    rw [PMF.mem_support_bind_iff] at h
    obtain ⟨o, ho, h⟩ := h
    rcases o with _ | ⟨r1, m1, t1⟩
    · simp [bindOut] at h
    · simp only [bindOut, PMF.support_map, Set.mem_image] at h
      obtain ⟨z, hz, hz'⟩ := h
      rcases z with _ | ⟨r2, m2, t2⟩
      · simp [Machine.appendOut] at hz'
      · simp only [Machine.appendOut, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz'
        obtain ⟨rfl, rfl, -⟩ := hz'
        exact q2 r1 m1 (q1 r m hp r1 m1 t1 ho) _ _ _ hz
  · intro G r m hp
    show s1.W (s2.W G) r m = _
    rw [e1 _ r m hp, PMF.bind_bind]
    refine bind_congr_supp' _ _ _ fun o ho => ?_
    rcases o with _ | ⟨r1, m1, t1⟩
    · simp [bindOut]
    · simp only [bindOut]
      rw [e2 G r1 m1 (q1 r m hp r1 m1 t1 ho), PMF.map_bind, PMF.bind_map]
      congr 1; funext z
      exact (bindOut_appendOut G t1 z).symm
theorem Lin.idS {P : Regs w 1021 → Prop} : Lin (PhS.idS (N := N) (O := O) P) := by
  refine ⟨stopC, fun r m hp r' m' t h => ?_, fun G r m _ => ?_⟩
  · simp only [stopC, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [h.1]; exact hp
  · show G r m = _
    simp only [stopC, PMF.pure_bind, bindOut, Machine.appendOut, List.nil_append, Prod.mk.eta]
    rw [show (fun x : Regs w 1021 × Mem w × Trace => x) = id from rfl, Option.map_id, PMF.map_id]
theorem Lin.det {P Q : Regs w 1021 → Prop} (k : ℕ) (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 (d r m).2.1 (d r m).2.2 k)
    (hQ : ∀ r m, P r → Q (d r m).1) : Lin (PhS.det N O P Q k d hd hQ) := by
  refine ⟨fun r m => PMF.pure (some ((d r m).1, (d r m).2.1, (d r m).2.2)), fun r m hp r' m' t h => ?_,
    fun G r m _ => ?_⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact hQ r m hp
  · rw [PMF.pure_bind]; rfl
theorem Lin.skip {P Q : Regs w 1021 → Prop} (u : Regs w 1021 → Regs w 1021)
    (hst : ∀ r, P r → N.step r = Access.skipOp (u r)) (hQ : ∀ r, P r → Q (u r)) :
    Lin (Access.PhS.skip N O P Q u hst hQ) :=
  Lin.det _ _ _ _
theorem Lin.bot {P Q : Regs w 1021 → Prop} : Lin (Access.PhS.bot N O P Q) :=
  ⟨fun _ _ => PMF.pure none, fun r m _ r' m' t h => by simp at h,
    fun G r m _ => by rw [PMF.pure_bind]; rfl⟩
theorem Lin.chain (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1)))
    (h : ∀ j, Lin (s j)) : ∀ n, Lin (PhS.chain I s n)
  | 0 => Lin.idS
  | n + 1 => Lin.comp (Lin.chain I s h n) (h n)
end lin
section dop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (p : List (LIns (DS w) w)) (InD : Regs w 1021 → Prop)
  (hInD : ∀ r r', Stab r r' → InD r' → InD r)
  (hst : ∀ r, InD r → (pcOf r < p.length ∨ mdOf r = 1) → N.step r = dopOp MP base Sp C NP hNP p r)
  (hw : 1 ≤ w) (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) p s)
theorem dkG_bindOut (G : Cont w) (r : Regs w 1021) (m : Mem w)
    (o : Option (Regs w 960 × Mem w × Hist w)) :
    dkG base Sp C G p r m o = (dkG base Sp C stopC p r m o).bind (bindOut G) := by
  rcases o with _ | ⟨rP, mP, hs⟩
  · simp [dkG, bindOut]
  · simp only [dkG]
    split_ifs
    · simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
        List.append_nil]
    · rw [PMF.pure_bind]; rfl
theorem Lin.dop : Lin (PhS.dop N O fP MP base Sp C NP hNP p InD hInD hst hw hlen hC hI) := by
  refine ⟨fun r m => (pexec MP O fP NP hNP p (getDS r) (rd hP r) (view base Sp m)).bind
    (dkG base Sp C stopC p r m), ?_, fun G r m _ => ?_⟩
  · intro r m hp r' m' t h
    rw [PMF.mem_support_bind_iff] at h
    obtain ⟨o, -, h⟩ := h
    rcases o with _ | ⟨rP, mP, hs⟩
    · simp [dkG] at h
    · simp only [dkG] at h
      split_ifs at h
      · simp only [stopC, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Machine.appendOut,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        obtain ⟨d1, d2, d3⟩ := dctl_props p r hs (by rw [hp.2.1]; simpa using hlen)
        exact ⟨hInD _ _ (stab_ext _ _) (hInD _ _ d1 hp.1), by rw [pc_ext, d2, hp.2.1, Nat.zero_add],
          by rw [md_ext]; exact d3 hp.2.2⟩
      · simp at h
  · show (pexec MP O fP NP hNP p (getDS r) (rd hP r) (view base Sp m)).bind (dkG base Sp C G p r m) = _
    rw [PMF.bind_bind]
    congr 1; funext o
    exact dkG_bindOut base Sp C p G r m o
end dop
section comb
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (CCall.ldW sb r mem i) i) = CCall.ldOp sb nxt (setLx (CCall.ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (CCall.ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (CCall.ldW sb r mem 990) 990)) ri k) i) =
      CCall.svOp sb nxt2 (setLx (gpost c (nxt (setLx (CCall.ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (CCall.ldW sb r mem 990) 990)) ri k) 990)))
theorem Lin.ccall :
    Lin (PhS.ccall N sel hsel hdep O Pc Qc c hC hw sb f nxt nxt2 hx hL hselL hret hS hQ) := by
  refine ⟨fun r m => ccWG O c sb nxt2 stopC (nxt (setLx (CCall.ldW sb r m 990) 990)) m f, ?_,
    fun G r m _ => ?_⟩
  · intro r m hp r' m' t h
    simp only [ccWG, PMF.mem_support_bind_iff] at h
    obtain ⟨o, -, h⟩ := h
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp at h
    · simp only at h
      split_ifs at h
      · simp only [stopC, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Machine.appendOut,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact hQ r m hp ri ti.length
      · simp at h
  · show ccWG O c sb nxt2 G (nxt (setLx (CCall.ldW sb r m 990) 990)) m f = _
    simp only [ccWG, PMF.bind_bind]
    congr 1; funext o
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp [bindOut]
    · simp only
      split_ifs
      · simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
          List.append_nil]
      · rw [PMF.pure_bind]; rfl
end comb
section acc
open Headline.Access
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ)
  (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
theorem lin_sLev (j : ℕ) : Lin (sLev a O hw fC hLw hcC c j) := by
  unfold sLev
  split_ifs
  · exact Lin.comp (Lin.skip _ _ _) (by unfold sCall; apply Lin.ccall)
  · exact Lin.skip _ _ _
  · exact Lin.bot
theorem lin_sLoop : Lin (sLoop a O hw fC hLw hcC c) :=
  Lin.comp (Lin.chain _ _ (lin_sLev a O hw fC hLw hcC c) a.L) (Lin.skip _ _ _)
theorem lin_accS (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    Lin (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII) :=
  Lin.comp (Lin.skip _ _ _) (Lin.comp (by unfold sLk; apply Lin.dop) (Lin.comp (Lin.skip _ _ _)
    (Lin.comp (Lin.det _ _ _ _) (Lin.comp (lin_sLoop a O hw fC hLw hcC c) (Lin.comp (Lin.det _ _ _ _)
      (Lin.comp (by unfold sIn; apply Lin.dop) (Lin.skip _ _ _)))))))
theorem lin_accF (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
    (hdue : a.due (c + 1) = false) :
    Lin (accF a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII hdue) :=
  Lin.comp (lin_accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII)
    (Lin.comp (Lin.skip _ _ _) (Lin.skip _ _ _))
end acc
section obs
variable (bP SpP sbP : ℕ)
def kapR (e : ℕ) (r : Regs w 1021) : Regs w 1021 := fun i =>
  if e ≤ i.val ∧ i.val < 3 then Word.zero w else r i
def kapM (m : Mem w) : Mem w := fun x => if sbP ≤ x ∧ x < sbP + 990 then Word.zero w else m x
theorem kap_jr (e : ℕ) {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} (h : JR bP SpP sbP (.win e) rh mh rP mP r m) :
    kapR e r = kapR e (inst bP SpP sbP (.win e) rh mh rP mP).1 ∧
      kapM sbP m = kapM sbP (inst bP SpP sbP (.win e) rh mh rP mP).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨funext fun i => ?_, funext fun x => ?_⟩
  · simp only [kapR, inst, PForm.instR]
    by_cases hi : e ≤ i.val ∧ i.val < 3
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi]
      by_cases h3' : 3 ≤ i.val ∧ i.val < 963
      · rw [dif_pos h3']; exact h3 i h3'
      · rw [dif_neg h3']
        by_cases hl : i.val < 3
        · exact h2 i (by omega) hl
        · exact h1 i (by omega)
  · simp only [kapM, inst]
    split_ifs with hx
    · rfl
    · exact h4 x (by omega)
theorem jr_kap (e : ℕ) {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} :
    JR bP SpP sbP (.win e) rh mh rP mP r m ↔ JR bP SpP sbP (.win e) rh mh rP mP (kapR e r) (kapM sbP m) := by
  have k1 : ∀ i : Fin (1021 + 3), ¬ (e ≤ i.val ∧ i.val < 3) → kapR e r i = r i := fun i hi => by
    simp only [kapR]; rw [if_neg hi]
  have k2 : ∀ x, (x < sbP ∨ sbP + 990 ≤ x) → kapM sbP m x = m x := fun x hx => by
    simp only [kapM]; rw [if_neg (by omega)]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi => ?_, fun i hi h3' => ?_, fun i hi => ?_, fun x hx => ?_⟩
    · rw [k1 i (by omega)]; exact h1 i hi
    · rw [k1 i (by omega)]; exact h2 i hi h3'
    · rw [k1 i (by omega)]; exact h3 i hi
    · rw [k2 x hx]; exact h4 x hx
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi => ?_, fun i hi h3' => ?_, fun i hi => ?_, fun x hx => ?_⟩
    · rw [← k1 i (by omega)]; exact h1 i hi
    · rw [← k1 i (by omega)]; exact h2 i hi h3'
    · rw [← k1 i (by omega)]; exact h3 i hi
    · rw [← k2 x hx]; exact h4 x hx
noncomputable def kapC (e : ℕ) : Cont w := fun r m => PMF.pure (some (kapR e r, kapM sbP m, []))
theorem kapC_jins (e : ℕ) (Q : Regs w 1021 → Prop) : JIns bP SpP sbP (.win e) Q (kapC sbP e) := by
  intro rh mh rP mP r m _ hJ _
  obtain ⟨e1, e2⟩ := kap_jr bP SpP sbP e hJ
  simp only [kapC, e1, e2]
noncomputable def kernF {β : Type} (md : Md) (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)) :
    Option (CS w × Regs w 960 × Mem w × Hist w) → PMF (Option β)
  | some ((some (rh, mh, t), _), rP, mP, _) =>
    F (some ((inst bP SpP sbP md rh mh rP mP).1, (inst bP SpP sbP md rh mh rP mP).2, t))
  | _ => PMF.pure none
def OInv {β : Type} (md : Md) (Q : Regs w 1021 → Prop)
    (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)) : Prop :=
  F none = PMF.pure none ∧ ∀ rh mh rP mP r m t, JR bP SpP sbP md rh mh rP mP r m → HZ SpP mP →
    Q (inst bP SpP sbP md rh mh rP mP).1 →
      F (some (r, m, t)) = F (some ((inst bP SpP sbP md rh mh rP mP).1,
        (inst bP SpP sbP md rh mh rP mP).2, t))
variable (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021} {O : Oracle w}
theorem lin_stop {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} (hL : Lin S) (r : Regs w 1021) (m : Mem w)
    (hp : P r) : ∃ L : PMF (Option (Regs w 1021 × Mem w × Trace)),
      (∀ r' m' t, some (r', m', t) ∈ L.support → Q r') ∧ S.W stopC r m = L ∧
        ∀ G, S.W G r m = L.bind (bindOut G) := by
  obtain ⟨L, hq, hW⟩ := hL
  refine ⟨L r m, hq r m hp, ?_, fun G => hW G r m hp⟩
  rw [hW stopC r m hp]
  conv_rhs => rw [← PMF.bind_pure (L r m)]
  congr 1; funext o; exact bindOut_stop o
def kapO (e : ℕ) : Option (Regs w 1021 × Mem w × Trace) → Option (Regs w 1021 × Mem w × Trace) :=
  Option.map fun z => (kapR e z.1, kapM sbP z.2.1, z.2.2)
theorem bindOut_kapC (e : ℕ) (o : Option (Regs w 1021 × Mem w × Trace)) :
    bindOut (kapC sbP e) o = PMF.pure (kapO sbP e o) := by
  rcases o with _ | ⟨r, m, t⟩
  · rfl
  · simp [bindOut, kapC, kapO, PMF.pure_map, Machine.appendOut]
end obs
section fin
open Headline.Access
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
theorem dueU_hu (r r' : Regs w 1021) (h : HiEq r r') : HiEq (dueU a r) (dueU a r') := by
  have d := disp_hiEq h
  intro i hi
  simp only [dueU, d.ctr]
  split_ifs <;> simp only [CCall.setPh, Function.update_apply] <;> split_ifs <;> first | rfl | exact h i hi
theorem dueU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : dueU a r i = r i := by
  simp only [dueU]
  split_ifs <;> simp only [CCall.setPh] <;> rw [Function.update_of_ne (ne_hi i CCall.phR hi (by decide))]
theorem qi_P11 (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (P11 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e5 c hq.2⟩
theorem halted_agree {c : ℕ} {r r' : Regs w 1021}
    (h : ∀ i : Fin (1021 + 3), (i.val < 2 ∨ 963 ≤ i.val) → r i = r' i) (hq : Halted c r) :
    Halted c r' := by
  obtain ⟨e1, -, -, -, e5⟩ := hi_reads (fun i hi => h i (Or.inr hi) : HiEq r r')
  exact ⟨e1 ▸ hq.1, by rw [← h 1 (Or.inl (by decide))]; exact hq.2.1, e5 c hq.2.2⟩
theorem inst_agree (rh : Regs w 1021) (mh : Mem w) (rP : Regs w 960) (mP : Mem w) (e : ℕ)
    (i : Fin (1021 + 3)) (hi : i.val < 3 ∨ 963 ≤ i.val) :
    (inst a.baseP a.SpP a.sbP (.win e) rh mh rP mP).1 i = rh i := by
  simp only [inst, PForm.instR]; rw [dif_neg (by omega)]
theorem qi_halted (c : ℕ) : QI a.baseP a.SpP a.sbP (.win 2) (Halted (w := w) c) := by
  intro rh mh rP mP r m hJ hq
  refine halted_agree (fun i hi => ?_) hq
  rw [inst_agree a rh mh rP mP 2 i (by omega)]
  rcases hi with hi | hi
  · exact hJ.2.1 i hi (by omega)
  · exact hJ.1 i hi
theorem ansU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (h3 : 3 ≤ i.val) (hi : i.val < 963) :
    ansU r i = r i := by
  simp only [ansU, CCall.setPh]
  rw [Function.update_of_ne (ne_hi i CCall.phR hi (by decide)),
    Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
    Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
theorem ansU_0 (r : Regs w 1021) : ansU r 0 = r anR := by
  simp only [ansU, CCall.setPh]
  rw [Function.update_of_ne (show (0 : Fin (1021 + 3)) ≠ CCall.phR by decide),
    Function.update_of_ne (show (0 : Fin (1021 + 3)) ≠ 1 by decide), Function.update_self]
theorem ansU_1 (r : Regs w 1021) : ansU r 1 = Word.ofNat w (2 ^ w - 1) := by
  simp only [ansU, CCall.setPh]
  rw [Function.update_of_ne (show (1 : Fin (1021 + 3)) ≠ CCall.phR by decide), Function.update_self]
theorem jr_ans {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021}
    {m : Mem w} (hJ : JR a.baseP a.SpP a.sbP (.win 0) rh mh rP mP r m) :
    JR a.baseP a.SpP a.sbP (.win 2) (ansU rh) mh rP mP (ansU r) m := by
  obtain ⟨h1, -, h3, h4⟩ := hJ
  have key : ∀ i : Fin (1021 + 3), (i.val < 2 ∨ 963 ≤ i.val) → ansU r i = ansU rh i := by
    intro i hi
    rcases hi with hi | hi
    · obtain h0 | h1' : i.val = 0 ∨ i.val = 1 := by omega
      · have e : i = 0 := Fin.ext (by simp [h0])
        subst e
        rw [ansU_0, ansU_0]
        exact h1 _ (by decide)
      · have e : i = 1 := Fin.ext (by simp [h1'])
        subst e
        rw [ansU_1, ansU_1]
    · simp only [ansU, CCall.setPh]
      by_cases hp : i = CCall.phR
      · subst hp; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hp, Function.update_of_ne hp,
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
        exact h1 i hi
  refine ⟨fun i hi => key i (Or.inr hi), fun i hi _ => key i (Or.inl hi), fun i h => ?_, h4⟩
  rw [ansU_lo r i h.1 h.2]; exact h3 i h
end fin
section mrun
open Headline.Access Headline.Rebuild
theorem cntQ_liftH (p : List (PIns (CS w) w)) : cntQ (p.map liftH) = cntQ p := by
  induction p with
  | nil => rfl
  | cons i p ih => cases i <;> simp [liftH, cntQ, ih]
end mrun
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section mon
variable {N : Machine w 1021} {O : Oracle w}
theorem Lin.of_mon {P Q : Regs w 1021 → Prop} {S : PhS N O P Q}
    (h : ∀ G r m, P r → S.W G r m = (S.W stopC r m).bind (bindOut G)) : Lin S := by
  refine ⟨S.W stopC, fun r m hp r' m' t hy => ?_, h⟩
  by_contra hq
  have hle := S.mono stopC (Rebuild.haltK Q) (fun r m hq' => by
    simp only [stopC, Rebuild.haltK]; rw [if_pos hq']; exact leS_refl _) r m hp
  rw [h (Rebuild.haltK Q) r m hp] at hle
  have h1 := hle (r', m', t)
  rw [PMF.bind_apply] at h1
  have h0 : ∀ z, bindOut (Rebuild.haltK Q) z (some (r', m', t)) = 0 := by
    intro z
    rcases z with _ | ⟨r'', m'', t''⟩
    · simp [bindOut]
    · simp only [bindOut, Rebuild.haltK]
      split_ifs with hq''
      · simp only [PMF.pure_map, Machine.appendOut, Option.map_some, List.append_nil, PMF.pure_apply,
          Option.some.injEq, Prod.mk.injEq]
        rw [if_neg]
        rintro ⟨rfl, -, -⟩; exact hq hq''
      · simp [PMF.pure_map, Machine.appendOut]
  simp only [h0, mul_zero, tsum_zero, nonpos_iff_eq_zero] at h1
  exact (PMF.mem_support_iff _ _).1 hy h1
end mon
theorem mon_pcWG (O : Oracle w) (c : GCallS w 990) (tpre : Trace)
    (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (G : Cont w) (rL : Regs w 1021)
    (memL : Mem w) (f : ℕ) :
    pcWG O c tpre post G rL memL f = (pcWG O c tpre post stopC rL memL f).bind (bindOut G) := by
  simp only [pcWG, PMF.bind_bind]
  congr 1; funext o
  rcases o with _ | ⟨ri, mi, ti⟩
  · simp [bindOut]
  · simp only
    split_ifs
    · simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
        List.append_nil]
    · rw [PMF.pure_bind]; rfl
theorem bind_bindOut_map (G : Cont w) (t : Trace) (μ : PMF (Option (Regs w 1021 × Mem w × Trace))) :
    (μ.bind (bindOut G)).map (Machine.appendOut t) = (μ.map (Machine.appendOut t)).bind (bindOut G) := by
  rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext z
  exact (bindOut_appendOut G t z).symm
theorem mon_glK (X Y G : Cont w) (hXY : ∀ r m, X r m = (Y r m).bind (bindOut G)) (g : GOp w) (j : ℕ)
    (r : Regs w 1021) (m : Mem w) : glK X g j r m = (glK Y g j r m).bind (bindOut G) := by
  cases g with
  | rd a u => simp only [glK]; rw [hXY, bind_bindOut_map]
  | wr a v => simp only [glK]; rw [hXY, bind_bindOut_map]
  | nop => simp only [glK]; rw [hXY]
section pcall
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (P Q : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (kpre kpost f : ℕ)
  (pre : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpre : ∀ r m, P r → DetExec N O r m (pre r m).1 (pre r m).2.1 (pre r m).2.2 kpre)
  (hselL : ∀ r m, P r → sel (pre r m).1 = some c)
  (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpost : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w),
    DetExec N O (gpost c (pre r m).1 ri k) m' (post (gpost c (pre r m).1 ri k) m').1
      (post (gpost c (pre r m).1 ri k) m').2.1 (post (gpost c (pre r m).1 ri k) m').2.2 kpost)
  (hQ : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w), Q (post (gpost c (pre r m).1 ri k) m').1)
theorem lin_pcall :
    Lin (PhS.pcall N sel hsel hdep O P Q c hC kpre kpost f pre hpre hselL post hpost hQ) :=
  Lin.of_mon fun G _ _ _ => mon_pcWG O c _ post G _ _ f
end pcall
section loop
variable (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
theorem mon_lpWG (G : Cont w) : ∀ (k j : ℕ) (r : Regs w 1021) (m : Mem w),
    lpWG O fP MP base Sp C NP hNP q g G k j r m =
      (lpWG O fP MP base Sp C NP hNP q g stopC k j r m).bind (bindOut G) := by
  intro k
  induction k with
  | zero =>
    intro j r m
    simp only [lpWG, stopC, PMF.pure_bind, bindOut, appendOut_nil, PMF.map_id]
  | succ k ih =>
    intro j r m
    simp only [lpWG, PMF.bind_bind]
    congr 1; funext o
    rw [dkG_bindOut base Sp C (q j) (fun r' m' => glK (lpWG O fP MP base Sp C NP hNP q g G k (j + 1)) (g j) j r' m')
      r m o, dkG_bindOut base Sp C (q j)
        (fun r' m' => glK (lpWG O fP MP base Sp C NP hNP q g stopC k (j + 1)) (g j) j r' m') r m o,
      PMF.bind_bind]
    congr 1; funext z
    rcases z with _ | ⟨r1, m1, t1⟩
    · simp [bindOut]
    · simp only [bindOut]
      rw [mon_glK _ _ G (fun r m => ih (j + 1) r m) (g j) j r1 m1, bind_bindOut_map]
end loop
section acc
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
theorem lin_sCirc (N : Machine w 1021) (hw : 990 < 2 ^ w) (k : ℕ) (hk : k + 1 < 2 ^ w)
    (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (hz : ∀ r, ¬ IsDead r → phOf r = k → N.step r = zC k r)
    (hcs : ∀ r, ¬ IsDead r → phOf r = k + 1 →
      (PerfORAM.EmbedR.gateAt (cf (ctrOf r)) (PerfORAM.EmbedR.idx r)).isSome = true →
      N.step r = PerfORAM.EmbedR.embedStep (cf (ctrOf r)) r)
    (hcc : COk (cf c)) : Lin (sCirc N O hw k hk cf c hz hcs hcc) := by
  unfold sCirc
  refine Lin.of_mon fun G r m _ => ?_
  dsimp only [PhS.circ]
  rw [PMF.bind_bind]
  congr 1; funext t
  simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
    List.append_nil]
theorem lin_sCEnd (N : Machine w 1021) (k : ℕ) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (nx : Regs w 1021 → Regs w 1021) (Q : Regs w 1021 → Prop)
    (hs : ∀ r, ¬ IsDead r → phOf r = k → N.step r = cOp (cf (ctrOf r)) nx r)
    (hQ : ∀ r, phOf r = k → Ok c r → Q (nx r)) : Lin (sCEnd N O k cf c nx Q hs hQ) :=
  Lin.skip _ _ _
theorem lin_sLevX (hw : 990 < 2 ^ w) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
    (c j : ℕ) : Lin (sLevX a p O hw fE hLw hcCE c j) := by
  unfold sLevX
  split_ifs
  · refine Lin.comp (Lin.skip _ _ _) ?_
    unfold sExt PhS.ecall
    apply lin_pcall
  · exact Lin.skip _ _ _
  · exact Lin.bot
theorem lin_rbS (c : ℕ) (H : RHyp a p c) : Lin (rbS a p O fP fB fE c H) := by
  refine Lin.comp (Lin.skip _ _ _) (Lin.comp ?_ (Lin.comp (Lin.skip _ _ _) (Lin.comp (Lin.det _ _ _ _)
    (Lin.comp (lin_sCirc O _ _ _ _ _ _ _ _ _) (Lin.comp (lin_sCEnd O _ _ _ _ _ _ _ _) (Lin.comp
      (Lin.chain _ _ (lin_sLevX a p O fE H.hw H.hLw H.hcCE c) a.L) (Lin.comp (Lin.skip _ _ _)
        (Lin.comp (lin_sCirc O _ _ _ _ _ _ _ _ _) (Lin.comp (lin_sCEnd O _ _ _ _ _ _ _ _) (Lin.comp ?_
          (Lin.comp (lin_sCirc O _ _ _ _ _ _ _ _ _) (Lin.comp (lin_sCEnd O _ _ _ _ _ _ _ _) (Lin.comp (Lin.det _ _ _ _)
            (Lin.comp ?_ (Lin.skip _ _ _)))))))))))))))
  · exact Lin.of_mon fun G r m _ => mon_lpWG O fP a.MP a.baseP a.SpP (p.CX c) a.NP a.hNP (qX p.xa0)
      (gX p.xout) G p.nX 0 r m
  · unfold sBld PhS.bcall
    apply lin_pcall
  · exact Lin.of_mon fun G r m _ => mon_lpWG O fP a.MP a.baseP a.SpP (p.CB c) a.NP a.hNP (qB p.bB)
      (gB p.src) G (p.nB c + 1) 0 r m
theorem lin_accR (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true) :
    Lin (accR a p O fP fB fE fC c H Hr hdue) :=
  Lin.comp (lin_accS (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII)
    (Lin.comp (Lin.skip _ _ _) (Lin.comp (lin_rbS a p O fP fB fE (c + 1) Hr) (Lin.skip _ _ _)))
theorem lin_accX (c : ℕ) (H : AHyp a c) (Hr : a.due (c + 1) = true → RHyp a p (c + 1)) :
    Lin (accX a p O fP fB fE fC c H Hr) := by
  unfold accX
  split_ifs with hd
  · exact lin_accR a p O fP fB fE fC c H (Hr hd) hd
  · exact lin_accF (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII _
theorem lin_accFam (c : ℕ) : Lin (accFam a p O fP fB fE fC c) := by
  unfold accFam
  split_ifs with h
  · exact lin_accX a p O fP fB fE fC c h.1 h.2
  · exact Lin.bot
end acc
theorem hm_setPc (k : ℕ) : HiMap (w := w) fun r => setPc r k :=
  HiMap.upd _ (by decide) _ fun _ _ _ => rfl
theorem hm_setMd (k : ℕ) : HiMap (w := w) fun r => setMd r k :=
  HiMap.upd _ (by decide) _ fun _ _ _ => rfl
theorem hm_saveG : HiMap (w := w) Access.saveG := by
  refine ⟨fun r r' h i hi => ?_, fun r i hi => ?_⟩
  · simp only [Access.saveG, Function.update_apply]
    split_ifs <;> first | rfl | exact h _ (by decide) | exact h i hi
  · simp only [Access.saveG]
    rw [Function.update_of_ne (ne_hi i _ hi (by decide)), Function.update_of_ne (ne_hi i _ hi (by decide))]
theorem hm_restoreG : HiMap (w := w) Access.restoreG := by
  refine ⟨fun r r' h i hi => ?_, fun r i hi => ?_⟩
  · simp only [Access.restoreG, Function.update_apply]
    split_ifs <;> first | rfl | exact h _ (by decide) | exact h i hi
  · simp only [Access.restoreG]
    rw [Function.update_of_ne (ne_hi i _ hi (by decide)), Function.update_of_ne (ne_hi i _ hi (by decide))]
section rpf
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
theorem qi_R10 (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (R10 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem qi_ph10 (md : Md) (c : ℕ) :
    QI a.baseP a.SpP a.sbP md (fun r : Regs w 1021 => phOf r = 10 ∧ Ok c r) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem qi_L0 (md : Md) (k c : ℕ) : QI a.baseP a.SpP a.sbP md (L0 (w := w) k c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, -, e4, e5, e6, -⟩ := hiR h c
    exact ⟨⟨e1 ▸ hq.1.1, e6.1 hq.1.2⟩, e2 ▸ hq.2.1, e4 ▸ hq.2.2.1, e5 ▸ hq.2.2.2⟩
theorem qi_P11' (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (P11 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem hm_r10U : HiMap (w := w) r10U :=
  (hm_setMd 0).comp ((hm_setPc 0).comp ((hm_setLx 0).comp (hm_setPh 12)))
theorem hm_spR : HiMap (w := w) spR := (hm_setPh 14).comp ((hm_setLx 0).comp hm_saveG)
theorem hm_bI : HiMap (w := w) bI :=
  (hm_setMd 0).comp ((hm_setPc 0).comp ((hm_setLx 0).comp (hm_restoreG.comp (hm_setPh 27))))
end rpf
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
theorem hm_setDS (s : DS w) : HiMap (w := w) fun r => setDS r s := by
  refine ⟨fun r r' h i hi => ?_, fun r i hi => ?_⟩
  · simp only [setDS]
    split_ifs
    · rfl
    · exact h i hi
  · simp only [setDS]; rw [dif_neg (by omega)]
theorem hm_nxL (j : ℕ) (s : DS w) : HiMap (w := w) fun r => nxL r j s :=
  (hm_setPc 0).comp ((hm_setLx (j + 1)).comp (hm_setDS s))
section glue
def GAv (bP SpP sbP : ℕ) : GOp w → Prop
  | .rd a _ => (a < bP ∨ bP + SpP ≤ a) ∧ (a < sbP ∨ sbP + 990 ≤ a)
  | .wr a _ => (a < bP ∨ bP + SpP ≤ a) ∧ (a < sbP ∨ sbP + 990 ≤ a)
  | .nop => True
theorem glS_det (N : Machine w 1021) (O : Oracle w) (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w)
    (hs : N.step r = glOp g j r) :
    DetExec N O r m (Flat.glS g j r m).1 (Flat.glS g j r m).2.1 (Flat.glS g j r m).2.2 1 := by
  cases g with
  | rd a u => exact DetExec.read hs (DetExec.refl _ _)
  | wr a v => exact DetExec.write hs (DetExec.refl _ _)
  | nop => exact DetExec.skip hs (DetExec.refl _ _)
theorem glS_fst (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w) :
    ∃ s, (Flat.glS g j r m).1 = nxL r j s := by
  cases g with
  | rd a u => exact ⟨_, rfl⟩
  | wr a v => exact ⟨_, rfl⟩
  | nop => exact ⟨_, rfl⟩
theorem glK_eq (X : Cont w) (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w) :
    glK X g j r m = (X (Flat.glS g j r m).1 (Flat.glS g j r m).2.1).map
      (Machine.appendOut (Flat.glS g j r m).2.2) := by
  cases g with
  | rd a u => rfl
  | wr a v => rfl
  | nop => simp only [glK, Flat.glS, appendOut_nil, PMF.map_id]
noncomputable def PhS.glue (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop) (g : GOp w)
    (j : ℕ) (hs : ∀ r, P r → N.step r = glOp g j r) (hQ : ∀ r m, P r → Q (Flat.glS g j r m).1) :
    PhS N O P Q :=
  PhS.det N O P Q 1 (fun r m => Flat.glS g j r m) (fun r m hp => glS_det N O g j r m (hs r hp)) hQ
variable (bP SpP sbP : ℕ)
theorem jr_upd {e : ℕ} {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} (hJ : JR bP SpP sbP (.win e) rh mh rP mP r m) (a : ℕ)
    (ha : a < bP ∨ bP + SpP ≤ a) (v : Word w) :
    JR bP SpP sbP (.win e) rh (Function.update mh a v) rP mP r (Function.update m a v) := by
  refine ⟨hJ.1, hJ.2.1, hJ.2.2.1, fun x hx => ?_⟩
  by_cases hxa : x = a
  · subst hxa
    simp only [merge, Function.update_self]
    rw [if_neg (by omega)]
  · rw [Function.update_of_ne hxa, hJ.2.2.2 x hx]
    simp only [merge]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hxa]
theorem jr_glue (g : GOp w) (j : ℕ) (hg : GAv bP SpP sbP g) {rh : Regs w 1021} {mh : Mem w}
    {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP (.win 0) rh mh rP mP r m) :
    JR bP SpP sbP (.win 0) (Flat.glS g j rh mh).1 (Flat.glS g j rh mh).2.1 rP mP (Flat.glS g j r m).1
      (Flat.glS g j r m).2.1 ∧ (Flat.glS g j r m).2.2 = (Flat.glS g j rh mh).2.2 := by
  have hD : getDS r = getDS rh := getDS_hi hJ.1
  have hm : ∀ a, (a < bP ∨ bP + SpP ≤ a) → (a < sbP ∨ sbP + 990 ≤ a) → m a = mh a := fun a h1 h2 => by
    rw [hJ.2.2.2 a h2]; simp only [merge]; rw [if_neg (by omega)]
  cases g with
  | rd a u =>
    simp only [Flat.glS]
    rw [hD, hm a hg.1 hg.2]
    exact ⟨jr_skip bP SpP sbP (.win 0) _ (hm_nxL j _).1 (hm_nxL j _).2 hJ, trivial⟩
  | wr a v =>
    simp only [Flat.glS]
    rw [hD]
    exact ⟨jr_upd bP SpP sbP (jr_skip bP SpP sbP (.win 0) _ (hm_nxL j _).1 (hm_nxL j _).2 hJ) a hg.1 _,
      trivial⟩
  | nop =>
    simp only [Flat.glS]
    rw [hD]
    exact ⟨jr_skip bP SpP sbP (.win 0) _ (hm_nxL j _).1 (hm_nxL j _).2 hJ, trivial⟩
end glue
section loop
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
def LI (j : ℕ) (r : Regs w 1021) : Prop := (InP r ∧ lxOf r = j) ∧ pcOf r = 0 ∧ mdOf r = 0
theorem lx_stab {r r' : Regs w 1021} (h : Stab r r') : lxOf r = lxOf r' := by
  unfold lxOf; rw [h lxR (by decide) (by decide) (by decide) (by decide) (by decide)]
include hInP in
theorem inDj_stab (j : ℕ) (r r' : Regs w 1021) (h : Stab r r') (h' : InP r' ∧ lxOf r' = j) :
    InP r ∧ lxOf r = j :=
  ⟨hInP _ _ h h'.1, (lx_stab h).trans h'.2⟩
include hInP hInX hn in
theorem glue_LI (j : ℕ) (hj : j < n) (r : Regs w 1021) (m : Mem w)
    (h : (InP r ∧ lxOf r = j) ∧ pcOf r = (q j).length ∧ mdOf r = 0) :
    LI InP (j + 1) (Flat.glS (g j) j r m).1 := by
  obtain ⟨s, hs⟩ := glS_fst (g j) j r m
  rw [hs]
  exact ⟨⟨inP_nxL InP hInP hInX r j s h.1.1, lx_nxL r (by omega) s⟩, pc_nxL r j s,
    by rw [md_nxL]; exact h.2.2⟩
include bP SpP MP fP NP hNP hInP hInX hlen hn hst hgl hw hC hI in
noncomputable def itP (j : ℕ) (hj : j < n) : PhS N O (LI InP j) (LI InP (j + 1)) :=
  (PhS.dop N O fP MP bP SpP C NP hNP (q j) (fun r => InP r ∧ lxOf r = j) (inDj_stab InP hInP j)
    (fun r h h' => hst j r hj h.1 h.2 h') hw (hlen j hj) hC (hI j hj)).comp
    (PhS.glue N O _ _ (g j) j (fun r h => hgl j r hj h.1.1 h.1.2 h.2.1 h.2.2)
      (fun r m h => glue_LI q g n InP hInP hInX hn j hj r m h))
include bP SpP MP fP NP hNP hInP hInX hlen hn hst hgl hw hC hI in
noncomputable def itS (j : ℕ) : PhS N O (LI InP j) (LI InP (j + 1)) :=
  if hj : j < n then itP bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI j hj
  else Access.PhS.bot N O _ _
include hInP hInX hlen hn hst hgl hw hC hI in
theorem itS_W (j : ℕ) (hj : j < n) (G : Cont w) (k : ℕ) :
    (itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI j).W
        (lpWG O fP MP bP SpP C NP hNP q g G k (j + 1)) =
      lpWG O fP MP bP SpP C NP hNP q g G (k + 1) j := by
  funext r m
  unfold itS
  rw [dif_pos hj]
  show (pexec MP O fP NP hNP (q j) (getDS r) (rd hP r) (view bP SpP m)).bind
      (dkG bP SpP C (fun r' m' => ((lpWG O fP MP bP SpP C NP hNP q g G k (j + 1))
        (Flat.glS (g j) j r' m').1 (Flat.glS (g j) j r' m').2.1).map
          (Machine.appendOut (Flat.glS (g j) j r' m').2.2)) (q j) r m) = _
  simp only [lpWG]
  congr 2
  funext r' m'
  rw [glK_eq]
include hInP hInX hlen hn hst hgl hw hC hI in
theorem loop_chainW (G : Cont w) : ∀ i k, i + k = n →
    (PhS.chain (LI InP) (itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI)
        i).W (lpWG O fP MP bP SpP C NP hNP q g G k i) =
      lpWG O fP MP bP SpP C NP hNP q g G (i + k) 0 := by
  intro i
  induction i with
  | zero => intro k _; rw [Nat.zero_add]; rfl
  | succ i ih =>
    intro k hik
    show (PhS.chain (LI InP) _ i).W ((itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl
      hw hC hI i).W (lpWG O fP MP bP SpP C NP hNP q g G k (i + 1))) = _
    rw [itS_W bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI i (by omega) G k,
      ih (k + 1) (by omega)]
    congr 1; omega
end loop
section circ
open PerfORAM.EmbedR
theorem apply_frame {W : Type} (g : OblivCircuit.Gate W) (S : ℕ → Prop) (hS : ∀ i, ¬ S (g.addr i))
    (ρ : Fin g.m) (m m' : ℕ → W) (h : ∀ a, ¬ S a → m a = m' a) :
    (∀ a, ¬ S a → g.apply m ρ a = g.apply m' ρ a) ∧ ∀ a, S a → g.apply m ρ a = m a := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold OblivCircuit.Gate.apply
    by_cases hex : ∃ i, g.addr i = a
    · simp only [dif_pos hex]
      have e : (fun i => m (g.addr i)) = fun i => m' (g.addr i) := funext fun i => h _ (hS i)
      rw [e]
    · simp only [dif_neg hex]; exact h a ha
  · unfold OblivCircuit.Gate.apply
    have hex : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => hS i (hi ▸ ha)
    simp only [dif_neg hex]
theorem run_frame {W : Type} (S : ℕ → Prop) : ∀ (c : OblivCircuit.Circuit W), (∀ g ∈ c, ∀ i, ¬ S (g.addr i)) →
    ∀ (t : OblivCircuit.Circuit.Tape c) (m m' : ℕ → W), (∀ a, ¬ S a → m a = m' a) →
      (∀ a, ¬ S a → OblivCircuit.Circuit.run c t m a = OblivCircuit.Circuit.run c t m' a) ∧
        ∀ a, S a → OblivCircuit.Circuit.run c t m a = m a
  | [], _, _, _, _, h => ⟨h, fun _ _ => rfl⟩
  | g :: c, hc, t, m, m', h => by
    have hg := apply_frame g S (hc g (by simp)) t.1 m m' h
    have ih := run_frame S c (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')) t.2 _ _ hg.1
    refine ⟨ih.1, fun a ha => ?_⟩
    show OblivCircuit.Circuit.run c t.2 (g.apply m t.1) a = m a
    rw [ih.2 a ha, hg.2 a ha]
theorem run_ovl (bP SpP sbP : ℕ) (c : Circ w) (hc : ∀ g ∈ c, ∀ i, ¬ PS bP SpP sbP (g.addr i))
    (t : OblivCircuit.Circuit.Tape c) (rP : Regs w 960) (mh mP : Mem w) :
    OblivCircuit.Circuit.run c t (ovl sbP rP (merge bP SpP mh mP)) =
      ovl sbP rP (merge bP SpP (OblivCircuit.Circuit.run c t mh) mP) := by
  have hfr := run_frame (PS bP SpP sbP) c hc t (ovl sbP rP (merge bP SpP mh mP)) mh (fun a ha => by
    unfold PS at ha; simp only [ovl, merge]; rw [dif_neg (by omega), if_neg (by omega)])
  funext a
  by_cases ha : PS bP SpP sbP a
  · rw [hfr.2 a ha]
    unfold PS at ha
    simp only [ovl, merge]
    split_ifs <;> first | rfl | omega
  · rw [hfr.1 a ha]
    unfold PS at ha
    simp only [ovl, merge]; rw [dif_neg (by omega), if_neg (by omega)]
theorem hiEq_setIdx {r r' : Regs w 1021} (h : PForm.HiEq r r') (k : ℕ) :
    PForm.HiEq (setIdx r k) (setIdx r' k) := by
  intro i hi
  simp only [setIdx, Function.update_apply]
  split_ifs
  · rfl
  · rfl
  · exact h i hi
end circ
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.Access Headline.Rebuild
variable {w : ℕ}
theorem hi_prep (k : ℕ) {r r' : Regs w 1021} (h : PForm.HiEq r r') :
    PForm.HiEq (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1))
      (setPh (CPhase.cpre (setLx (zW r' 990) 990)) (k + 1)) := by
  intro i hi
  simp only [setPh, CPhase.cpre, PerfORAM.EmbedR.setIdx, setLx, zW, ldW, Function.update_apply]
  split_ifs <;> first | rfl | exact h i hi
theorem r0_zW {r r' : Regs w 1021} (h : PForm.HiEq r r') :
    R0 (setLx (zW r 990) 990) (setLx (zW r' 990) 990) := by
  intro i hi
  simp only [setLx, zW, ldW, Function.update_apply]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact h i (by omega)
theorem bnx_hi (x x' : Regs w 1021) (h : R0 x x') : bnx x = bnx x' := by
  simp only [bnx]; rw [setIn_R0 (K := 1021) h]
section rpf
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem inL_hi (k c : ℕ) (r r' : Regs w 1021) (h : PForm.HiEq r r') (hq : InL k c r) : InL k c r' := by
  obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
  exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem qi_LE (md : Md) (n k c : ℕ) : QI a.baseP a.SpP a.sbP md (LoopEnd n (InL (w := w) k c)) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h c
    exact ⟨inL_hi k c r r' h hq.1, e2 ▸ hq.2.1, e4 ▸ hq.2.2.1, e5 ▸ hq.2.2.2⟩
theorem qi_CE (md : Md) (k : ℕ) (cc : PerfORAM.EmbedR.Circ w) (c : ℕ) :
    QI a.baseP a.SpP a.sbP md (CE k cc c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, e7⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2.1, e7 ▸ hq.2.2⟩
end rpf
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section defs
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  {N : Machine w 1021} {O : Oracle w}
variable {bP SpP sbP MP fP NP hNP} in
noncomputable def PFormD.cnt_eq {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {mi mo : Md}
    {n n' : ℕ} (h : PFormD bP SpP sbP MP fP NP hNP S mi mo n) (e : n = n') :
    PFormD bP SpP sbP MP fP NP hNP S mi mo n' :=
  ⟨h.V, h.ν, h.prog, by subst e; exact h.spec⟩
end defs
section ccall
open Headline.CCall
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
variable (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r')
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
  (hlay : ∀ x, ((sb ≤ x ∧ x < sb + 990) ∨ (c.base ≤ x ∧ x < c.base + c.Sp)) →
    (x < bP ∨ bP + SpP ≤ x) ∧ (x < sbP ∨ sbP + 960 ≤ x))
  (hnxt : ∀ x x' : Regs w 1021, (∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) → nxt x = nxt x')
include hsel hdep hC hw hx hL hselL hret hS hQ hlay hnxt in
noncomputable def PFormD.ccall :
    PFormD bP SpP sbP MP fP NP hNP (PhS.ccall N sel hsel hdep O Pc Qc c hC hw sb f nxt nxt2 hx hL hselL hret
      hS hQ) .spl .spl 0 := by
  refine ⟨Fin f → Tape.Coin c.M, PMF.uniformOfFintype _,
    fun t => [PIns.up (ccU O c sb f nxt nxt2 t)], fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; rfl
  · intro rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h hx'
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, h3, -⟩ := h
    subst rP' mP'
    refine ⟨?_, hz⟩
    simp only [ccU, Option.bind_some] at hx'
    unfold ccD at hx'
    split at hx'
    · simp at hx'
    · rename_i ri mi ti _
      split_ifs at hx' with hg
      swap
      · simp at hx'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
      obtain ⟨rfl, -, -⟩ := hx'
      show Qc (nxt2 _)
      rw [← rL_spl bP SpP sbP c sb nxt hlay hnxt hJ.1 hJ.2]
      exact hQ r m hr ri ti.length
  · intro G hG rh mh rP mP r m t0 y hr hJ hz
    show (ccWG O c sb nxt2 G (nxt (setLx (ldW sb r m 990) 990)) m f).map (appendOut t0) = _
    rw [rL_spl bP SpP sbP c sb nxt hlay hnxt hJ.1 hJ.2]
    unfold ccWG
    rw [Tape.run_tape, view_spl bP SpP sbP c sb hlay hJ.2, PMF.bind_map, PMF.map_bind]
    congr 1; funext t
    rw [qexec_up1, PMF.pure_bind]
    simp only [Function.comp, ccU, Option.bind_some]
    unfold ccD
    split
    · rename_i hd
      rw [hd]; simp only [Option.map_none]; exact PMF.pure_map _ _
    · rename_i ri mi ti hd
      rw [hd]
      dsimp only
      split_ifs with hg
      · simp only [Option.map_some, kern, inst]
        rw [PMF.map_comp, appendOut_appendOut, mem_after_spl bP SpP sbP c sb hlay hJ.2]
      · exact PMF.pure_map _ _
end ccall
end Headline.PForm
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section sat
open Headline.Access
noncomputable def pfD_sLk (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP c : ℕ) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) (e : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLk a O hw fP c hCP hlL hIL) (.win e) (.win 0)
      (Dict.cnt (a.pL c)) :=
  PFormD.dop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis (a.CP c) (a.pL c) (InD 1 c) (inD_stab 1 c) _
    (one_le_w hw) hlL hCP hIL e
    (qi_hi _ _ _ _ _ fun r r' h hq => inD_hi 1 c _ r r' h hq)
noncomputable def pfD_sCall (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (c j : ℕ)
    (hC : a.cC j < 2 ^ w * 2 ^ w) (hj : j + 1 < 2 ^ w)
    (hlay : ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
      (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCall a O hw fC c j hC hj) .spl .spl 0 :=
  PFormD.ccall a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (oramM a) O (sel a) (sel_spec a) (sel_dep a) _ _
    (cLev a c j) hC hw (a.csb j) (fC j) ldU svU _ _ _ _ _ _ hlay ldU_hi
end sat
section spill
open Headline.CCall
noncomputable def pfD_sSp (a : Access.APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP c : ℕ)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) (e : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (Access.sSp a O hw c) (.win e) .spl 0 := by
  refine PFormD.det a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (.win e) .spl 991 _ _ _
    (qi_hi _ _ _ _ _ fun r r' h hq => ?_) fun rh mh rP mP r m _ hJ _ =>
      ⟨jr_spill a.baseP a.SpP a.sbP hdis e Access.spU (fun r r' h i hi => ?_) hJ, rfl⟩
  · have d := disp_hiEq h
    exact ⟨d.ph.symm.trans hq.1, by unfold lxOf; rw [← h lxR (by decide)]; exact hq.2.1,
      d.lv.symm.trans hq.2.2.1, ⟨fun hd => hq.2.2.2.1 (d.dead.2 hd), d.ctr.symm.trans hq.2.2.2.2⟩⟩
  · simp only [Access.spU, Access.saveG, CCall.setPh, setLx, Function.update_apply]
    split_ifs <;> first | rfl | exact h _ (by decide) | exact h i hi
noncomputable def pfD_sRl (a : Access.APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP c : ℕ)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (Access.sRl a O hw c) .spl (.win 0) 0 := by
  refine PFormD.det a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP .spl (.win 0) 991 _ _ _
    (qi_hi _ _ _ _ _ fun r r' h hq => inD_hi 8 c 0 r r' h hq) fun rh mh rP mP r m _ hJ _ =>
      ⟨jr_reload a.baseP a.SpP a.sbP hdis Access.riU (fun r r' h i hi => ?_)
        (fun r i hi => Frame.riU_lo r i hi) hJ, rfl⟩
  have hD : getDS r = getDS r' := getDS_hi h
  have hn : Access.neOf r = Access.neOf r' := by
    simp only [Access.neOf, h Access.adR (by decide), h Access.opR (by decide), h Access.daR (by decide),
      h Access.anR (by decide)]
  simp only [Access.riU, setPc, setMd, CCall.setPh, Function.update_apply]
  split_ifs
  · rfl
  · rfl
  · rfl
  · simp only [setDS, hD, hn]
    split_ifs
    · rfl
    · simp only [Access.restoreG, Function.update_apply]
      split_ifs
      · exact h _ (by decide)
      · exact h _ (by decide)
      · exact h i hi
end spill
section mid
open Headline.Access Headline.CCall
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hlay in
noncomputable def pfD_sLev (j : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLev a O hw fC hLw hcC c j) .spl .spl 0 := by
  delta sLev
  exact PFormD.dite
    (fun hj => PFormD.dite
      (fun hf => PFormD.comp _ _ _ _ _ _ _
        (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P4 a c _ j) (lvU_hu a) (lvU_lo a))
        (pfD_sCall a O hw fP fC c j _ _ (hlay j hj)) (qi_P4 a c _ j))
      (fun _ => PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_I3 a c _ (j + 1)) (lvU_hu a) (lvU_lo a)))
    (fun _ => PFormD.bot _ _ _ _ _ _ _ _ _)
include hlay in
noncomputable def pfD_sLoop : PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLoop a O hw fC hLw hcC c) .spl .spl 0 :=
  PFormD.comp _ _ _ _ _ _ _
    (PFormD.chain _ _ _ _ _ _ _ (I3 c) (sLev a O hw fC hLw hcC c) .spl (qi_I3 a c _)
      (pfD_sLev a O hw fP fC hLw hcC c hlay) a.L)
    (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P7 a c _) (lvU_hu a) (lvU_lo a)) (qi_I3 a c _ a.L)
noncomputable def PFormD.skip3 {N : Machine w 1021} {P Q : Regs w 1021 → Prop} (u : Regs w 1021 → Regs w 1021)
    (hst : ∀ r, P r → N.step r = skipOp (u r)) (hQ : ∀ r, P r → Q (u r))
    (hQI : QI a.baseP a.SpP a.sbP (.win 3) Q)
    (hu : ∀ r r', HiEq r r' → (∀ i : Fin (1021 + 3), i.val < 3 → r i = r' i) → HiEq (u r) (u r'))
    (hlo : ∀ r (i : Fin (1021 + 3)), i.val < 963 → u r i = r i) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (PhS.skip N O P Q u hst hQ) (.win 3) (.win 3) 0 :=
  PFormD.det _ _ _ _ _ _ _ (.win 3) (.win 3) 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJ _ =>
    ⟨⟨hu _ _ hJ.1 fun i hi => hJ.2.1 i hi hi, fun i h1 h2 => by
      dsimp only; rw [hlo _ i (by omega), hlo _ i (by omega)]; exact hJ.2.1 i h1 h2,
      fun i h => by dsimp only; rw [hlo _ i h.2]; exact hJ.2.2.1 i h, hJ.2.2.2⟩, rfl⟩
include hdis in
noncomputable def pfD_sIn (hCP : a.CP c < 2 ^ w * 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sIn a O hw fP c hCP hlI hII) (.win 0) (.win 0)
      (Dict.cnt (a.pI c)) :=
  PFormD.dop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis (a.CP c) (a.pI c) (InD 8 c) (inD_stab 8 c) _
    (one_le_w hw) hlI hCP hII 0 (qi_D a _ 8 c _)
include hdis hlay in
noncomputable def pfD_accS (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII)
      (.win 3) (.win 0) (Dict.cnt (a.pL c) + Dict.cnt (a.pI c)) := by
  have h : PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP
      (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII) (.win 3) (.win 0)
      (0 + (Dict.cnt (a.pL c) + (0 + (0 + (0 + (0 + (Dict.cnt (a.pI c) + 0))))))) := PFormD.comp _ _ _ _ _ _ _
    (PFormD.skip3 a O fP entU _ _ (qi_D a _ 1 c 0) entU_hu entU_lo)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sLk a O hw fP c hCP hlL hIL hdis 3)
      (PFormD.comp _ _ _ _ _ _ _
        (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P2 a c _) lkU_hu (fun r i hi => Frame.lkU_lo r i (by omega)))
        (PFormD.comp _ _ _ _ _ _ _ (pfD_sSp a O hw fP c hdis 0)
          (PFormD.comp _ _ _ _ _ _ _ (pfD_sLoop a O hw fP fC hLw hcC c hlay)
            (PFormD.comp _ _ _ _ _ _ _ (pfD_sRl a O hw fP c hdis)
              (PFormD.comp _ _ _ _ _ _ _ (pfD_sIn a O hw fP c hdis hCP hlI hII)
                (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P9 a _ (c + 1)) finU_hu finU_lo)
                (qi_D a _ 8 c _))
              (qi_D a _ 8 c 0))
            (qi_P7 a c _))
          (qi_I3 a c _ 0))
        (qi_P2 a c _))
      (qi_D a _ 1 c _))
    (qi_D a _ 1 c 0)
  exact PFormD.cnt_eq h (by simp only [Nat.zero_add, Nat.add_zero])
end mid
end Headline.PForm
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw
variable {w : ℕ}
section obs
variable (bP SpP sbP : ℕ)
variable (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021} {O : Oracle w}
abbrev PFormOE {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) (mi mo : Md) (n : ℕ) (V : Type) (ν : PMF V)
    (prog : V → List (PIns (CS w) w)) : Prop :=
  (∀ v, cntQ (prog v) = n) ∧
    (∀ v y rP mP x' rP' mP' hs,
      some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (none, y) rP mP).support → x'.1 = none) ∧
    (∀ rh mh rP mP r m t0 y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
      ∀ v x' rP' mP' hs rh' mh' t',
        some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (some (rh, mh, t0), y) rP mP).support →
        x'.1 = some (rh', mh', t') → Q (inst bP SpP sbP mo rh' mh' rP' mP').1 ∧ HZ SpP mP') ∧
    ∀ (β : Type) (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)), OInv bP SpP sbP mo Q F →
      ∀ rh mh rP mP r m y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
        (S.W stopC r m).bind F =
          ν.bind fun v => (qexec MP O fP NP hNP (prog v) (some (rh, mh, []), y) rP mP).bind
            (kernF bP SpP sbP mo F)
structure PFormOD {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) (mi mo : Md) (n : ℕ) : Type 1 where
  V : Type
  ν : PMF V
  prog : V → List (PIns (CS w) w)
  spec : PFormOE bP SpP sbP MP fP NP hNP S mi mo n V ν prog
noncomputable def PFormD.obs {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {e e' n : ℕ}
    (hpf : PFormD bP SpP sbP MP fP NP hNP S (.win e) (.win e') n) (hL : Lin S) :
    PFormOD bP SpP sbP MP fP NP hNP S (.win e) (.win e') n := by
  refine ⟨hpf.V, hpf.ν, hpf.prog, ?_⟩
  obtain ⟨V, ν, prog, hc, hd, hu, hW⟩ := hpf
  dsimp only
  refine ⟨hc, hd, hu, fun β F hF rh mh rP mP r m y hr hJ hz => ?_⟩
  obtain ⟨L, hLq, hLs, hLW⟩ := lin_stop hL r m hr
  rw [hLs]
  have hk : L.map (kapO sbP e') = ν.bind fun v => (qexec MP O fP NP hNP (prog v) (some (rh, mh, []), y)
      rP mP).bind (kern bP SpP sbP (.win e') (kapC sbP e')) := by
    have h1 := hW (kapC sbP e') (kapC_jins bP SpP sbP e' Q) rh mh rP mP r m [] y hr hJ hz
    rw [appendOut_nil, PMF.map_id, hLW] at h1
    rw [← h1, PMF.map]
    congr 1; funext o; exact (bindOut_kapC sbP e' o).symm
  have hkern : ∀ v, ∀ o ∈ (qexec MP O fP NP hNP (prog v) (some (rh, mh, []), y) rP mP).support,
      (kern bP SpP sbP (.win e') (kapC sbP e') o).bind F = kernF bP SpP sbP (.win e') F o := by
    intro v o ho
    rcases o with _ | ⟨⟨_ | ⟨rh', mh', t'⟩, y'⟩, rP', mP', hs⟩
    · simp only [kern, kernF, PMF.pure_bind]; exact hF.1
    · simp only [kern, kernF, PMF.pure_bind]; exact hF.1
    · obtain ⟨q1, z1⟩ := hu rh mh rP mP r m [] y hr hJ hz v _ rP' mP' hs rh' mh' t' ho rfl
      simp only [kern, kernF, kapC, PMF.pure_map, PMF.pure_bind, Machine.appendOut, Option.map_some,
        List.append_nil]
      have hj := jr_inst bP SpP sbP (.win e') rh' mh' rP' mP'
      exact hF.2 rh' mh' rP' mP' _ _ t' ((jr_kap bP SpP sbP e').1 hj) z1 q1
  have hfac : L.bind F = L.bind (F ∘ kapO sbP e') := by
    refine bind_congr_supp' _ _ _ fun o ho => ?_
    rcases o with _ | ⟨r', m', t⟩
    · rfl
    have hm : kapO sbP e' (some (r', m', t)) ∈ (L.map (kapO sbP e')).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨_, ho, rfl⟩
    rw [hk, PMF.mem_support_bind_iff] at hm
    obtain ⟨v, -, hm⟩ := hm
    rw [PMF.mem_support_bind_iff] at hm
    obtain ⟨o2, ho2, hm⟩ := hm
    rcases o2 with _ | ⟨⟨_ | ⟨rh', mh', t'⟩, y'⟩, rP', mP', hs⟩
    · simp [kern, kapO] at hm
    · simp [kern, kapO] at hm
    · obtain ⟨q1, z1⟩ := hu rh mh rP mP r m [] y hr hJ hz v _ rP' mP' hs rh' mh' t' ho2 rfl
      simp only [kern, kapC, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Machine.appendOut,
        Option.map_some, kapO, Option.some.injEq, Prod.mk.injEq, List.append_nil] at hm
      obtain ⟨e1, e2, rfl⟩ := hm
      have hj := jr_inst bP SpP sbP (.win e') rh' mh' rP' mP'
      have hk' := (jr_kap bP SpP sbP e').1 hj
      rw [← e1, ← e2] at hk'
      have hj' := (jr_kap bP SpP sbP e').2 hk'
      simp only [Function.comp, kapO, Option.map_some]
      rw [hF.2 rh' mh' rP' mP' _ _ t hj' z1 q1, hF.2 rh' mh' rP' mP' _ _ t hk' z1 q1]
  rw [hfac, ← PMF.bind_map, hk, PMF.bind_bind]
  congr 1; funext v
  rw [PMF.bind_bind]
  exact bind_congr_supp' _ _ _ (hkern v)
end obs
section fin
open Headline.Access
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
noncomputable def pfD_sNo (c : ℕ) (hdue : a.due c = false) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sNo a O hw c hdue) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) (dueU a) _ _ (qi_P11 a _ c) (dueU_hu a) (dueU_lo a)
noncomputable def PFormD.skipM {N : Machine w 1021} {P Q : Regs w 1021 → Prop} (mi mo : Md)
    (u : Regs w 1021 → Regs w 1021) (hst : ∀ r, P r → N.step r = skipOp (u r)) (hQ : ∀ r, P r → Q (u r))
    (hQI : QI a.baseP a.SpP a.sbP mo Q)
    (hJ : ∀ rh mh rP mP r m, JR a.baseP a.SpP a.sbP mi rh mh rP mP r m →
      JR a.baseP a.SpP a.sbP mo (u rh) mh rP mP (u r) m) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (Access.PhS.skip N O P Q u hst hQ) mi mo 0 :=
  PFormD.det _ _ _ _ _ _ _ mi mo 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJr _ => ⟨hJ _ _ _ _ _ _ hJr, rfl⟩
noncomputable def pfD_sAns (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sAns a O hw c) (.win 0) (.win 2) 0 :=
  PFormD.skipM a O fP (.win 0) (.win 2) ansU _ _ (qi_halted a c) fun _ _ _ _ _ _ hJ => jr_ans a hJ
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hdis hlay in
noncomputable def pfD_accF (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
    (hdue : a.due (c + 1) = false) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accF a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII hdue)
      (.win 3) (.win 2) (Dict.cnt (a.pL c) + Dict.cnt (a.pI c)) := by
  have h := PFormD.comp _ _ _ _ _ _ _ (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sNo a O hw fP (c + 1) hdue) (pfD_sAns a O hw fP (c + 1)) (qi_P11 a _ _))
    (qi_P9 a _ (c + 1))
  exact PFormD.cnt_eq h (by simp only [Nat.add_zero])
end fin
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.DispC
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Access Headline.CCall
variable {w : ℕ} {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
structure StV (r : Regs w 1021) : Prop where
  f1 : flagK r 1 ↔ (findKey S₁ (r adR)).isSome = true
  f2 : flagK r 2 ↔ (findKey S₁ (r adR)).isSome = false ∧ (findKey S₂ (r adR)).isSome = true
  v1 : flagK r 1 → findKey S₁ (r adR) = some (r rvR)
  v2 : flagK r 2 → findKey S₂ (r adR) = some (r rvR)
def qOf (r : Regs w 1021) : Option (Word w) := if (r fdR).val = 1 then none else some (r adR)
def ansOf (r : Regs w 1021) : Option (Word w) := if (r fdR).val = 1 then some (r anR) else none
theorem val_one (hw : 1 < 2 ^ w) : (Word.ofNat w 1).val = 1 := by
  simp only [Word.ofNat, Fin.val_mk]; exact Nat.mod_eq_of_lt hw
theorem ansL_eq (hw : 1 < 2 ^ w) (r : Regs w 1021) (hf : (r fdR).val ≠ 1) (H : StV S₁ S₂ r) :
    ansOf (ansL r) = combAnswer S₁ S₂ (some (r adR)) (answer r) := by
  have hne : fdR ≠ (anR : Fin (1021 + 3)) := by decide
  have u1 : ∀ x : Word w, ansOf (Function.update (Function.update r fdR (Word.ofNat w 1)) anR x) =
      some x := fun x => by
    simp only [ansOf, Function.update_apply, if_neg hne, if_true, val_one hw]
  unfold ansL
  rw [if_neg hf]
  simp only [combAnswer]
  by_cases h1 : flagK r 1
  · rw [if_pos (Or.inl h1), u1, H.v1 h1]
  · have n1 : findKey S₁ (r adR) = none := by
      cases e : findKey S₁ (r adR)
      · rfl
      · exact absurd (H.f1.2 (by rw [e]; rfl)) h1
    by_cases h2 : flagK r 2
    · rw [if_pos (Or.inr h2), u1, n1, H.v2 h2]
    · have n2 : findKey S₂ (r adR) = none := by
        cases e : findKey S₂ (r adR)
        · rfl
        · exact absurd (H.f2.2 ⟨by rw [n1]; rfl, by rw [e]; rfl⟩) h2
      rw [if_neg (by tauto), n1, n2]
      simp only [answer]
      by_cases h0 : r 0 = Word.ofNat w 1
      · rw [if_pos h0, if_pos h0, u1]
      · rw [if_neg h0, if_neg h0]
        simp only [ansOf, if_neg hf]
end Headline.DispC
end
section
set_option autoImplicit false
namespace Headline.DView
open OblivRAM OblivRAMLib OblivRAMLib.Machine OblivHT OblivHT2 CombX.Wrap CombX.CallGe Headline.Regmap Headline.GCall Headline.Dict Headline.CCall Headline.Seg Headline.Access Headline.Frame Headline.DispC Headline.DOp Headline.DOpP
variable {w : ℕ}
theorem mem_tgE {m : ℕ} (t : ℕ) (S : Fin m → Elem w) (e : Ent w) :
    e ∈ tgE t S ↔ ∃ p k v, S p = some (k, v) ∧ e = tagE t k v := by
  simp only [tgE, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : S p with
    | none => rw [h] at hp; cases hp
    | some kv => rw [h] at hp; cases hp; exact ⟨p, kv.1, kv.2, h, rfl⟩
  · rintro ⟨p, k, v, h, rfl⟩; exact ⟨p, by rw [h]; rfl⟩
theorem val_ofNat {t : ℕ} (h : t < 2 ^ w) : (Word.ofNat w t).val = t := by
  simp only [Word.ofNat]; exact Nat.mod_eq_of_lt h
theorem stampE_0 (e : Ent w) : stampE e 0 = e 0 := by unfold stampE; split_ifs <;> rfl
theorem key_stampE (e : Ent w) : key (stampE e) = key e := by unfold key; rw [stampE_0]
theorem key_mkS (s : ℕ → Bool) (e : Ent w) : key (mkS s e) = key e := by
  unfold mkS; split_ifs
  · exact key_stampE e
  · rfl
theorem mkS_tagE (s : ℕ → Bool) {t : ℕ} (k v : Word w) (ht : t / 4 % 2 = 0) (h4 : t + 4 < 2 ^ w) :
    mkS s (tagE t k v) = tagE (t + 4 * (s k.val).toNat) k v := by
  unfold mkS
  have hk : key (tagE t k v) = k.val := rfl
  rw [hk]
  cases hs : s k.val
  · simp
  · simp only [if_true, Bool.toNat_true]
    unfold stampE
    have h1 : ((tagE t k v) 1).val = t := val_ofNat (by omega)
    rw [h1, if_neg (by omega)]
    rfl
theorem mem_lvM {m₁ m₂ : ℕ} {i : ℕ} (hi : 8 * i + 8 ≤ 2 ^ w) (s : ℕ → Bool) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) (e : Ent w) :
    e ∈ lvM i s S₁ S₂ ↔
      (∃ p k v, S₁ p = some (k, v) ∧ e = tagE (8 * i + 1 + 4 * (s k.val).toNat) k v) ∨
      (∃ p k v, S₂ p = some (k, v) ∧ e = tagE (8 * i + 2 + 4 * (s k.val).toNat) k v) := by
  unfold lvM
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases List.mem_append.1 hx with h1 | h2
    · obtain ⟨p, k, v, hp, rfl⟩ := (mem_tgE _ _ _).1 h1
      exact Or.inl ⟨p, k, v, hp, mkS_tagE s k v (by omega) (by omega)⟩
    · obtain ⟨p, k, v, hp, rfl⟩ := (mem_tgE _ _ _).1 h2
      exact Or.inr ⟨p, k, v, hp, mkS_tagE s k v (by omega) (by omega)⟩
  · rintro (⟨p, k, v, hp, rfl⟩ | ⟨p, k, v, hp, rfl⟩)
    · exact ⟨tagE (8 * i + 1) k v, List.mem_append_left _ ((mem_tgE _ _ _).2 ⟨p, k, v, hp, rfl⟩),
        mkS_tagE s k v (by omega) (by omega)⟩
    · exact ⟨tagE (8 * i + 2) k v, List.mem_append_right _ ((mem_tgE _ _ _).2 ⟨p, k, v, hp, rfl⟩),
        mkS_tagE s k v (by omega) (by omega)⟩
def KeyFun {m : ℕ} (S : Fin m → Elem w) : Prop :=
  ∀ p q (k v v' : Word w), S p = some (k, v) → S q = some (k, v') → v = v'
theorem findKey_isSome {m : ℕ} (S : Fin m → Elem w) (k : Word w) :
    (findKey S k).isSome = true ↔ ∃ p v, S p = some (k, v) := by
  unfold findKey
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]; exact h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact h
theorem findKey_of {m : ℕ} {S : Fin m → Elem w} (hS : KeyFun S) {p : Fin m} {k v : Word w}
    (h : S p = some (k, v)) : findKey S k = some v := by
  unfold findKey
  have hx : ∃ i v, S i = some (k, v) := ⟨p, v, h⟩
  rw [dif_pos hx]
  have h2 := Classical.choose_spec (Classical.choose_spec hx)
  rw [hS _ _ _ _ _ h2 h]
section inv
variable {m₁ m₂ : ℕ} (L : ℕ) (live : ℕ → Bool) (St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w))
def DVInv (V : List (Ent w)) : Prop :=
  ∃ F B, ∃ σ : ℕ → ℕ → Bool, V = F ++ B ∧ (∀ e ∈ F, tagSt (e 1) = 0) ∧ BOk L live St σ B
end inv
theorem ls_tag {m₁ m₂ : ℕ} {L : ℕ} {live : ℕ → Bool}
    {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)} {σ : ℕ → ℕ → Bool} (hL : 8 * L ≤ 2 ^ w)
    {e : Ent w} (h : LS L live St σ e) :
    ∃ i < L, live i = true ∧ tagLev (e 1) = i ∧ (e 1).val < 8 * L ∧
      ((tagSt (e 1) = 1 ∧ (e 1).val = 8 * i + 1 + 4 * (σ i (key e)).toNat ∧
          ∃ p, (St i).1 p = some (e 0, e 2)) ∨
        (tagSt (e 1) = 2 ∧ (e 1).val = 8 * i + 2 + 4 * (σ i (key e)).toNat ∧
          ∃ p, (St i).2 p = some (e 0, e 2))) := by
  obtain ⟨i, hi, hl, he⟩ := h
  refine ⟨i, hi, hl, ?_⟩
  rcases (mem_lvM (by omega) _ _ _ e).1 he with ⟨p, k, v, hp, rfl⟩ | ⟨p, k, v, hp, rfl⟩
  · have hb := Bool.toNat_le (σ i k.val)
    have hv : (tagE (8 * i + 1 + 4 * (σ i k.val).toNat) k v 1).val = 8 * i + 1 + 4 * (σ i k.val).toNat :=
      val_ofNat (by omega)
    refine ⟨?_, by rw [hv]; omega, Or.inl ⟨?_, by rw [hv]; rfl, p, hp⟩⟩
    · unfold tagLev; rw [hv]; omega
    · unfold tagSt; rw [hv]; omega
  · have hb := Bool.toNat_le (σ i k.val)
    have hv : (tagE (8 * i + 2 + 4 * (σ i k.val).toNat) k v 1).val = 8 * i + 2 + 4 * (σ i k.val).toNat :=
      val_ofNat (by omega)
    refine ⟨?_, by rw [hv]; omega, Or.inr ⟨?_, by rw [hv]; rfl, p, hp⟩⟩
    · unfold tagLev; rw [hv]; omega
    · unfold tagSt; rw [hv]; omega
theorem find_B {F B : List (Ent w)} (hF : ∀ e ∈ F, tagSt (e 1) = 0) {k : ℕ} {e : Ent w}
    (h : (F ++ B).find? (fk k) = some e) (he : tagSt (e 1) ≠ 0) : B.find? (fk k) = some e := by
  rw [List.find?_append] at h
  cases hf : F.find? (fk k) with
  | none => rw [hf] at h; simpa using h
  | some e' =>
    rw [hf] at h
    simp only [Option.some_or] at h
    cases h
    exact absurd (hF _ (List.mem_of_find?_eq_some hf)) he
theorem key_of_find {l : List (Ent w)} {k : ℕ} {e : Ent w} (h : l.find? (fk k) = some e) :
    key e = k := by
  have := List.find?_some h
  simpa [fk] using this
theorem find_isSome_of_mem {l : List (Ent w)} {k : ℕ} {e : Ent w} (he : e ∈ l) (hk : key e = k) :
    ∃ e', l.find? (fk k) = some e' := by
  cases h : l.find? (fk k) with
  | some e' => exact ⟨e', rfl⟩
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp [fk, hk]) (h e he)
structure LInv (V : List (Ent w)) (r : Regs w 1021) : Prop where
  rnone : V.find? (fk (r adR).val) = none → (r rhR).val ≠ 1
  rsome : ∀ e, V.find? (fk (r adR).val) = some e → (r rhR).val = 1 ∧ r rtR = e 1 ∧ r rvR = e 2
  nf : (r fdR).val ≠ 1 → r anR = Word.zero w ∧
    ∀ e, V.find? (fk (r adR).val) = some e → tagSt (e 1) ≠ 0 ∧ lvOf r ≤ tagLev (e 1)
  kb : (r adR).val < 2 ^ w - 1
structure StF {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (r : Regs w 1021) :
    Prop where
  f1 : flagK r 1 ↔ (findKey S₁ (r adR)).isSome = true
  f2 : flagK r 2 ↔ (findKey S₁ (r adR)).isSome = false ∧ (findKey S₂ (r adR)).isSome = true
section main
variable {m₁ m₂ : ℕ} {L : ℕ} {live : ℕ → Bool} {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)}
  {V : List (Ent w)} {r : Regs w 1021}
theorem res_live (hL : 8 * L ≤ 2 ^ w) (hD : DVInv L live St V) (hI : LInv V r)
    (hf : (r fdR).val ≠ 1) (hk : (r adR).val < 2 ^ w - 1) {e : Ent w}
    (he : V.find? (fk (r adR).val) = some e) :
    ∃ σ : ℕ → ℕ → Bool, ∃ j < L, live j = true ∧ lvOf r ≤ j ∧ tagLev (e 1) = j ∧
      ((tagSt (e 1) = 1 ∧ (e 1).val = 8 * j + 1 + 4 * (σ j (r adR).val).toNat ∧
          ∃ p, (St j).1 p = some (r adR, e 2)) ∨
        (tagSt (e 1) = 2 ∧ (e 1).val = 8 * j + 2 + 4 * (σ j (r adR).val).toNat ∧
          ∃ p, (St j).2 p = some (r adR, e 2))) ∧
      ∀ e', LS L live St σ e' → key e' = (r adR).val → (e 1).val ≤ (e' 1).val := by
  obtain ⟨F, B, σ, rfl, hF, hB⟩ := hD
  obtain ⟨hne, hlev⟩ := (hI.nf hf).2 e he
  have hB' := find_B hF he hne
  have hke := key_of_find hB'
  have he0 : e 0 = r adR := Fin.ext hke
  have hls := (hB.memb e (by rw [hke]; exact hk)).1 (List.mem_of_find?_eq_some hB')
  obtain ⟨j, hj, hl, htl, -, ht⟩ := ls_tag hL hls
  rw [he0, hke] at ht
  exact ⟨σ, j, hj, hl, htl ▸ hlev, htl, ht, hB.first _ e hB' hk⟩
theorem ls_slot1 {σ : ℕ → ℕ → Bool} {i : ℕ} (hi : i < L) (hlive : live i = true) {p : Fin m₁} {k v : Word w}
    (h : (St i).1 p = some (k, v)) : LS L live St σ (mkS (σ i) (tagE (8 * i + 1) k v)) :=
  ⟨i, hi, hlive, List.mem_map.2 ⟨_, List.mem_append_left _ ((mem_tgE _ _ _).2 ⟨p, _, _, h, rfl⟩), rfl⟩⟩
theorem ls_slot2 {σ : ℕ → ℕ → Bool} {i : ℕ} (hi : i < L) (hlive : live i = true) {p : Fin m₂} {k v : Word w}
    (h : (St i).2 p = some (k, v)) : LS L live St σ (mkS (σ i) (tagE (8 * i + 2) k v)) :=
  ⟨i, hi, hlive, List.mem_map.2 ⟨_, List.mem_append_right _ ((mem_tgE _ _ _).2 ⟨p, _, _, h, rfl⟩), rfl⟩⟩
theorem tv_slot (hL : 8 * L ≤ 2 ^ w) (σ : ℕ → ℕ → Bool) {i : ℕ} (hi : i < L) (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
    (k v : Word w) :
    ((mkS (σ i) (tagE (8 * i + κ) k v)) 1).val = 8 * i + κ + 4 * (σ i k.val).toNat := by
  rw [mkS_tagE _ _ _ (by omega) (by omega)]
  exact val_ofNat (by have := Bool.toNat_le (σ i k.val); omega)
theorem stF_level (hL : 8 * L ≤ 2 ^ w) (hD : DVInv L live St V) (hI : LInv V r)
    (hi : lvOf r < L) (hlive : live (lvOf r) = true) (hf : (r fdR).val ≠ 1)
    (hk : (r adR).val < 2 ^ w - 1) : StF (St (lvOf r)).1 (St (lvOf r)).2 r := by
  set i := lvOf r with hi_def
  cases hV : V.find? (fk (r adR).val) with
  | none =>
    have hrh := hI.rnone hV
    obtain ⟨F, B, σ, hVe, _, hB⟩ := hD
    have nin : ∀ e, LS L live St σ e → key e = (r adR).val → False := fun e he hke => by
      have := (hB.memb e (by rw [hke]; exact hk)).2 he
      obtain ⟨e', he'⟩ := find_isSome_of_mem (List.mem_append_right F this) hke
      rw [← hVe, hV] at he'; cases he'
    have n1 : (findKey (St i).1 (r adR)).isSome = false := by
      cases h : (findKey (St i).1 (r adR)).isSome
      · rfl
      · obtain ⟨p, v, hp⟩ := (findKey_isSome _ _).1 h
        exact (nin _ (ls_slot1 hi hlive hp) (by rw [key_mkS]; rfl)).elim
    have n2 : (findKey (St i).2 (r adR)).isSome = false := by
      cases h : (findKey (St i).2 (r adR)).isSome
      · rfl
      · obtain ⟨p, v, hp⟩ := (findKey_isSome _ _).1 h
        exact (nin _ (ls_slot2 hi hlive hp) (by rw [key_mkS]; rfl)).elim
    refine ⟨⟨fun h => (hrh h.1).elim, fun h => by rw [n1] at h; cases h⟩,
      ⟨fun h => (hrh h.1).elim, fun h => by rw [n2] at h; cases h.2⟩⟩
  | some e =>
    obtain ⟨hrh, hrt, _⟩ := hI.rsome e hV
    obtain ⟨σ, j, _, _, hij, htl, ht, hmin⟩ := res_live hL hD hI hf hk hV
    have tv1 := tv_slot hL σ hi 1 (Or.inl rfl) (r adR)
    have tv2 := tv_slot hL σ hi 2 (Or.inr rfl) (r adR)
    have hbi := Bool.toNat_le (σ i (r adR).val)
    have hbj := Bool.toNat_le (σ j (r adR).val)
    have hlv : ∀ k, flagK r k ↔ tagLev (e 1) = i ∧ tagSt (e 1) = k := fun k => by
      unfold flagK; rw [hrt]; exact ⟨fun h => h.2, fun h => ⟨hrh, h⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hlv]
      constructor
      · rintro ⟨hl1, hs1⟩
        rcases ht with ⟨_, _, p, hp⟩ | ⟨h1, _⟩
        · have hji : j = i := by rw [← htl, hl1]
          rw [hji] at hp
          exact (findKey_isSome _ _).2 ⟨p, _, hp⟩
        · rw [h1] at hs1; cases hs1
      · intro h
        obtain ⟨p, v, hp⟩ := (findKey_isSome _ _).1 h
        have := hmin _ (ls_slot1 hi hlive hp) (by rw [key_mkS]; rfl)
        rw [tv1 v] at this
        rcases ht with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact ⟨by rw [htl]; omega, h1⟩
        · have hji : j = i := by omega
          rw [hji] at h2; omega
    · rw [hlv]
      constructor
      · rintro ⟨hl1, hs1⟩
        rcases ht with ⟨h1, _⟩ | ⟨_, h2, p, hp⟩
        · rw [h1] at hs1; cases hs1
        · have hji : j = i := by rw [← htl, hl1]
          rw [hji] at hp h2
          refine ⟨?_, (findKey_isSome _ _).2 ⟨p, _, hp⟩⟩
          cases h : (findKey (St i).1 (r adR)).isSome
          · rfl
          · obtain ⟨q, v, hq⟩ := (findKey_isSome _ _).1 h
            have := hmin _ (ls_slot1 hi hlive hq) (by rw [key_mkS]; rfl)
            rw [tv1 v] at this; omega
      · rintro ⟨n1, h2⟩
        obtain ⟨p, v, hp⟩ := (findKey_isSome _ _).1 h2
        have := hmin _ (ls_slot2 hi hlive hp) (by rw [key_mkS]; rfl)
        rw [tv2 v] at this
        rcases ht with ⟨h1, h3, q, hq⟩ | ⟨h1, h3, _⟩
        · have hji : j = i := by omega
          rw [hji] at hq
          rw [(findKey_isSome _ _).2 ⟨q, _, hq⟩] at n1; cases n1
        · exact ⟨by rw [htl]; omega, h1⟩
theorem stV_level (hL : 8 * L ≤ 2 ^ w) (hD : DVInv L live St V) (hI : LInv V r)
    (hi : lvOf r < L) (hlive : live (lvOf r) = true) (hf : (r fdR).val ≠ 1)
    (hk : (r adR).val < 2 ^ w - 1) (hK1 : KeyFun (St (lvOf r)).1) (hK2 : KeyFun (St (lvOf r)).2) :
    StV (St (lvOf r)).1 (St (lvOf r)).2 r := by
  have H := stF_level hL hD hI hi hlive hf hk
  have hval : flagK r 1 ∨ flagK r 2 → ∃ e, V.find? (fk (r adR).val) = some e := fun h => by
    cases hV : V.find? (fk (r adR).val) with
    | some e => exact ⟨e, rfl⟩
    | none => exact absurd (by rcases h with h | h <;> exact h.1) (hI.rnone hV)
  refine ⟨H.f1, H.f2, fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨e, he⟩ := hval (Or.inl h1)
    obtain ⟨hrh, hrt, hrv⟩ := hI.rsome e he
    obtain ⟨σ, j, _, _, hij, htl, ht, _⟩ := res_live hL hD hI hf hk he
    have hs : tagSt (e 1) = 1 := by rw [← hrt]; exact h1.2.2
    have hl : tagLev (e 1) = lvOf r := by rw [← hrt]; exact h1.2.1
    rcases ht with ⟨_, _, p, hp⟩ | ⟨h, _⟩
    · rw [htl] at hl; rw [hl] at hp
      rw [hrv]; exact findKey_of hK1 hp
    · rw [h] at hs; cases hs
  · obtain ⟨e, he⟩ := hval (Or.inr h2)
    obtain ⟨hrh, hrt, hrv⟩ := hI.rsome e he
    obtain ⟨σ, j, _, _, hij, htl, ht, _⟩ := res_live hL hD hI hf hk he
    have hs : tagSt (e 1) = 2 := by rw [← hrt]; exact h2.2.2
    have hl : tagLev (e 1) = lvOf r := by rw [← hrt]; exact h2.2.1
    rcases ht with ⟨h, _⟩ | ⟨_, _, p, hp⟩
    · rw [h] at hs; cases hs
    · rw [htl] at hl; rw [hl] at hp
      rw [hrv]; exact findKey_of hK2 hp
end main
theorem cmdOf_eqF {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (r : Regs w 1021)
    (h : (r fdR).val ≠ 1 → StF S₁ S₂ r) : cmdOf r = lookupCmdX S₁ S₂ (qOf r) := by
  unfold cmdOf qOf
  by_cases hf : (r fdR).val = 1
  · rw [if_pos hf, if_pos hf]; rfl
  · have H := h hf
    rw [if_neg hf, if_neg hf]
    simp only [lookupCmdX]
    by_cases h1 : flagK r 1
    · rw [if_pos h1, if_pos (H.f1.1 h1)]
    · have n1 : (findKey S₁ (r adR)).isSome = false := by
        cases e : (findKey S₁ (r adR)).isSome
        · rfl
        · exact absurd (H.f1.2 e) h1
      rw [if_neg h1, if_neg (show ¬ ((findKey S₁ (r adR)).isSome = true) by rw [n1]; decide)]
      by_cases h2 : flagK r 2
      · rw [if_pos h2, if_pos (H.f2.1 h2).2]
      · have n2 : (findKey S₂ (r adR)).isSome = false := by
          cases e : (findKey S₂ (r adR)).isSome
          · rfl
          · exact absurd (H.f2.2 ⟨n1, e⟩) h2
        rw [if_neg h2, if_neg (show ¬ ((findKey S₂ (r adR)).isSome = true) by rw [n2]; decide)]
def KD (r s : Regs w 1021) : Prop := ∀ i, HD i → s i = r i
theorem kd_trans {r s t : Regs w 1021} (h1 : KD r s) (h2 : KD s t) : KD r t :=
  fun i hi => (h2 i hi).trans (h1 i hi)
theorem kd_upd (r : Regs w 1021) (j : Fin (1021 + 3)) (v : Word w) (hj : ¬ HD j) :
    KD r (Function.update r j v) := fun i hi => by
  rw [Function.update_of_ne]; rintro rfl; exact hj hi
theorem kd_setPh (r : Regs w 1021) (k : ℕ) : KD r (setPh r k) :=
  kd_upd r _ _ (by unfold HD; decide)
theorem kd_setLx (r : Regs w 1021) (k : ℕ) : KD r (setLx r k) :=
  kd_upd r _ _ (by unfold HD; decide)
theorem kd_setLv (r : Regs w 1021) (k : ℕ) : KD r (setLv r k) :=
  kd_upd r _ _ (by unfold HD; decide)
theorem kd_setG (r : Regs w 1021) (k : ℕ) : KD r (setG r k) :=
  kd_trans (kd_upd r _ _ (by unfold HD; decide)) (kd_upd _ _ _ (by unfold HD; decide))
theorem kd_setIn (r : Regs w 1021) (x : Fin 3 → Word w) : KD r (setIn r x) := fun i hi => by
  simp only [setIn]; rw [dif_neg (by have := hi.1; omega)]
theorem kd_ldW (sb : ℕ) (r : Regs w 1021) (m : Mem w) : KD r (ldW sb r m 990) := fun i hi => by
  simp only [ldW]; rw [if_neg (by have := hi.1; omega)]
theorem kd_ext (r : Regs w 1021) (x : Regs w 990) : KD r (ext r x) := fun i hi =>
  ext_hi r x i (by have := hi.1; omega)
theorem kd_lvOf {r s : Regs w 1021} (h : KD r s) : s adR = r adR ∧ s fdR = r fdR ∧ s anR = r anR ∧
    s rhR = r rhR ∧ s rtR = r rtR ∧ s rvR = r rvR :=
  ⟨h _ (by unfold HD; decide), h _ (by unfold HD; decide), h _ (by unfold HD; decide),
    h _ (by unfold HD; decide), h _ (by unfold HD; decide), h _ (by unfold HD; decide)⟩
theorem linv_congr {V : List (Ent w)} {r s : Regs w 1021} (h : KD r s) (hl : lvOf s = lvOf r)
    (hI : LInv V r) : LInv V s := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := kd_lvOf h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a1, a4]; exact hI.rnone
  · rw [a1, a4, a5, a6]; exact hI.rsome
  · rw [a1, a2, a3, hl]; exact hI.nf
  · rw [a1]; exact hI.kb
theorem lkU_regs (r : Regs w 1021) :
    lkU r adR = r adR ∧
    lkU r rhR = Word.ofNat w (if (getDS r).res.isSome then 1 else 0) ∧
    lkU r rtR = ((getDS r).res.getD (fun _ => Word.zero w)) 1 ∧
    lkU r rvR = ((getDS r).res.getD (fun _ => Word.zero w)) 2 ∧
    lkU r fdR = Word.ofNat w (if foundD (getDS r) then 1 else 0) ∧
    lkU r anR = (if foundD (getDS r) then ((getDS r).res.getD (fun _ => Word.zero w)) 2
      else Word.zero w) ∧
    lvOf (lkU r) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [lkU, lvOf, setPh, setLx, setLv, Function.update_apply,
      if_true, if_false] <;> rfl
theorem linv_lkU {V : List (Ent w)} (hw : 1 < 2 ^ w) (r : Regs w 1021)
    (hres : (getDS r).res = V.find? (fk (r adR).val)) (hk : (r adR).val < 2 ^ w - 1) :
    LInv V (lkU r) ∧ lvOf (lkU r) = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lkU_regs r
  refine ⟨⟨fun h => ?_, fun e he => ?_, fun hf => ?_, by rw [a1]; exact hk⟩, a7⟩
  · rw [a1] at h; rw [← hres] at h
    rw [a2, h]; simp [Word.ofNat]
  · rw [a1] at he; rw [← hres] at he
    rw [a2, a3, a4, he]; simp only [Option.isSome_some, if_true, Option.getD_some]
    exact ⟨val_ofNat hw, by simp, by simp⟩
  · rw [a1]; rw [← hres]
    have nfd : ¬ foundD (getDS r) := fun h => by
      rw [a5, if_pos h] at hf; exact hf (val_ofNat hw)
    refine ⟨by rw [a6, if_neg nfd], fun e he => ⟨fun h0 => nfd ⟨e, he, h0⟩, by rw [a7]; omega⟩⟩
theorem linv_skip {m₁ m₂ : ℕ} {L : ℕ} {live : ℕ → Bool}
    {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)} {V : List (Ent w)} (hL : 8 * L ≤ 2 ^ w)
    (hD : DVInv L live St V) {r : Regs w 1021} (hI : LInv V r) (hlive : live (lvOf r) = false)
    (hj : lvOf r + 1 < 2 ^ w) : LInv V (setLv r (lvOf r + 1)) := by
  have hK := kd_setLv r (lvOf r + 1)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := kd_lvOf hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a1, a4]; exact hI.rnone
  · rw [a1, a4, a5, a6]; exact hI.rsome
  · rw [a1, a2, a3, lv_set _ hj]
    intro hf
    refine ⟨(hI.nf hf).1, fun e he => ⟨((hI.nf hf).2 e he).1, ?_⟩⟩
    obtain ⟨σ, j, _, hl, hij, htl, _, _⟩ := res_live hL hD hI hf hI.kb he
    rw [htl]
    rcases Nat.lt_or_eq_of_le hij with h | h
    · omega
    · rw [← h] at hl; rw [hl] at hlive; cases hlive
  · rw [a1]; exact hI.kb
theorem ansL_cases (s : Regs w 1021) (hw : 1 < 2 ^ w) :
    (∀ i, i ≠ fdR → i ≠ anR → ansL s i = s i) ∧
      ((ansL s fdR).val = 1 ∨ (ansL s = s ∧ (s fdR).val ≠ 1 ∧ ¬ flagK s 1 ∧ ¬ flagK s 2)) := by
  have hne : fdR ≠ (anR : Fin (1021 + 3)) := by decide
  have u : ∀ x : Word w, (∀ i, i ≠ fdR → i ≠ anR →
      Function.update (Function.update s fdR (Word.ofNat w 1)) anR x i = s i) ∧
      (Function.update (Function.update s fdR (Word.ofNat w 1)) anR x fdR).val = 1 := fun x =>
    ⟨fun i h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1],
      by rw [Function.update_of_ne hne, Function.update_self]; exact val_ofNat hw⟩
  unfold ansL
  split_ifs with h1 h2 h3
  · exact ⟨fun _ _ _ => rfl, Or.inl h1⟩
  · exact ⟨(u _).1, Or.inl (u _).2⟩
  · exact ⟨(u _).1, Or.inl (u _).2⟩
  · exact ⟨fun _ _ _ => rfl, Or.inr ⟨rfl, h1, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩⟩
theorem linv_svU {m₁ m₂ : ℕ} {L : ℕ} {live : ℕ → Bool}
    {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)} {V : List (Ent w)} (hL : 8 * L ≤ 2 ^ w)
    (hw : 1 < 2 ^ w) (hD : DVInv L live St V) {s : Regs w 1021} (hI : LInv V s)
    (hj : lvOf s + 1 < 2 ^ w) : LInv V (svU s) ∧ lvOf (svU s) = lvOf s + 1 := by
  have hlv : lvOf (svU s) = lvOf s + 1 := by
    simp only [svU]; rw [lv_setPh, (disp_setLx _ 0).lv, lv_set _ hj]
  refine ⟨?_, hlv⟩
  have hK : KD (ansL s) (svU s) :=
    kd_trans (kd_setLv _ _) (kd_trans (kd_setLx _ _) (kd_setPh _ _))
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := kd_lvOf hK
  obtain ⟨hA, hC⟩ := ansL_cases s hw
  have c1 : ansL s adR = s adR := hA _ (by decide) (by decide)
  have c4 : ansL s rhR = s rhR := hA _ (by decide) (by decide)
  have c5 : ansL s rtR = s rtR := hA _ (by decide) (by decide)
  have c6 : ansL s rvR = s rvR := hA _ (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b1, b4, c1, c4]; exact hI.rnone
  · rw [b1, b4, b5, b6, c1, c4, c5, c6]; exact hI.rsome
  · rw [b1, b2, b3, c1, hlv]
    intro hf
    rcases hC with h | ⟨he, hf', n1, n2⟩
    · exact absurd h hf
    · rw [he]
      refine ⟨(hI.nf hf').1, fun e hfe => ⟨((hI.nf hf').2 e hfe).1, ?_⟩⟩
      obtain ⟨hrh, hrt, _⟩ := hI.rsome e hfe
      obtain ⟨σ, j, _, _, hij, htl, ht, _⟩ := res_live hL hD hI hf' hI.kb hfe
      rw [htl]
      rcases Nat.lt_or_eq_of_le hij with h | h
      · omega
      · rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd ⟨hrh, by rw [hrt, htl, h], by rw [hrt, h1]⟩ n1
        · exact absurd ⟨hrh, by rw [hrt, htl, h], by rw [hrt, h1]⟩ n2
  · rw [b1, c1]; exact hI.kb
theorem cmdOf_congr {r s : Regs w 1021} (h : KD r s) (hl : lvOf s = lvOf r) : cmdOf s = cmdOf r := by
  obtain ⟨a1, a2, _, a4, a5, _⟩ := kd_lvOf h
  have hf : ∀ k, flagK s k ↔ flagK r k := fun k => by unfold flagK; rw [a4, a5, hl]
  unfold cmdOf
  rw [a2, a1]
  by_cases h1 : (r fdR).val = 1
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases f1 : flagK r 1
    · rw [if_pos f1, if_pos ((hf 1).2 f1)]
    · rw [if_neg f1, if_neg (fun h => f1 ((hf 1).1 h))]
      by_cases f2 : flagK r 2
      · rw [if_pos f2, if_pos ((hf 2).2 f2)]
      · rw [if_neg f2, if_neg (fun h => f2 ((hf 2).1 h))]
noncomputable def callIn (a : APar w) (_c j : ℕ) (r : Regs w 1021) (m : Mem w) : Regs w 1021 :=
  ldU (setLx (ldW (a.csb j) (lvU a r) m 990) 990)
noncomputable def callOut (a : APar w) (c j : ℕ) (r : Regs w 1021) (m : Mem w) (ri : Regs w 990)
    (k : ℕ) : Regs w 1021 :=
  setLx (gpost (cLev a c j) (callIn a c j r m) ri k) 990
theorem lvU_full (a : APar w) (c j : ℕ) (r : Regs w 1021) (h : I3 c j r) (hj : j < a.L)
    (hf : a.full c j = true) : lvU a r = setPh r 4 := by
  simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_pos hf]
theorem lvU_empty (a : APar w) (c j : ℕ) (r : Regs w 1021) (h : I3 c j r) (hj : j < a.L)
    (hf : a.full c j = false) : lvU a r = setLv r (j + 1) := by
  simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_neg (by simp [hf])]
theorem callIn_kd (a : APar w) (c j : ℕ) (r : Regs w 1021) (m : Mem w) (h : I3 c j r) (hj : j < a.L)
    (hf : a.full c j = true) : KD r (callIn a c j r m) ∧ lvOf (callIn a c j r m) = lvOf r := by
  have e1 : callIn a c j r m =
      setG (setPh (setIn (setLx (ldW (a.csb j) (setPh r 4) m 990) 990)
        (cmdOf (setLx (ldW (a.csb j) (setPh r 4) m 990) 990))) 5) 0 := by
    simp only [callIn, ldU]; rw [lvU_full a c j r h hj hf]
  rw [e1]
  refine ⟨kd_trans (kd_trans (kd_trans (kd_trans (kd_setPh r 4) (kd_ldW _ _ _)) (kd_setLx _ _))
    (kd_trans (kd_setIn _ _) (kd_setPh _ _))) (kd_setG _ _), ?_⟩
  rw [(disp_setG _ _).lv, lv_setPh, (disp_setIn _ _).lv, (disp_setLx _ _).lv,
    (disp_ldW _ _ _ le_rfl).lv, lv_setPh]
theorem callOut_kd (a : APar w) (c j : ℕ) (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ)
    (h : I3 c j r) (hj : j < a.L) (hf : a.full c j = true) :
    KD r (callOut a c j r m ri k) ∧ lvOf (callOut a c j r m ri k) = lvOf r := by
  obtain ⟨k1, l1⟩ := callIn_kd a c j r m h hj hf
  have e1 : callOut a c j r m ri k = setLx (setLx (setPh (setG (ext (callIn a c j r m) ri)
      (gcnt (callIn a c j r m) + k)) 6) 0) 990 := rfl
  rw [e1]
  refine ⟨kd_trans k1 (kd_trans (kd_trans (kd_trans (kd_ext _ _) (kd_setG _ _)) (kd_trans
    (kd_setPh _ _) (kd_setLx _ _))) (kd_setLx _ _)), ?_⟩
  rw [(disp_setLx _ _).lv, (disp_setLx _ _).lv, lv_setPh, (disp_setG _ _).lv,
    (disp_ext (le_refl 990) _ _).lv, l1]
section level
variable {m₁ m₂ : ℕ} (a : APar w) {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)}
  {V : List (Ent w)} (c : ℕ)
theorem cmd_level (hL : 8 * a.L ≤ 2 ^ w) (hD : DVInv a.L (a.full c) St V) (j : ℕ) (r : Regs w 1021)
    (m : Mem w) (h : I3 c j r) (hI : LInv V r) (hj : j < a.L) (hf : a.full c j = true) :
    cmdOf (setLx (ldW (a.csb j) (lvU a r) m 990) 990) = lookupCmdX (St j).1 (St j).2 (qOf r) := by
  have hK : KD r (setLx (ldW (a.csb j) (lvU a r) m 990) 990) := by
    rw [lvU_full a c j r h hj hf]
    exact kd_trans (kd_trans (kd_setPh r 4) (kd_ldW _ _ _)) (kd_setLx _ _)
  have hl : lvOf (setLx (ldW (a.csb j) (lvU a r) m 990) 990) = lvOf r := by
    rw [lvU_full a c j r h hj hf, (disp_setLx _ _).lv, (disp_ldW _ _ _ le_rfl).lv, lv_setPh]
  rw [cmdOf_congr hK hl]
  have hlv : lvOf r = j := h.2.2.1
  refine cmdOf_eqF _ _ r fun hfd => ?_
  have := stF_level hL hD hI (by rw [hlv]; exact hj) (by rw [hlv]; exact hf) hfd hI.kb
  rw [hlv] at this; exact this
theorem ans_level (hL : 8 * a.L ≤ 2 ^ w) (hw : 1 < 2 ^ w) (hD : DVInv a.L (a.full c) St V) (j : ℕ)
    (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ) (h : I3 c j r) (hI : LInv V r)
    (hj : j < a.L) (hf : a.full c j = true) (hnf : (r fdR).val ≠ 1)
    (hK1 : KeyFun (St j).1) (hK2 : KeyFun (St j).2) :
    ansOf (ansL (callOut a c j r m ri k)) =
      combAnswer (St j).1 (St j).2 (some (r adR)) (answer (callOut a c j r m ri k)) := by
  obtain ⟨hK, hl⟩ := callOut_kd a c j r m ri k h hj hf
  obtain ⟨a1, a2, _, _, _, _⟩ := kd_lvOf hK
  have hI' := linv_congr hK hl hI
  have hlv : lvOf (callOut a c j r m ri k) = j := hl.trans h.2.2.1
  have hS := stV_level hL hD hI' (by rw [hlv]; exact hj) (by rw [hlv]; exact hf)
    (by rw [a2]; exact hnf) hI'.kb (by rw [hlv]; exact hK1) (by rw [hlv]; exact hK2)
  rw [hlv] at hS
  rw [ansL_eq _ _ hw _ (by rw [a2]; exact hnf) hS, a1]
end level
theorem riU_ne (hw : 1 ≤ w) (r : Regs w 1021) :
    getDS (riU r) = { getDS r with ne := neOf r } := by
  have hk : ∀ i : Fin 17, setPc (setMd (setPh (setDS (restoreG r) { getDS r with ne := neOf r })
      8) 0) 0 (dR i) = setDS (restoreG r) { getDS r with ne := neOf r } (dR i) := fun i => by
    have hi := i.isLt
    have n1 : dR i ≠ pcR := fun e => by
      have := congrArg Fin.val e; simp only [dR_val] at this; revert this; simp [pcR, cR]; omega
    have n2 : dR i ≠ mdR := fun e => by
      have := congrArg Fin.val e; simp only [dR_val] at this; revert this; simp [mdR, cR]; omega
    have n3 : dR i ≠ phR := fun e => by
      have := congrArg Fin.val e; simp only [dR_val] at this; revert this; simp [phR, cR]; omega
    simp only [setPc, setMd, setPh]
    rw [Function.update_of_ne n1, Function.update_of_ne n2, Function.update_of_ne n3]
  have e : getDS (riU r) = getDS (setDS (restoreG r) { getDS r with ne := neOf r }) := by
    simp only [getDS]; congr 1; funext i; exact hk i
  rw [e, getDS_setDS _ _ _ hw]
  have b := bd_getDS (w := w) r
  exact ⟨b.1, by have := b.2.1; show (getDS r).pos < 2 ^ w; have := Nat.two_pow_pos w; omega,
    by have := b.2.2; show (getDS r).j < 2 ^ w; have := Nat.two_pow_pos w; omega⟩
end Headline.DView
end
section
namespace OptCompactLib
open OblivCircuit
section Basic
variable {W : Type}
theorem cost_append (c₁ c₂ : Circuit W) :
    Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost]
theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl
theorem det_append {c₁ c₂ : Circuit W} (h₁ : Circuit.Deterministic c₁)
    (h₂ : Circuit.Deterministic c₂) : Circuit.Deterministic (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem arity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : Circuit.MaxArity c₁ K)
    (h₂ : Circuit.MaxArity c₂ K) : Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem det_nil : Circuit.Deterministic ([] : Circuit W) := fun _ h => by simp at h
theorem arity_nil (K : ℕ) : Circuit.MaxArity ([] : Circuit W) K := fun _ h => by simp at h
theorem cost_seqC : ∀ (cs : List (Circuit W)),
    Circuit.cost (seqC cs) = (cs.map Circuit.cost).sum
  | [] => rfl
  | c :: cs => by
    simp only [seqC, List.flatten_cons, List.map_cons, List.sum_cons]
    rw [cost_append]; rw [← cost_seqC cs]; rfl
theorem det_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, Circuit.Deterministic c) :
    Circuit.Deterministic (seqC cs) := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
theorem arity_seqC (cs : List (Circuit W)) {K : ℕ} (h : ∀ c ∈ cs, Circuit.MaxArity c K) :
    Circuit.MaxArity (seqC cs) K := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
theorem cost_seqC_le (cs : List (Circuit W)) (B : ℕ) (h : ∀ c ∈ cs, Circuit.cost c ≤ B) :
    Circuit.cost (seqC cs) ≤ cs.length * B := by
  rw [cost_seqC]
  have := List.sum_le_card_nsmul (cs.map Circuit.cost) B (by simpa using h)
  simpa using this
end Basic
section GateOf
variable {W : Type} [Inhabited W]
theorem cost_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.cost (opC L hL G) = L.length := by simp [opC, Circuit.cost, gateOf]
theorem det_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.Deterministic (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg; rfl
theorem arity_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) {K : ℕ}
    (hK : L.length ≤ K) : Circuit.MaxArity (opC L hL G) K := by
  intro g hg; simp [opC] at hg; subst hg; exact hK
end GateOf
end OptCompactLib
end
section
namespace OptCompactLib
open OblivCircuit
section RecSwap
variable {w : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_wordSwapC_le (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := by
  unfold wordSwapC; split_ifs
  · unfold cswapC; rw [cost_opC]; unfold cellsJ; split_ifs <;> simp
  · simp [cost_nil]
theorem cost_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.cost (recSwapC (w := w) s i k P) ≤ 4 * s := by
  unfold recSwapC
  have := cost_seqC_le ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC (w := w) s i k P j.val)) 4 (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
    exact cost_wordSwapC_le s i k P j)
  rw [List.length_map, List.length_reverse, List.length_finRange] at this; linarith
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.Deterministic (recSwapC (w := w) s i k P) := by
  unfold recSwapC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · exact det_opC _ _ _
  · exact det_nil
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.MaxArity (recSwapC (w := w) s i k P) 4 := by
  unfold recSwapC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · apply arity_opC; unfold cellsJ; split_ifs <;> simp
  · exact arity_nil _
end RecSwap
end OptCompactLib
end
section
namespace OptCompactLib
open OblivCircuit OptCompact
section SortNet
variable {w s n : ℕ}
theorem cost_netC_le (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.cost (netC (w := w) s key cs) ≤ cs.length * (4 * s) := by
  unfold netC
  have := cost_seqC_le (cs.map (compC (w := w) s key)) (4 * s) (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
    exact cost_recSwapC _ _ _ _)
  simpa using this
theorem det_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.Deterministic (netC (w := w) s key cs) := by
  unfold netC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact det_recSwapC _ _ _ _
theorem arity_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.MaxArity (netC (w := w) s key cs) 4 := by
  unfold netC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact arity_recSwapC _ _ _ _
theorem MaxArity.mono {W : Type} {c : Circuit W} {K K' : ℕ} (h : Circuit.MaxArity c K)
    (hK : K ≤ K') : Circuit.MaxArity c K' := fun g hg => (h g hg).trans hK
end SortNet
end OptCompactLib
end
section
namespace OptShuffleAux
open OblivCircuit Finset
variable {W : Type}
theorem shiftC_cost (c : Circuit W) (d : ℕ) : (shiftC c d).cost = c.cost := by
  simp [shiftC, Circuit.cost, Function.comp_def, shiftGate]
end OptShuffleAux
end
section
namespace OblivRAMLib.CExt
open OblivCircuit OptCompact OptCompactLib
section Pass
variable {W : Type} [Inhabited W]
theorem cost_cellC (g : CG W) : Circuit.cost (cellC g) ≤ g.src.length + 1 := by
  unfold cellC; rw [cost_opC]
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simpa using this
theorem det_cellC (g : CG W) : Circuit.Deterministic (cellC g) := det_opC _ _ _
theorem arity_cellC (g : CG W) {K : ℕ} (hK : g.src.length + 1 ≤ K) :
    Circuit.MaxArity (cellC g) K := by
  apply arity_opC
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simp at this; omega
theorem det_passC (gs : List (CG W)) : Circuit.Deterministic (passC gs) :=
  det_seqC _ (fun c hc => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hc; exact det_cellC g)
theorem arity_passC (gs : List (CG W)) {K : ℕ} (hK : ∀ g ∈ gs, g.src.length + 1 ≤ K) :
    Circuit.MaxArity (passC gs) K :=
  arity_seqC _ (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact arity_cellC g (hK g hg))
theorem cost_passC (gs : List (CG W)) {B : ℕ} (hB : ∀ g ∈ gs, g.src.length + 1 ≤ B) :
    Circuit.cost (passC gs) ≤ gs.length * B := by
  have := cost_seqC_le (gs.map cellC) B (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact (cost_cellC g).trans (hB g hg))
  simpa [passC] using this
end Pass
section Shift
variable {W : Type}
theorem det_shiftC (d : ℕ) (c : Circuit W) (h : c.Deterministic) :
    (OptShuffleAux.shiftC c d).Deterministic := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
theorem arity_shiftC (d : ℕ) (c : Circuit W) {K : ℕ} (h : c.MaxArity K) :
    (OptShuffleAux.shiftC c d).MaxArity K := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
end Shift
end OblivRAMLib.CExt
end
section
namespace PerfORAM
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
variable {w : ℕ}
theorem det_sortS (s n d : ℕ) (key : Word w → ℕ) : (sortS s n d key).Deterministic :=
  det_shiftC d _ (det_netC _ _)
theorem arity_sortS (s n d : ℕ) (key : Word w → ℕ) : (sortS s n d key).MaxArity 8 :=
  arity_shiftC d _ (MaxArity.mono (arity_netC _ _) (by norm_num))
theorem cost_sortS (s n d : ℕ) (key : Word w → ℕ) :
    (sortS s n d key).cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
  unfold sortS; rw [OptShuffleAux.shiftC_cost]
  have h1 := cost_netC_le (w := w) (s := s) key (network n).comparators
  have h2 := network_size_le n
  unfold ComparatorNetwork.size at h2
  calc Circuit.cost (netC s key (network n).comparators)
      ≤ (network n).comparators.length * (4 * s) := h1
    _ ≤ 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s) := Nat.mul_le_mul_right _ h2
    _ ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
      have : 705 * 10 ^ 61 * 4 ≤ 10 ^ 65 := by norm_num
      calc 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s)
          = (705 * 10 ^ 61 * 4) * (s * n * Nat.clog 2 n) := by ring
        _ ≤ 10 ^ 65 * (s * n * Nat.clog 2 n) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem netC_addr (s : ℕ) (key : Word w → ℕ) (n : ℕ) (hs : 0 < s) (cs : List (Comparator n)) :
    ∀ g ∈ netC s key cs, ∀ i, g.addr i < s * n := by
  intro g hg i
  simp only [netC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨c, _, rfl⟩, hg⟩ := hg
  simp only [compC, recSwapC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨j, _, rfl⟩, hg⟩ := hg
  unfold wordSwapC at hg
  split_ifs at hg with h
  · simp only [cswapC, opC, List.mem_singleton] at hg
    subst hg
    have hmem : ∀ a ∈ cellsJ s c.i c.j j.val, a < s * n := by
      intro a ha
      have hi := c.i.2; have hj := c.j.2; have hjs := j.2
      have e1 : s * c.i + j < s * n := by nlinarith
      have e2 : s * c.j + j < s * n := by nlinarith
      unfold cellsJ at ha
      split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega
    exact hmem _ (List.get_mem _ _)
  · simp at hg
theorem addr_sortS (s n d : ℕ) (key : Word w → ℕ) (hs : 0 < s) :
    ∀ g ∈ sortS s n d key, ∀ i, d ≤ g.addr i ∧ g.addr i < d + s * n := by
  intro g hg i
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  have := netC_addr s key n hs _ g' hg' i
  simp [OptShuffleAux.shiftGate]; omega
end PerfORAM
end
section
set_option autoImplicit false
namespace OblivRAMLib.CkPos
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
def PosAr {W : Type} (c : Circuit W) : Prop := ∀ g ∈ c, 1 ≤ g.k
variable {W : Type}
theorem length_le_cost : ∀ c : Circuit W, PosAr c → c.length ≤ c.cost
  | [], _ => by simp
  | g :: c, h => by
    have h1 := h g (by simp)
    have h2 := length_le_cost c (fun g' hg' => h g' (by simp [hg']))
    simp only [List.length_cons, Circuit.cost, List.map_cons, List.sum_cons] at h2 ⊢
    omega
theorem pos_append {c₁ c₂ : Circuit W} (h₁ : PosAr c₁) (h₂ : PosAr c₂) : PosAr (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem pos_nil : PosAr ([] : Circuit W) := fun g hg => by simp at hg
theorem pos_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, PosAr c) : PosAr (seqC cs) := by
  intro g hg
  simp only [seqC, List.mem_flatten] at hg
  obtain ⟨c, hc, hg⟩ := hg
  exact h c hc g hg
theorem pos_opC [Inhabited W] (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (hne : L ≠ []) :
    PosAr (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg
  simp only [gateOf]; exact List.length_pos_of_ne_nil hne
theorem pos_cellC [Inhabited W] (g : CG W) : PosAr (cellC g) := by
  unfold cellC; apply pos_opC
  intro h; have : g.t ∈ (g.t :: g.src).dedup := List.mem_dedup.2 (by simp)
  rw [h] at this; simp at this
theorem pos_passC [Inhabited W] (gs : List (CG W)) : PosAr (passC gs) := by
  unfold passC; apply pos_seqC; intro c hc
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hc; exact pos_cellC g
theorem pos_shiftC (d : ℕ) (c : Circuit W) (h : PosAr c) : PosAr (OptShuffleAux.shiftC c d) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
variable {w : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_netC (s : ℕ) (key : Word w → ℕ) {n : ℕ} (cs : List (Comparator n)) :
    PosAr (netC (w := w) s key cs) := by
  unfold netC; apply pos_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
  unfold compC recSwapC; apply pos_seqC; intro c' hc'
  simp only [List.mem_map] at hc'; obtain ⟨j, -, rfl⟩ := hc'
  unfold wordSwapC; split_ifs
  · unfold cswapC; apply pos_opC; unfold cellsJ; split_ifs <;> simp
  · exact pos_nil
end OblivRAMLib.CkPos
end
section
set_option autoImplicit false
namespace Headline.CircC
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
open OblivCircuit OptCompactLib
theorem mem_six {d x : ℕ} : x ∈ six d ↔ d ≤ x ∧ x < d + 6 := by
  simp only [six, List.mem_cons, List.mem_nil_iff, or_false]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).Deterministic
  | 0, _ => det_nil
  | 1, _ => det_nil
  | n + 2, d => det_append (det_bpC (n + 1) (d + 3)) (det_opC _ _ _)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).MaxArity 6
  | 0, _ => arity_nil 6
  | 1, _ => arity_nil 6
  | n + 2, d => arity_append (arity_bpC (n + 1) (d + 3)) (arity_opC _ _ _ (by simp [six]))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).cost ≤ 6 * n
  | 0, _ => le_of_eq rfl
  | 1, _ => by simp [bpC, cost_nil]
  | n + 2, d => by
    simp only [bpC]; rw [cost_append, cxC, cost_opC]
    have := cost_bpC (n + 1) (d + 3); simp [six]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_bpC : ∀ (n d : ℕ), ∀ g ∈ bpC (w := w) d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [bpC] at hg
  | 1, _ => fun g hg => by simp [bpC] at hg
  | n + 2, d => fun g hg i => by
    simp only [bpC, List.mem_append] at hg
    rcases hg with hg | hg
    · have := addr_bpC (n + 1) (d + 3) g hg i; omega
    · simp only [cxC, opC, List.mem_singleton] at hg; subst hg
      have := mem_six.1 (List.get_mem (six d) i)
      simp only [gateOf]; omega
theorem cpG_t (d2 n2 sc t m₁ src a : ℕ) : (cpG (w := w) d2 n2 sc t m₁ src a).t = src + a := by
  unfold cpG; split_ifs <;> rfl
theorem cpG_src (d2 n2 sc t m₁ m₂ src a : ℕ) (ha : a < 3 * (n2 + m₁ + m₂)) :
    ∀ x ∈ (cpG (w := w) d2 n2 sc t m₁ src a).src,
      (d2 ≤ x ∧ x < d2 + 3 * n2) ∨ (sc ≤ x ∧ x < sc + 3 * (m₁ + m₂)) := by
  intro x hx
  unfold cpG at hx
  split_ifs at hx with h1 h2 h3 <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx <;> omega
theorem cpG_len (d2 n2 sc t m₁ src a : ℕ) : (cpG (w := w) d2 n2 sc t m₁ src a).src.length ≤ 2 := by
  unfold cpG; split_ifs <;> simp
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : (cCc (w := w) d2 n2 sc t m₁ m₂ src).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _) (det_bpC _ _))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : (cCc (w := w) d2 n2 sc t m₁ m₂ src).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := cpG_len (w := w) d2 n2 sc t m₁ src a; omega)
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cCc (d2 n2 sc t m₁ m₂ src : ℕ) :
    (cCc (w := w) d2 n2 sc t m₁ m₂ src).cost ≤
      9 * (n2 + m₁ + m₂) + 10 ^ 65 * 3 * (n2 + m₁ + m₂) * Nat.clog 2 (n2 + m₁ + m₂) + 6 * (n2 + m₁ + m₂) := by
  rw [cCc, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * (n2 + m₁ + m₂))).map (cpG (w := w) d2 n2 sc t m₁ src))
    (B := 3) fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := cpG_len (w := w) d2 n2 sc t m₁ src a; omega
  simp only [List.length_map, List.length_range] at h1
  have h2 := PerfORAM.cost_sortS (w := w) 3 (n2 + m₁ + m₂) src (fun x => x.val)
  have h3 := cost_bpC (w := w) (n2 + m₁ + m₂) src
  unfold cpC; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_bpC : ∀ (n d : ℕ), CkPos.PosAr (bpC (w := w) d n)
  | 0, _ => CkPos.pos_nil
  | 1, _ => CkPos.pos_nil
  | n + 2, d => CkPos.pos_append (pos_bpC (n + 1) (d + 3)) (CkPos.pos_opC _ _ _ (by simp [six]))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : CkPos.PosAr (cCc (w := w) d2 n2 sc t m₁ m₂ src) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append
    (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _)) (pos_bpC _ _))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_cCc (d2 n2 sc t m₁ m₂ src : ℕ) :
    ∀ g ∈ cCc (w := w) d2 n2 sc t m₁ m₂ src, ∀ i,
      (src ≤ g.addr i ∧ g.addr i < src + 3 * (n2 + m₁ + m₂)) ∨ (d2 ≤ g.addr i ∧ g.addr i < d2 + 3 * n2) ∨
        (sc ≤ g.addr i ∧ g.addr i < sc + 3 * (m₁ + m₂)) := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · simp only [cpC, CExt.passC, seqC, List.mem_flatten, List.mem_map] at hg
    obtain ⟨_, ⟨cg, ⟨a, ha, rfl⟩, rfl⟩, hg⟩ := hg
    rw [List.mem_range] at ha
    simp only [CExt.cellC, opC, List.mem_singleton] at hg
    subst hg
    have hm : (List.dedup ((cpG d2 n2 sc t m₁ src a).t :: (cpG d2 n2 sc t m₁ src a).src)).get i ∈
        (cpG (w := w) d2 n2 sc t m₁ src a).t :: (cpG d2 n2 sc t m₁ src a).src :=
      List.mem_dedup.1 (List.get_mem _ i)
    simp only [gateOf]
    rcases List.mem_cons.1 hm with h | h
    · rw [h, cpG_t]; left; omega
    · right; exact cpG_src d2 n2 sc t m₁ m₂ src a ha _ h
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 (n2 + m₁ + m₂) src _ (by norm_num) g hg i
  · left; exact addr_bpC _ _ g hg i
end Headline.CircC
end
section
set_option autoImplicit false
namespace Headline.CircA1
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA
variable {w : ℕ}
open OblivCircuit OptCompactLib
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : (cA1c (w := w) A W d1 dr).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _)
    (det_append (det_bpC _ _) (CExt.det_passC _)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : CkPos.PosAr (cA1c (w := w) A W d1 dr) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))
    (CkPos.pos_append (pos_bpC _ _) (CkPos.pos_passC _)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : (cA1c (w := w) A W d1 dr).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [ldG])
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (arity_append
      (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num))
      (CExt.arity_passC _ fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [otG])))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) :
    (cA1c (w := w) A W d1 dr).cost ≤
      12 * A.length + 10 ^ 65 * 3 * A.length * Nat.clog 2 A.length + 6 * A.length + 15 * A.length := by
  rw [cA1c, cost_append, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * A.length)).map (ldG (w := w) A W dr))
    (B := 4) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [ldG]
  have h4 := CExt.cost_passC ((List.range (3 * A.length)).map (otG (w := w) W d1))
    (B := 5) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [otG]
  simp only [List.length_map, List.length_range] at h1 h4
  have h2 := PerfORAM.cost_sortS (w := w) 3 A.length W (fun x => x.val)
  have h3 := cost_bpC (w := w) A.length W
  unfold ldC otC; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_passC {gs : List (CExt.CG (OblivRAM.Word w))} {g : OblivCircuit.Gate (OblivRAM.Word w)}
    (hg : g ∈ CExt.passC gs) (i : Fin g.k) : ∃ cg ∈ gs, g.addr i ∈ cg.t :: cg.src := by
  simp only [CExt.passC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨cg, hcg, rfl⟩, hg⟩ := hg
  simp only [CExt.cellC, opC, List.mem_singleton] at hg
  subst hg
  exact ⟨cg, hcg, List.mem_dedup.1 (List.get_mem _ i)⟩
theorem addr_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) :
    ∀ g ∈ cA1c (w := w) A W d1 dr, ∀ i,
      (W ≤ g.addr i ∧ g.addr i < W + 3 * A.length) ∨ (d1 ≤ g.addr i ∧ g.addr i < d1 + 3 * A.length) ∨
        ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    simp only [ldG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    have hb : A.getD (a / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    rcases hm with h | h | h | h
    · left; omega
    · right; right; exact ⟨_, hb, by omega, by omega⟩
    · right; right; exact ⟨_, hb, by omega, by omega⟩
    · right; right; exact ⟨_, hb, by omega, by omega⟩
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 A.length W _ (by norm_num) g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_bpC _ _ g hg i
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    simp only [otG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with h | h | h | h | h
    · right; left; omega
    all_goals (left; omega)
end Headline.CircA1
end
section
set_option autoImplicit false
namespace PerfORAM
open OblivCircuit
variable {W : Type}
theorem prune_cost : ∀ c : Circuit W, Circuit.cost (prune c) = Circuit.cost c := by
  intro c
  induction c with
  | nil => rfl
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost, hg] at ih ⊢; exact ih
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; exact ih
theorem prune_length : ∀ c : Circuit W, (prune c).length ≤ Circuit.cost c := by
  intro c
  induction c with
  | nil => simp [prune]
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
theorem mem_prune {c : Circuit W} {g : Gate W} (h : g ∈ prune c) : g ∈ c := (List.mem_filter.mp h).1
end PerfORAM
end
section
set_option autoImplicit false
namespace Headline.CircB
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
open OblivCircuit OptCompactLib
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).Deterministic := CExt.det_passC _
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).MaxArity 8 :=
  CExt.arity_passC _ fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [gG]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).cost ≤ 12 * A.length := by
  have h1 := CExt.cost_passC ((List.range (3 * A.length)).map (gG (w := w) A W))
    (B := 4) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [gG]
  simp only [List.length_map, List.length_range] at h1
  unfold gC; omega
theorem addr_gC (A : List ℕ) (W : ℕ) : ∀ g ∈ gC (w := w) A W, ∀ i,
    (W ≤ g.addr i ∧ g.addr i < W + 3 * A.length) ∨ ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  obtain ⟨cg, hcg, hm⟩ := CircA1.addr_passC hg i
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
  rw [List.mem_range] at ha
  simp only [gG, List.mem_cons, List.mem_nil_iff, or_false] at hm
  have hb : A.getD (a / 3) 0 ∈ A := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  rcases hm with h | h | h | h
  · left; omega
  · right; exact ⟨_, hb, by omega, by omega⟩
  · right; exact ⟨_, hb, by omega, by omega⟩
  · right; exact ⟨_, hb, by omega, by omega⟩
theorem cmpK_props (hC : PerfORAM.CompactStmt) (S W Q : ℕ) :
    (cmpK (w := w) hC S W Q).Deterministic ∧ (cmpK (w := w) hC S W Q).MaxArity 8 ∧
      (cmpK (w := w) hC S W Q).cost ≤ 2 * (2 ^ 1000 * 3 * S) ∧ CkPos.PosAr (cmpK (w := w) hC S W Q) ∧
      ∀ g ∈ cmpK (w := w) hC S W Q, ∀ i, (W ≤ g.addr i ∧ g.addr i < W + 3 * S) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + 2 ^ 1000 * 3 * S) := by
  unfold cmpK
  split_ifs with h
  · obtain ⟨hd, ha, hc, hadr, -⟩ :=
      Classical.choose_spec (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2)
    refine ⟨fun g hg => hd g (PerfORAM.mem_prune hg), fun g hg => ha g (PerfORAM.mem_prune hg),
      by rw [PerfORAM.prune_cost]; exact hc, fun g hg => ?_, fun g hg => hadr g (PerfORAM.mem_prune hg)⟩
    have := (List.mem_filter.1 hg).2
    simp only [ne_eq, decide_eq_true_eq] at this
    omega
  · exact ⟨det_nil, arity_nil 8, by simp [cost_nil], CkPos.pos_nil, fun g hg => by simp at hg⟩
theorem cpA_length (W k : ℕ) : (cpA W k).length = k := by simp [cpA]
theorem pos_fillC (lo len : ℕ) : CkPos.PosAr (PerfORAM.Circ.fillC (W := OblivRAM.Word w) lo len (OblivRAM.Word.zero w)) := by
  intro g hg; simp only [PerfORAM.Circ.fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg
  simp [PerfORAM.Circ.setGate]
end Headline.CircB
end
section
set_option autoImplicit false
namespace Headline.Exch
open Equiv
variable {α : Type}
section exch
variable [DecidableEq α] (mark : α → Bool) (z : α) {S T : ℕ}
  (σc : (Fin S → Bool) → Perm (Fin S))
abbrev Gs (u : Fin T → α) := {ρ : Perm (Fin T) // ∀ i, mark (u i) = false → ρ i = i}
instance instNonemptyGs (u : Fin T → α) : Nonempty (Gs mark u) := ⟨⟨1, fun _ _ => rfl⟩⟩
end exch
end Headline.Exch
end
section
set_option autoImplicit false
namespace Headline.Shuf
open OblivCircuit PerfORAM PerfORAM.Circ Equiv
variable {w : ℕ}
theorem toReal_map {T β : Type} [Fintype T] [Nonempty T] (F : T → β) (y : β) :
    ((PMF.uniformOfFintype T).map F y).toReal = uprob (fun t => F t = y) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  unfold uprob
  simp only [ENNReal.toReal_natCast, div_eq_mul_inv]
  simp_rw [eq_comm (a := y)]
theorem map_eq_of_uprob {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (F : A → β) (G : B → β) (h : ∀ y, uprob (fun a => F a = y) = uprob (fun b => G b = y)) :
    (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype B).map G := by
  ext y
  have h1 := toReal_map F y
  have h2 := toReal_map G y
  rw [h y] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h1.trans h2.symm)
theorem plc_props (c0 : Circuit (Word w)) (m B S Q : ℕ) (hk : c0.MaxArity 8)
    (hm : c0.MaxSample (2 ^ w)) (hB : c0.cost ≤ B) :
    (plc c0 m B S Q).MaxArity 8 ∧ (plc c0 m B S Q).MaxSample (2 ^ w) ∧
      (plc c0 m B S Q).cost ≤ c0.cost + 2 * B ∧ OblivRAMLib.CkPos.PosAr (plc c0 m B S Q) ∧
      (∀ g ∈ plc c0 m B S Q, ∀ i, (S ≤ g.addr i ∧ g.addr i < S + m) ∨ (Q ≤ g.addr i ∧ g.addr i < Q + B)) ∧
      (plc c0 m B S Q).length ≤ c0.cost + 2 * B := by
  unfold plc
  split_ifs with h
  · set c1 := fillC Q B (Word.zero w) ++ (renP c0 m B S Q h ++ fillC Q B (Word.zero w))
    have hc1 : c1.cost = c0.cost + 2 * B := by
      simp only [c1, cost_append, fillC_cost, renP, renC_cost, cmpC_cost]; ring
    have hmem : ∀ g ∈ c1, (g ∈ fillC Q B (Word.zero w)) ∨ g ∈ renP c0 m B S Q h := by
      intro g hg
      simp only [c1, List.mem_append] at hg
      rcases hg with hg | hg | hg
      · exact Or.inl hg
      · exact Or.inr hg
      · exact Or.inl hg
    refine ⟨fun g hg => ?_, fun g hg => ?_, ?_, fun g hg => ?_, fun g hg i => ?_, ?_⟩
    · rcases hmem g (mem_prune hg) with hg | hg
      · exact (fillC_arity _ _ _ g hg).trans (by norm_num)
      · exact renC_arity (renC_arity hk _ _) _ _ g hg
    · rcases hmem g (mem_prune hg) with hg | hg
      · rw [fillC_det _ _ _ g hg]; exact Nat.one_le_two_pow
      · exact renC_sample (renC_sample hm _ _) _ _ g hg
    · rw [prune_cost, hc1]
    · have := (List.mem_filter.1 hg).2
      simp only [ne_eq, decide_eq_true_eq] at this
      omega
    · rcases hmem g (mem_prune hg) with hg | hg
      · right; exact fillC_addr _ _ _ g hg i
      · simp only [renP, renC, List.mem_map] at hg
        obtain ⟨g', hg', rfl⟩ := hg
        have := cmpC_addr_lt c0 m g' hg' i
        have e : (renGate g' (placeMap m B S Q) (placeMap_inj m B S Q h)).addr i =
            placeMap m B S Q (g'.addr i) := rfl
        rw [e]
        unfold placeMap
        split_ifs with h1 h2
        · left; omega
        · right; omega
        · exfalso; omega
    · rw [← hc1]; exact prune_length c1
  · refine ⟨fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [Circuit.cost],
      fun g hg => by simp at hg, fun g hg => by simp at hg, by simp⟩
end Headline.Shuf
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
theorem orp0_spec (hO : PerfORAM.ORPStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), orp0 hO n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * n * (Nat.clog 2 n + 1) ∧
      ∀ x : Fin n → Rec w 3, (PMF.uniformOfFintype c.Tape).map (fun t => OptShuffle.output c t x) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold orp0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hO w 3 n (by norm_num) h)
  refine ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => ?_⟩
  exact hp x y
theorem mul0_spec (hM : Shuf.MultiStmt) {k : ℕ} (ns : Fin k → ℕ) (h : ∑ i, ns i < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), mul0 hM ns = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ x : Fin (∑ i, ns i) → Rec w 3,
        (PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1)) =
        (PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map (fun π : Perm (Fin (∑ i, ns i)) => x ∘ π) := by
  refine ⟨_, by unfold mul0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hM w 3 k ns (by norm_num) h)
  exact ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => hp x y⟩
def zR : Rec w 3 := fun _ => OblivRAM.Word.zero w
theorem rd0_spec (hR : Shuf.RDStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), rd0 hR n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * 3 * n ∧
      ∀ x : Fin n → Rec w 3, (∀ i, mkR (x i) = false → x i = zR) →
        (PMF.uniformOfFintype (Exch.Gs mkR x × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ ω.1.1)) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold rd0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hR w 3 n (by norm_num) mkW h)
  exact ⟨ha, hs, hc, fun x hx => Shuf.map_eq_of_uprob _ _ fun y => hp zR x y hx⟩
section blocks
variable {k : ℕ} (ns : Fin k → ℕ) (bs : Fin k → ℕ)
theorem adrL_length : (adrL ns bs).length = ∑ i, ns i := by simp [adrL]
end blocks
section circ
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
variable {ns bs rz W Q tb tSp nT}
theorem adr_lt (j : Fin (∑ i, ns i)) :
    ∃ i, bs i ≤ adr ns bs j ∧ adr ns bs j + 3 ≤ bs i + 3 * ns i := by
  refine ⟨(finSigmaFinEquiv.symm j).1, ?_, ?_⟩
  · unfold adr; omega
  · unfold adr; have := (finSigmaFinEquiv.symm j).2.2; omega
end circ
end Headline.CircBS
namespace Headline.CircBS
open OblivCircuit OptCompactLib Headline.CircB
variable {w : ℕ}
def OkC (c : Circuit (OblivRAM.Word w)) : Prop :=
  c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ OblivRAMLib.CkPos.PosAr c
theorem okC_append {c₁ c₂ : Circuit (OblivRAM.Word w)} (h₁ : OkC c₁) (h₂ : OkC c₂) : OkC (c₁ ++ c₂) :=
  ⟨fun g hg => (List.mem_append.1 hg).elim (h₁.1 g) (h₂.1 g),
    fun g hg => (List.mem_append.1 hg).elim (h₁.2.1 g) (h₂.2.1 g),
    OblivRAMLib.CkPos.pos_append h₁.2.2 h₂.2.2⟩
theorem okC_det {c : Circuit (OblivRAM.Word w)} (hd : c.Deterministic) (ha : c.MaxArity 8)
    (hp : OblivRAMLib.CkPos.PosAr c) : OkC c :=
  ⟨ha, fun g hg => by rw [hd g hg]; exact Nat.one_le_two_pow, hp⟩
theorem okC_fill (lo len : ℕ) : OkC (PerfORAM.Circ.fillC (W := OblivRAM.Word w) lo len (OblivRAM.Word.zero w)) :=
  okC_det (PerfORAM.Circ.fillC_det _ _ _) (fun g hg => (PerfORAM.Circ.fillC_arity _ _ _ g hg).trans (by norm_num))
    (pos_fillC _ _)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem okC_gC (A : List ℕ) (W : ℕ) : OkC (gC (w := w) A W) :=
  okC_det (det_gC _ _) (arity_gC _ _) (OblivRAMLib.CkPos.pos_passC _)
theorem okC_zBlk {k : ℕ} (bs rz : Fin k → ℕ) : OkC (zBlk (w := w) bs rz) ∧
    (zBlk (w := w) bs rz).cost = ∑ i, rz i := by
  have : ∀ l : List (Fin k), OkC (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w) (bs i) (rz i)
      (OblivRAM.Word.zero w)) ∧ Circuit.cost (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w)
        (bs i) (rz i) (OblivRAM.Word.zero w)) = (l.map rz).sum := by
    intro l
    induction l with
    | nil => exact ⟨⟨fun g hg => by simp at hg, fun g hg => by simp at hg, fun g hg => by simp at hg⟩, rfl⟩
    | cons j l ih =>
      rw [List.flatMap_cons]
      refine ⟨okC_append (okC_fill _ _) ih.1, ?_⟩
      rw [PerfORAM.Circ.cost_append, PerfORAM.Circ.fillC_cost, ih.2]; simp
  refine ⟨(this _).1, ?_⟩
  unfold zBlk; rw [(this _).2, Fin.sum_univ_def]
section cost
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
def costS : ℕ := 3 * Bo ns + 12 * Sz ns + 3 * Bm ns + 3 * Bc ns + tSp + 12 * nT + 3 * Br nT + Bq ns nT +
  3 * Sz ns + ∑ i, rz i
theorem cBs_props (hS : Sz ns < 2 ^ w) (hnT : nT < 2 ^ w) :
    OkC (w := w) (cBs hO hM hC hR ns bs rz W Q tb tSp nT) ∧
      (cBs (w := w) hO hM hC hR ns bs rz W Q tb tSp nT).cost ≤ costS ns rz tSp nT := by
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) hS
  obtain ⟨cO, hcO, aO, sO, kO, -⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, aM, sM, kM, -⟩ := mul0_spec (w := w) hM ns hS
  obtain ⟨cR, hcR, aR, sR, kR, -⟩ := rd0_spec (w := w) hR nT hnT
  obtain ⟨pO1, pO2, pO3, pO4, -, -⟩ := Shuf.plc_props cO (3 * ns 0) (Bo ns) (bs 0) Q aO sO kO
  obtain ⟨pM1, pM2, pM3, pM4, -, -⟩ := Shuf.plc_props cM (3 * Sz ns) (Bm ns) W Q aM sM kM
  obtain ⟨pR1, pR2, pR3, pR4, -, -⟩ := Shuf.plc_props cR (3 * nT) (Br nT) tb Q aR sR kR
  obtain ⟨cd, ca, cc, cp, -⟩ := cmpK_props (w := w) hC (Sz ns) W Q
  obtain ⟨zok, zc⟩ := okC_zBlk (w := w) bs rz
  unfold cBs rest
  rw [hcO, hcM, hcR]
  refine ⟨?_, ?_⟩
  · exact okC_append ⟨pO1, pO2, pO4⟩ (okC_append (okC_gC _ _) (okC_append zok (okC_append ⟨pM1, pM2, pM4⟩
      (okC_append (okC_fill _ _) (okC_append (okC_det cd ca cp) (okC_append (okC_fill _ _)
      (okC_append (okC_gC _ _) (okC_append ⟨pR1, pR2, pR4⟩ (okC_append (okC_fill _ _)
      (okC_fill _ _))))))))))
  · simp only [PerfORAM.Circ.cost_append, PerfORAM.Circ.fillC_cost, zc]
    have h1 := cost_gC (w := w) (adrL ns bs) W
    rw [adrL_length] at h1
    have h3 := cost_gC (w := w) (cpA W (min nT (Sz ns))) tb
    rw [cpA_length] at h3
    have : min nT (Sz ns) ≤ nT := min_le_left _ _
    have cc' : (cmpK hC (Sz ns) W Q).cost ≤ 2 * Bc ns := cc
    have eO : cO.cost ≤ Bo ns := kO
    have eM : cM.cost ≤ Bm ns := kM
    have eR : cR.cost ≤ Br nT := kR
    have h1' : (gC (w := w) (adrL ns bs) W).cost ≤ 12 * Sz ns := h1
    unfold costS
    clear cc kO kM kR h1
    omega
end cost
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
section addr
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
theorem addr_cBs (hS : Sz ns < 2 ^ w) (hnT : nT < 2 ^ w) (hrz : ∀ i, 3 * ns i ≤ rz i) (hTs : 3 * nT ≤ tSp) :
    ∀ g ∈ cBs (w := w) hO hM hC hR ns bs rz W Q tb tSp nT, ∀ i,
      (∃ j, bs j ≤ g.addr i ∧ g.addr i < bs j + rz j) ∨ (W ≤ g.addr i ∧ g.addr i < W + 3 * Sz ns) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + Bq ns nT) ∨ (tb ≤ g.addr i ∧ g.addr i < tb + tSp) := by
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) hS
  obtain ⟨cO, hcO, aO, sO, kO, -⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, aM, sM, kM, -⟩ := mul0_spec (w := w) hM ns hS
  obtain ⟨cR, hcR, aR, sR, kR, -⟩ := rd0_spec (w := w) hR nT hnT
  have pO := (Shuf.plc_props cO (3 * ns 0) (Bo ns) (bs 0) Q aO sO kO).2.2.2.2.1
  have pM := (Shuf.plc_props cM (3 * Sz ns) (Bm ns) W Q aM sM kM).2.2.2.2.1
  have pR := (Shuf.plc_props cR (3 * nT) (Br nT) tb Q aR sR kR).2.2.2.2.1
  have hcA := (cmpK_props (w := w) hC (Sz ns) W Q).2.2.2.2
  have hB : Bo ns + Bm ns + Bc ns + Br nT = Bq ns nT := rfl
  have hc0 := hrz 0
  intro g hg i
  unfold cBs rest at hg
  rw [hcO, hcM, hcR] at hg
  simp only [List.mem_append] at hg
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg
  · rcases pO g hg i with h | h
    · left; exact ⟨0, h.1, by omega⟩
    · right; right; left; omega
  · rcases addr_gC (adrL ns bs) W g hg i with h | ⟨b, hb, h⟩
    · right; left; rw [adrL_length] at h; exact h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
      obtain ⟨i', h1, h2⟩ := adr_lt (ns := ns) (bs := bs) j
      have := hrz i'
      left; exact ⟨i', by omega, by omega⟩
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hg
    left; exact ⟨j, PerfORAM.Circ.fillC_addr _ _ _ g hj i⟩
  · rcases pM g hg i with h | h
    · right; left; exact h
    · right; right; left; omega
  · have := PerfORAM.Circ.fillC_addr _ _ _ g hg i; right; right; left; omega
  · rcases hcA g hg i with h | h
    · right; left; exact h
    · right; right; left; have : Bc ns = 2 ^ 1000 * 3 * Sz ns := rfl; omega
  · right; right; right; exact PerfORAM.Circ.fillC_addr _ _ _ g hg i
  · have hk : min nT (Sz ns) ≤ nT := min_le_left _ _
    have hk2 : min nT (Sz ns) ≤ Sz ns := min_le_right _ _
    rcases addr_gC (cpA W (min nT (Sz ns))) tb g hg i with h | ⟨b, hb, h⟩
    · rw [cpA_length] at h; right; right; right; omega
    · simp only [cpA, List.mem_map, List.mem_range] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      right; left; omega
  · rcases pR g hg i with h | h
    · right; right; right; omega
    · right; right; left; omega
  · right; right; left; exact PerfORAM.Circ.fillC_addr _ _ _ g hg i
  · right; left; exact PerfORAM.Circ.fillC_addr _ _ _ g hg i
end addr
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.PCorr
open OblivRAM OblivRAMLib Headline.Dict Headline.PExec
variable {w K NP : ℕ}
variable {σ : Type} (NP)
def AddrRun (p : List (LIns σ w)) (s : σ) (mL : Mem w) : Prop :=
  ∀ q ∈ (lexec p s mL).2.2, q.2.1 < NP
end Headline.PCorr
end
section
set_option autoImplicit false
namespace Headline.Ghost
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.DOpP Headline.GCall Headline.XLoop Headline.Seg Headline.Frame Headline.PCorr Headline.Access Headline.DView Headline.CCall
variable {w : ℕ}
theorem entU_ad (r : Regs w 1021) : entU r adR = r 1 := by
  simp (config := {decide := true}) only [entU, setPc, setMd, setPh, setDS, adR, cR,
    Function.update_apply, if_false]
  rfl
theorem getDS_entU (hw : 1 ≤ w) (r : Regs w 1021) :
    getDS (entU r) = { getDS r with key := (r 1).val } := by
  have hB : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  simp only [entU]
  rw [getDS_setPc, getDS_setMd]
  unfold setPh
  rw [getDS_upd _ _ _ (by decide), getDS_setDS']
  refine nrm_eq_of_bd hB hw _ ⟨(r 1).isLt, ?_, ?_⟩
  · have := (bd_getDS (Function.update (Function.update (Function.update r opR (r 0)) adR (r 1)) daR
      (r 2))).2.1
    rw [getDS_upd _ _ _ (by decide), getDS_upd _ _ _ (by decide), getDS_upd _ _ _ (by decide)] at this
    exact this
  · have := (bd_getDS (Function.update (Function.update (Function.update r opR (r 0)) adR (r 1)) daR
      (r 2))).2.2
    rw [getDS_upd _ _ _ (by decide), getDS_upd _ _ _ (by decide), getDS_upd _ _ _ (by decide)] at this
    exact this
section acc
theorem addrRun_of {σ : Type} {B NP : ℕ} {p : List (LIns σ w)} (h : AddrAll B p) (hB : B ≤ NP)
    (s : σ) (mL : Mem w) : AddrRun NP p s mL := fun q hq => lt_of_lt_of_le (h s mL q hq) hB
end acc
end Headline.Ghost
end
section
set_option autoImplicit false
namespace Headline.HSched
open Headline.Access Headline.Rebuild Headline.GRun
section counter
variable (P0 K : ℕ)
variable {P0}
theorem div_acc (_hP : 0 < P0) {c : ℕ} (h : due P0 (c + 1) = false) : (c + 1) / P0 = c / P0 := by
  rw [Nat.succ_div, if_neg]; · rfl
  intro hd
  simp only [due, decide_eq_false_iff_not, not_and] at h
  exact h (Nat.succ_pos c) (Nat.mod_eq_zero_of_dvd hd)
theorem cDs_eq (hP : 0 < P0) : ∀ c, cDs (due P0) c = c % P0
  | 0 => by simp [cDs]
  | c + 1 => by
    simp only [cDs]
    by_cases hd : due P0 (c + 1) = true
    · rw [if_pos hd]
      simp only [due, decide_eq_true_eq] at hd
      exact hd.2.symm
    · rw [if_neg hd, cDs_eq hP c]
      have hd' : due P0 (c + 1) = false := by simpa using hd
      have e := div_acc hP hd'
      have h1 := Nat.mod_add_div (c + 1) P0
      have h2 := Nat.mod_add_div c P0
      rw [e] at h1; omega
end counter
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.GKey
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.DOpP Headline.GCall Headline.XLoop Headline.Seg Headline.Frame Headline.PCorr Headline.Access Headline.DView Headline.CCall Headline.Ghost
variable {w : ℕ}
theorem kd_lvU (a : APar w) (r : Regs w 1021) : KD r (lvU a r) := by
  unfold lvU
  split_ifs
  · exact kd_setPh _ _
  · exact kd_setLv _ _
  · exact kd_trans (kd_setPh _ _) (kd_setLx _ _)
theorem entU_op (r : Regs w 1021) : entU r opR = r 0 := by
  simp (config := {decide := true}) only [entU, setPc, setMd, setPh, setDS, adR, opR, daR, cR,
    Function.update_apply, if_false]
  rfl
theorem entU_da (r : Regs w 1021) : entU r daR = r 2 := by
  simp (config := {decide := true}) only [entU, setPc, setMd, setPh, setDS, adR, opR, daR, cR,
    Function.update_apply, if_false]
  rfl
end Headline.GKey
end
section
set_option autoImplicit false
namespace Headline.Inst
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.Frame Headline.Access Headline.Rebuild Headline.GRun Headline.HSched
variable {w : ℕ}
namespace IPar
variable (I : IPar w)
theorem nEs_mem (due : ℕ → Bool) (nE : ℕ → ℕ) (Q : ℕ → Prop) (h0 : Q 0) (h : ∀ c, Q (nE c)) :
    ∀ c, Q (nEs due nE c)
  | 0 => h0
  | c + 1 => by
    simp only [nEs]
    split_ifs
    · exact h _
    · exact nEs_mem due nE Q h0 h c
theorem lev_disj {i j : ℕ} (h : i ≠ j) (x : ℕ) (hi : I.cOff i ≤ x ∧ x < I.cOff i + 990 + I.cSp i) :
    x < I.cOff j ∨ I.cOff j + 990 + I.cSp j ≤ x := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · have := I.cOff_mono h'; omega
  · have := I.cOff_mono h'; omega
theorem outC_of_lt {x : ℕ} (hx : x < I.zb + I.Z) : OutC I.toA x := fun j _ => by
  have := I.cOff_ge j
  exact ⟨Or.inl (by show x < I.cOff j + 990; omega), Or.inl (by show x < I.cOff j; omega)⟩
theorem hdis : I.toA.baseP + I.toA.SpP ≤ I.toA.sbP ∨ I.toA.sbP + 990 ≤ I.toA.baseP :=
  Or.inl (by show 0 + I.SpP ≤ I.SpP; omega)
theorem hlay : ∀ j < I.toA.L, ∀ x, ((I.toA.csb j ≤ x ∧ x < I.toA.csb j + 990) ∨
    (I.toA.cbase j ≤ x ∧ x < I.toA.cbase j + I.toA.cSp j)) →
    (x < I.toA.baseP ∨ I.toA.baseP + I.toA.SpP ≤ x) ∧ (x < I.toA.sbP ∨ I.toA.sbP + 960 ≤ x) := by
  intro j _ x hx
  have := I.cOff_ge j
  have e1 : I.toA.csb j = I.cOff j := rfl
  have e2 : I.toA.cbase j = I.cOff j + 990 := rfl
  have e3 : I.toA.baseP = 0 := rfl
  have e4 : I.toA.SpP = I.SpP := rfl
  have e5 : I.toA.sbP = I.SpP := rfl
  have e6 : I.zb = I.SpP + 990 := rfl
  rw [e1, e2] at hx; rw [e3, e4, e5]
  exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
theorem hdS : ∀ i < 990, OutC I.toA (I.toA.sbP + i) := fun i hi =>
  I.outC_of_lt (by show I.SpP + i < I.SpP + 990 + I.Z; omega)
theorem rlay (c : ℕ) (hK : 0 < I.K)
    (hg : ∀ cc ∈ [I.cA c, I.cB c, I.cC c], ∀ g ∈ cc, ∀ i, I.zb ≤ g.addr i) :
    PRun.RLay I.toA I.toR c := by
  have e6 : I.zb = I.SpP + 990 := rfl
  refine ⟨fun j _ => ⟨Or.inr (by show 0 + I.SpP ≤ I.zb + j; omega), Or.inr (by show I.SpP + 990 ≤ I.zb + j; omega)⟩,
    fun j _ => ⟨Or.inr (by show 0 + I.SpP ≤ I.zb + I.nX + j; omega),
      Or.inr (by show I.SpP + 990 ≤ I.zb + I.nX + j; omega)⟩, ?_, ?_, ?_, ?_⟩
  · intro g hgm i; have := hg _ (by simp; exact Or.inl rfl) g hgm i; unfold PRun.PS
    show ¬ ((0 ≤ _ ∧ _ < 0 + I.SpP) ∨ (I.SpP ≤ _ ∧ _ < I.SpP + 960)); omega
  · intro g hgm i; have := hg _ (by simp; exact Or.inr (Or.inl rfl)) g hgm i; unfold PRun.PS
    show ¬ ((0 ≤ _ ∧ _ < 0 + I.SpP) ∨ (I.SpP ≤ _ ∧ _ < I.SpP + 960)); omega
  · intro g hgm i; have := hg _ (by simp; exact Or.inr (Or.inr rfl)) g hgm i; unfold PRun.PS
    show ¬ ((0 ≤ _ ∧ _ < 0 + I.SpP) ∨ (I.SpP ≤ _ ∧ _ < I.SpP + 960)); omega
  · intro x hx
    exact I.hlay (I.toR.tj c) (by show tgt I.K _ < I.K; unfold tgt; omega) x hx
      |>.imp id id
theorem ahyp (c : ℕ) (hw : 990 < 2 ^ w) (hKw : I.K < 2 ^ w) (hcC : ∀ j < I.K, I.cCL j < 2 ^ w * 2 ^ w)
    (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : I.CP c < 2 ^ w * 2 ^ w) (hlv : 2 ^ I.lv ≤ 2 ^ w - 1)
    (hnE : ∀ c, I.nE c ≤ 2 ^ w - 1) (hlL : (I.toA.pL c).length < 2 ^ w)
    (hlI : (I.toA.pI c).length < 2 ^ w) : AHyp I.toA c :=
  ⟨hw, hKw, hcC, hc, hCP, hlL, hlI,
    fun s h => allSt_lookupP hlv (nEs_mem _ _ (fun n => n ≤ 2 ^ w - 1) (Nat.zero_le _) hnE c) s h,
    fun s h => allSt_insertP hlv s h⟩
theorem rhyp (c : ℕ) (hw : 990 < 2 ^ w) (hKw : I.K < 2 ^ w) (hK : 0 < I.K) (hnX : I.nX < 2 ^ w)
    (hCX : I.CX c < 2 ^ w * 2 ^ w) (hcCE : ∀ j < I.K, I.cCE j < 2 ^ w * 2 ^ w)
    (hcCB : ∀ j < I.K, I.cCB j < 2 ^ w * 2 ^ w) (hnB : 3 * I.nE c + 1 < 2 ^ w)
    (hCB : I.CB c < 2 ^ w * 2 ^ w) (hA : COk (I.cA c)) (hB : COk (I.cB c)) (hC : COk (I.cC c)) :
    RHyp I.toA I.toR c :=
  ⟨hw, hKw, hnX, hCX, hcCE, hcCB _ (tgt_lt hK _), hnB, hCB, hA, hB, hC⟩
end IPar
end Headline.Inst
end
section
set_option autoImplicit false
namespace Headline.CircAS
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA Headline.CircA1
variable {w : ℕ}
open OblivCircuit OptCompactLib
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).Deterministic
  | 0, _ => det_nil
  | 1, _ => det_nil
  | n + 2, d => det_append (det_opC _ _ _) (det_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).MaxArity 6
  | 0, _ => arity_nil 6
  | 1, _ => arity_nil 6
  | n + 2, d => arity_append (arity_opC _ _ _ (by simp [six])) (arity_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).cost ≤ 6 * n
  | 0, _ => le_of_eq rfl
  | 1, _ => by simp [fpC, cost_nil]
  | n + 2, d => by
    simp only [fpC]; rw [cost_append, fxC, cost_opC]
    have := cost_fpC Q T (n + 1) (d + 3); simp [six]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_fpC (Q T : ℕ) : ∀ (n d : ℕ), CkPos.PosAr (fpC (w := w) Q T d n)
  | 0, _ => CkPos.pos_nil
  | 1, _ => CkPos.pos_nil
  | n + 2, d => CkPos.pos_append (CkPos.pos_opC _ _ _ (by simp [six])) (pos_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_fpC (Q T : ℕ) : ∀ (n d : ℕ), ∀ g ∈ fpC (w := w) Q T d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [fpC] at hg
  | 1, _ => fun g hg => by simp [fpC] at hg
  | n + 2, d => fun g hg i => by
    simp only [fpC, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [fxC, opC, List.mem_singleton] at hg; subst hg
      have := mem_six.1 (List.get_mem (six d) i)
      simp only [gateOf]; omega
    · have := addr_fpC Q T (n + 1) (d + 3) g hg i; omega
theorem mem_three {d x : ℕ} : x ∈ three d ↔ d ≤ x ∧ x < d + 3 := by
  simp only [three, List.mem_cons, List.mem_nil_iff, or_false]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).Deterministic
  | 0, _ => det_nil
  | n + 1, d => det_append (det_opC _ _ _) (det_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).MaxArity 3
  | 0, _ => arity_nil 3
  | n + 1, d => arity_append (arity_opC _ _ _ (by simp [three])) (arity_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).cost ≤ 3 * n
  | 0, _ => le_of_eq rfl
  | n + 1, d => by
    simp only [mpC]; rw [cost_append, mrC, cost_opC]
    have := cost_mpC f n (d + 3); simp [three]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), CkPos.PosAr (mpC f d n)
  | 0, _ => CkPos.pos_nil
  | n + 1, d => CkPos.pos_append (CkPos.pos_opC _ _ _ (by simp [three])) (pos_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), ∀ g ∈ mpC f d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [mpC] at hg
  | n + 1, d => fun g hg i => by
    simp only [mpC, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [mrC, opC, List.mem_singleton] at hg; subst hg
      have := mem_three.1 (List.get_mem (three d) i)
      simp only [gateOf]; omega
    · have := addr_mpC f n (d + 3) g hg i; omega
theorem glG_t (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) : (glG (w := w) A d T a).t = d + a := by
  unfold glG; split_ifs <;> rfl
theorem glG_len (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) : (glG (w := w) A d T a).src.length ≤ 3 := by
  unfold glG; split_ifs <;> simp
theorem glG_src (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) :
    ∀ x ∈ (glG (w := w) A d T a).src, ∃ b ∈ A, b ≤ x ∧ x < b + 3 := by
  intro x hx
  unfold glG at hx
  split_ifs at hx with h1
  · have hb : A.getD (a / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    exact ⟨_, hb, by omega, by omega⟩
  · simp at hx
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _) (det_append (det_bpC _ _)
    (det_append (det_fpC _ _ _ _) (det_append (det_mpC _ _ _) (PerfORAM.det_sortS _ _ _ _)))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := glG_len (w := w) A d2 T a; omega)
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (arity_append
      (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num))
      (arity_append (fun g hg => (arity_fpC _ _ _ _ g hg).trans (by norm_num))
        (arity_append (fun g hg => (arity_mpC _ _ _ g hg).trans (by norm_num))
          (PerfORAM.arity_sortS _ _ _ _)))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    CkPos.PosAr (cA2s A nL d2 n2 Q T kp stamp) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))
    (CkPos.pos_append (pos_bpC _ _) (CkPos.pos_append (pos_fpC _ _ _ _) (CkPos.pos_append (pos_mpC _ _ _)
      (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).cost ≤
      27 * (A.length + n2) + 2 * (10 ^ 65 * 3 * (A.length + n2) * Nat.clog 2 (A.length + n2)) := by
  rw [cA2s, cost_append, cost_append, cost_append, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * (A.length + n2))).map (glG (w := w) A d2 T))
    (B := 4) fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := glG_len (w := w) A d2 T a; omega
  simp only [List.length_map, List.length_range] at h1
  have h2 := PerfORAM.cost_sortS (w := w) 3 (A.length + n2) d2 (fun x => x.val)
  have h3 := cost_bpC (w := w) (A.length + n2) d2
  have h4 := cost_fpC (w := w) Q T (A.length + n2) d2
  have h5 := cost_mpC (w := w) (fmP Q T nL kp stamp) (A.length + n2) d2
  unfold glC; omega
theorem addr_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    ∀ g ∈ cA2s A nL d2 n2 Q T kp stamp, ∀ i,
      (d2 ≤ g.addr i ∧ g.addr i < d2 + 3 * (A.length + n2)) ∨ ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    rcases List.mem_cons.1 hm with h | h
    · left; rw [h, glG_t]; omega
    · right; exact glG_src A d2 T a _ h
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 _ d2 _ (by norm_num) g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_bpC _ _ g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_fpC _ _ _ _ g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_mpC _ _ _ g hg i
  · left; exact PerfORAM.addr_sortS 3 _ d2 _ (by norm_num) g hg i
end Headline.CircAS
end
section
set_option autoImplicit false
namespace Headline.RInst
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr Headline.Access Headline.Rebuild Headline.GRun Headline.HSched Headline.Inst
variable {w : ℕ}
theorem vAdL_bound : ∀ (n i c : ℕ), ∀ b ∈ CircA1.vAdL n i c, b + 3 ≤ lA (i + n)
  | 0, i, c, b, hb => by simp [CircA1.vAdL] at hb
  | n + 1, i, c, b, hb => by
    simp only [CircA1.vAdL, List.mem_append] at hb
    rcases hb with hb | hb
    · split_ifs at hb
      · simp only [List.mem_map, List.mem_range] at hb
        obtain ⟨j, hj, rfl⟩ := hb
        have h1 := lA_succ i
        have h2 := lA_mono (show i + 1 ≤ i + (n + 1) by omega)
        rw [sA_eq] at h1
        omega
      · simp at hb
    · have := vAdL_bound n (i + 1) (c / 2) b hb
      rw [show i + 1 + n = i + (n + 1) by omega] at this
      exact this
theorem vA_bound (p : RPar w) (lv xB : ℕ) (cD nEo : ℕ → ℕ) (c : ℕ) (h : lA lv ≤ xB) :
    ∀ b ∈ CircA1.vA p lv xB cD nEo c, p.xout ≤ b ∧ b + 3 ≤ p.xout + xB + 3 * nEo c := by
  intro b hb
  simp only [CircA1.vA, CircA1.vAd, List.mem_map, List.mem_append, List.mem_range] at hb
  obtain ⟨v, hv, rfl⟩ := hb
  rcases hv with hv | ⟨j, hj, rfl⟩
  · have := vAdL_bound lv 0 (cD c) v hv
    rw [Nat.zero_add] at this
    omega
  · omega
section mk
variable (I : IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ)
variable (hC : AccC)
theorem lA_bB : lA I.lv ≤ I.bB := lA_mono (Nat.le_succ _)
theorem vAI_bound (c : ℕ) : ∀ b ∈ vAI I nT n2 m₁ m₂ c, I.zb ≤ b ∧ b + 3 ≤ I.zb + I.bB + 3 * (n2 + m₁ + m₂) := by
  intro b hb
  have h := vA_bound _ I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c (lA_bB I) b hb
  have := nEo_le I n2 m₁ m₂ c
  exact ⟨h.1, by have := h.2; change b + 3 ≤ I.zb + I.bB + 3 * nEo I n2 m₁ m₂ c at this; omega⟩
theorem cOff_eq : ∀ i, (mkI I nT n2 m₁ m₂ hC).cOff i = (mkZ I nT n2 m₁ m₂).cOff i
  | 0 => rfl
  | i + 1 => by simp only [IPar.cOff]; rw [cOff_eq i]; rfl
theorem cbase_eq : (mkI I nT n2 m₁ m₂ hC).toA.cbase = (mkZ I nT n2 m₁ m₂).toA.cbase := by
  funext i; show (mkI I nT n2 m₁ m₂ hC).cOff i + 990 = (mkZ I nT n2 m₁ m₂).cOff i + 990
  rw [cOff_eq]
theorem cB_eq (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cB c =
    CircBS.cBs hC.orp hC.multi hC.cmp hC.rd
      (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (CircBS.blk (aD1 I n2 m₁ m₂) (mkI I nT n2 m₁ m₂ hC).toA.cbase
        (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (aWb I n2 m₁ m₂) (aQb I nT n2 m₁ m₂)
      ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c))
      ((mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) (nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) := by
  rw [cbase_eq]; rfl
theorem cC_eq (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cC c =
    CircC.cCc (aD2 I n2 m₁ m₂) n2 ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c) +
      3 * nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) ((mkI I nT n2 m₁ m₂ hC).toR.tj c) m₁ m₂
      (mkI I nT n2 m₁ m₂ hC).toR.src := by
  rw [cbase_eq]; rfl
variable {I nT n2 m₁ m₂}
theorem cA_addr (c : ℕ) : ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cA c, ∀ i, I.zb ≤ g.addr i := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · rcases CircAS.addr_cA2s _ _ _ _ _ _ _ _ g hg i with h1 | ⟨b, hb, h1⟩
    · unfold aD2 at h1; omega
    · have := (vAI_bound I nT n2 m₁ m₂ c b hb).1; omega
  · rcases CircA1.addr_cA1c _ _ _ _ g hg i with h1 | h1 | ⟨b, hb, h1⟩
    · unfold aW1 aD2 at h1; omega
    · unfold aD1 aW1 aD2 at h1; omega
    · have := vAI_bound I nT n2 m₁ m₂ c b hb; omega
theorem cB_addr (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cB c, ∀ i, aD1 I n2 m₁ m₂ ≤ g.addr i := by
  rw [cB_eq]
  intro g hg i
  have hL := bsl hC h c
  have hcb : ∀ i, aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) ≤ (mkI I nT n2 m₁ m₂ hC).toA.cbase i :=
    cbase_ge I nT n2 m₁ m₂ hC
  have hW : aWb I n2 m₁ m₂ = aD1 I n2 m₁ m₂ + 3 * nV I (n2 + m₁ + m₂) := rfl
  have hQ : aQb I nT n2 m₁ m₂ = aWb I n2 m₁ m₂ + 3 * nBA I nT (n2 + m₁ + m₂) := rfl
  rcases CircBS.addr_cBs _ _ _ _ _ _ _ _ _ _ _ _ hL.hS hL.hnT hL.hrz hL.hTs g hg i with ⟨j, h1, -⟩ | h1 | h1 | h1
  · revert h1
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [CircBS.blk_zero]; intro h1; exact h1
    · simp only [CircBS.blk_succ]; intro h1
      have hle : aD1 I n2 m₁ m₂ ≤ aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) := by omega
      exact hle.trans ((hcb _).trans h1)
  · omega
  · omega
  · have := hcb ((mkI I nT n2 m₁ m₂ hC).toR.tj c); omega
theorem cC_addr (c : ℕ) : ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cC c, ∀ i, I.zb ≤ g.addr i := by
  rw [cC_eq]
  intro g hg i
  have hq := cbase_ge I nT n2 m₁ m₂ hC ((mkI I nT n2 m₁ m₂ hC).toR.tj c)
  have e : (mkI I nT n2 m₁ m₂ hC).toR.src = I.zb + I.nX := rfl
  rw [e] at hg
  rcases CircC.addr_cCc _ _ _ _ _ _ _ g hg i with h1 | h1 | h1
  · omega
  · unfold aD2 at h1; omega
  · unfold aQb aWb aD1 aW1 aD2 at hq; omega
theorem cok_ofK {cc : PerfORAM.EmbedR.Circ w} (hk : CircBS.OkC cc) (hw : 18 < 2 ^ w)
    (hc : cc.cost < 2 ^ w * 2 ^ w) : COk cc :=
  ⟨lt_of_le_of_lt (CkPos.length_le_cost _ hk.2.2) hc, fun g hg => (hk.1 g hg).trans (by norm_num),
    hk.2.1, fun g hg => by have := hk.1 g hg; omega⟩
theorem cok_of {cc : PerfORAM.EmbedR.Circ w} (hd : cc.Deterministic) (ha : cc.MaxArity 8)
    (hp : CkPos.PosAr cc) (hw : 18 < 2 ^ w) (hc : cc.cost < 2 ^ w * 2 ^ w) : COk cc :=
  ⟨lt_of_le_of_lt (CkPos.length_le_cost _ hp) hc, fun g hg => (ha g hg).trans (by norm_num),
    fun g hg => by rw [hd g hg]; exact Nat.one_le_two_pow, fun g hg => by have := ha g hg; omega⟩
theorem sortCost_mono {a b : ℕ} (h : a ≤ b) :
    12 * a + 10 ^ 65 * 3 * a * Nat.clog 2 a ≤ 12 * b + 10 ^ 65 * 3 * b * Nat.clog 2 b := by
  have h1 := Nat.clog_mono_right 2 h
  have h2 : 10 ^ 65 * 3 * a * Nat.clog 2 a ≤ 10 ^ 65 * 3 * b * Nat.clog 2 b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h1
  omega
variable (I nT n2 m₁ m₂) in
def fA : ℕ :=
  (27 * (nV I (n2 + m₁ + m₂) + n2) +
    2 * (10 ^ 65 * 3 * (nV I (n2 + m₁ + m₂) + n2) * Nat.clog 2 (nV I (n2 + m₁ + m₂) + n2))) +
    (12 * nV I (n2 + m₁ + m₂) + 10 ^ 65 * 3 * nV I (n2 + m₁ + m₂) * Nat.clog 2 (nV I (n2 + m₁ + m₂)) +
      21 * nV I (n2 + m₁ + m₂))
variable (I nT n2 m₁ m₂) in
def fB : ℕ := 4 * qS I nT (n2 + m₁ + m₂) + 15 * nBA I nT (n2 + m₁ + m₂) + 2 * ∑ i ∈ Finset.range I.K, I.cSp i +
  12 * ∑ i ∈ Finset.range I.K, nT i + 3 * nV I (n2 + m₁ + m₂)
variable (I nT n2 m₁ m₂) in
def fC : ℕ := 9 * (n2 + m₁ + m₂) + 10 ^ 65 * 3 * (n2 + m₁ + m₂) * Nat.clog 2 (n2 + m₁ + m₂) + 6 * (n2 + m₁ + m₂)
variable (I nT n2 m₁ m₂) in
theorem cA_props (c : ℕ) : ((mkI I nT n2 m₁ m₂ hC).toR.cA c).Deterministic ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cA c).MaxArity 8 ∧ CkPos.PosAr ((mkI I nT n2 m₁ m₂ hC).toR.cA c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cA c).cost ≤ fA I n2 m₁ m₂ := by
  refine ⟨OptCompactLib.det_append (CircAS.det_cA2s _ _ _ _ _ _ _ _) (CircA1.det_cA1c _ _ _ _),
    OptCompactLib.arity_append (CircAS.arity_cA2s _ _ _ _ _ _ _ _) (CircA1.arity_cA1c _ _ _ _),
    CkPos.pos_append (CircAS.pos_cA2s _ _ _ _ _ _ _ _) (CircA1.pos_cA1c _ _ _ _), ?_⟩
  show OblivCircuit.Circuit.cost (_ ++ _) ≤ _
  rw [OptCompactLib.cost_append]
  have h1 := CircAS.cost_cA2s (w := w) (vAI I nT n2 m₁ m₂ c) (CircA1.vAdL I.lv 0 (cD I c)).length (aD2 I n2 m₁ m₂) n2
    (qQ I n2 m₁ m₂) (tT I) (kpS (mkZ I nT n2 m₁ m₂).toR c) stampE
  have h2 := CircA1.cost_cA1c (w := w) (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂)
    (drpS (mkZ I nT n2 m₁ m₂).toR c)
  have hn := n1_le I nT n2 m₁ m₂ c
  unfold n1 at hn
  have hle : (vAI I nT n2 m₁ m₂ c).length + n2 ≤ nV I (n2 + m₁ + m₂) + n2 := by omega
  have h3 : 10 ^ 65 * 3 * ((vAI I nT n2 m₁ m₂ c).length + n2) * Nat.clog 2 ((vAI I nT n2 m₁ m₂ c).length + n2) ≤
      10 ^ 65 * 3 * (nV I (n2 + m₁ + m₂) + n2) * Nat.clog 2 (nV I (n2 + m₁ + m₂) + n2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) (Nat.clog_mono_right 2 hle)
  have h4 := sortCost_mono (show (vAI I nT n2 m₁ m₂ c).length ≤ nV I (n2 + m₁ + m₂) by omega)
  unfold fA; omega
variable (I nT n2 m₁ m₂) in
theorem cB_props (h : RHy I nT n2 m₁ m₂) (c : ℕ) : CircBS.OkC ((mkI I nT n2 m₁ m₂ hC).toR.cB c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cB c).cost ≤ fB I nT n2 m₁ m₂ := by
  rw [cB_eq]
  have hL := bsl hC h c
  obtain ⟨hok, hc⟩ := CircBS.cBs_props hC.orp hC.multi hC.cmp hC.rd _ _ _ _ _ _ _ _ hL.hS hL.hnT
  refine ⟨hok, hc.trans ?_⟩
  have ht := tj_lt hC h c
  have h1 : (mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c) ≤ ∑ i ∈ Finset.range I.K, I.cSp i :=
    Finset.single_le_sum (f := I.cSp) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ht)
  have h2 : nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c) ≤ ∑ i ∈ Finset.range I.K, nT i :=
    Finset.single_le_sum (f := nT) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ht)
  have hz := sz_le hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c
  have hq := bq_le hC h c
  have hr : ∑ i, CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (xsI I nT n2 m₁ m₂ hC c) i ≤
      3 * nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range I.K, I.cSp i := by
    rw [CircBS.sum_blk]; have := xs_sum hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) I.cSp c; omega
  unfold CircBS.costS fB
  unfold CircBS.Bq at hq ⊢
  simp only [xsI] at hr hz hq ⊢
  omega
variable (I nT n2 m₁ m₂) in
theorem cC_props (c : ℕ) : ((mkI I nT n2 m₁ m₂ hC).toR.cC c).Deterministic ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cC c).MaxArity 8 ∧ CkPos.PosAr ((mkI I nT n2 m₁ m₂ hC).toR.cC c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cC c).cost ≤ fC n2 m₁ m₂ := by
  rw [cC_eq]
  exact ⟨CircC.det_cCc _ _ _ _ _ _ _, CircC.arity_cCc _ _ _ _ _ _ _, CircC.pos_cCc _ _ _ _ _ _ _,
    CircC.cost_cCc _ _ _ _ _ _ _⟩
theorem cok_all (h : RHy I nT n2 m₁ m₂) (hw : 18 < 2 ^ w) (hA : fA I n2 m₁ m₂ < 2 ^ w * 2 ^ w)
    (hB : fB I nT n2 m₁ m₂ < 2 ^ w * 2 ^ w) (hCc : fC n2 m₁ m₂ < 2 ^ w * 2 ^ w) (c : ℕ) :
    COk ((mkI I nT n2 m₁ m₂ hC).cA c) ∧ COk ((mkI I nT n2 m₁ m₂ hC).cB c) ∧
      COk ((mkI I nT n2 m₁ m₂ hC).cC c) := by
  show COk ((mkI I nT n2 m₁ m₂ hC).toR.cA c) ∧ COk ((mkI I nT n2 m₁ m₂ hC).toR.cB c) ∧
    COk ((mkI I nT n2 m₁ m₂ hC).toR.cC c)
  obtain ⟨a1, a2, a3, a4⟩ := cA_props I nT n2 m₁ m₂ hC c
  obtain ⟨b1, b4⟩ := cB_props I nT n2 m₁ m₂ hC h c
  obtain ⟨c1, c2, c3, c4⟩ := cC_props I nT n2 m₁ m₂ hC c
  exact ⟨cok_of a1 a2 a3 hw (by omega), cok_ofK b1 hw (by omega), cok_of c1 c2 c3 hw (by omega)⟩
end mk
end Headline.RInst
end
section
set_option autoImplicit false
namespace Headline.HInst
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (CP CX CB cCL cCE cCB : ℕ → ℕ)
include h in
theorem K_le_N : 8 * KK N lam ≤ 2 ^ w := by
  have h1 := two_mul_le_pow (LL N - 1)
  have h2 := N_gt h; have h3 := L_ge h; have := h.hNw
  have : KK N lam ≤ LL N := by unfold KK; omega
  omega
end inst
end Headline.HInst
end
section
set_option autoImplicit false
namespace Headline.HBud
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.Rebuild Headline.GRun Headline.HSched
section len
variable {w : ℕ}
theorem length_probes (base len : ℕ) : ∀ b, (probes (w := w) base len b).length = b
  | 0 => rfl
  | b + 1 => by simp [probes, length_probes base len b]
theorem length_srch (base len nb : ℕ) : (srch (w := w) base len nb).length = nb + 4 := by
  simp [srch, fetch, length_probes]
theorem length_lookL : ∀ (n i c : ℕ), (lookL (w := w) n i c).length = lkc n i + n
  | 0, _, _ => rfl
  | n + 1, i, c => by
    simp only [lookL, List.length_append, length_srch, length_lookL n (i + 1) (c / 2), lkc]; ring
theorem length_lookupP (lv c bB nB nbB : ℕ) :
    (lookupP (w := w) lv c bB nB nbB).length = lkc lv 0 + lv + nbB + 5 := by
  simp only [lookupP, List.length_cons, List.length_append, length_lookL, length_srch]; ring
theorem length_mSteps (a la b lb d : ℕ) : ∀ t, (mSteps (w := w) a la b lb d t).length = 7 * t
  | 0 => rfl
  | t + 1 => by simp only [mSteps, List.length_append, length_mSteps a la b lb d t, mStep]; simp; ring
theorem length_mergeP (a la b lb d : ℕ) : (mergeP (w := w) a la b lb d).length = 7 + 7 * (la + lb) := by
  simp only [mergeP, List.length_append, length_mSteps, mInit]; simp
theorem length_insP : ∀ (n i c : ℕ), (insP (w := w) n i c).length + 14 * 2 ^ i ≤ 7 * n + 14 * 2 ^ (i + n)
  | 0, i, c => by simp [insP]
  | n + 1, i, c => by
    have ih := length_insP n (i + 1) (c / 2)
    have e : 2 ^ (i + 1 + n) = 2 ^ (i + (n + 1)) := by ring_nf
    have hp : 2 ^ i ≤ 2 ^ (i + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (i + (n + 1)) = 2 * 2 ^ (i + n) := by rw [← Nat.add_assoc, pow_succ]; ring
    have e3 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    simp only [insP]
    split_ifs
    · rw [List.length_append, length_mergeP]; rw [e] at ih; omega
    · rw [copyP, length_mergeP]; omega
theorem length_insertP (lv c : ℕ) : (insertP (w := w) lv c).length ≤ 3 + 7 * lv + 14 * 2 ^ lv := by
  have := length_insP (w := w) lv 0 c
  simp only [insertP, List.length_append, Nat.zero_add] at *
  simp; omega
end len
section bud
variable (w N lam : ℕ)
theorem budP_lt (c : ℕ) : budP w N lam c < 2 ^ w * 2 ^ w := by
  have : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  exact lt_of_le_of_lt (min_le_left _ _) (by omega)
theorem cCB_le (i : ℕ) (hl : 1 ≤ ell lam) :
    cCBv N lam i ≤ 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) + 1 := by
  unfold cCBv
  have h1 : (1 : ℝ) ≤ (ell lam : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (ell lam : ℝ) := by exact_mod_cast hl
    nlinarith
  have h2 : (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2 ≤ (Nat.clog 2 (nTv N lam i) : ℝ) :=
    div_le_self (Nat.cast_nonneg _) h1
  have h3 : (2 ^ 1140 * (nTv N lam i : ℝ) * (1 + (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2)) ≤
      ((2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 := Nat.ceil_le.2 h3
  omega
end bud
section num
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem w_big : 2 ^ 1200 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by have := w_ge h; omega)
omit h in
theorem clog_le_w {n : ℕ} (hn : n ≤ 2 ^ w) : Nat.clog 2 n ≤ w := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]; exact hn
omit h in
theorem nT_leN (i : ℕ) : nTv N lam i ≤ N := min_le_right _ _
theorem ell_pos : 1 ≤ ell lam := by
  unfold ell
  have := h.hlam
  have : Nat.log 2 (2 ^ 16) ≤ Nat.log 2 lam := Nat.log_mono_right this
  rw [Nat.log_pow (by norm_num)] at this; omega
theorem w_small : 2 ^ 1200 * (w + 2) ≤ 2 ^ w := by
  have hw := w_ge h
  have h1 : w + 2 ≤ 2 ^ (w - 1200) := by
    have h2 : 2 * (w - 1200) ≤ 2 ^ (w - 1200) := two_mul_le_pow _
    omega
  have e : 2 ^ w = 2 ^ 1200 * 2 ^ (w - 1200) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [e]; exact Nat.mul_le_mul_left _ h1
theorem cCB_lt (i : ℕ) : cCBv N lam i < 2 ^ w * 2 ^ w := by
  have h1 := cCB_le N lam i (ell_pos h)
  have hn := nT_leN (N := N) (lam := lam) i
  have hN := h.hNw
  have hc : Nat.clog 2 (nTv N lam i) ≤ w := clog_le_w (by omega)
  have hs := w_small h
  have : 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) + 1 < 2 ^ w * 2 ^ w := by
    have e : 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) =
        nTv N lam i * (2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i))) := by ring
    have h2 : 2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i)) ≤ 2 ^ 1200 * (w + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by omega)
    have h3 : nTv N lam i * (2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i))) ≤ (2 ^ w / 32) * 2 ^ w :=
      Nat.mul_le_mul (by omega) (h2.trans hs)
    have h4 : (2 ^ w / 32) * 2 ^ w + 1 < 2 ^ w * 2 ^ w := by
      have hp : 2 ^ 1200 ≤ 2 ^ w := w_big h
      generalize 2 ^ w = X at hp ⊢
      have h5 : 32 ≤ X := le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 5 ≤ 1200 by norm_num)) hp
      have : X / 32 + 1 ≤ X := by omega
      have h6 := Nat.mul_le_mul_right X this
      rw [Nat.add_mul, Nat.one_mul] at h6
      omega
    omega
  omega
theorem cCL_lt (i : ℕ) : cCLv i < 2 ^ w * 2 ^ w := by
  have := w_big h
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  unfold cCLv
  have : 2 ^ 1140 ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have : 2 ≤ 2 ^ w := Nat.le_self_pow (by have := w_ge h; omega) 2
  generalize 2 ^ 1140 = a at *
  generalize 2 ^ 1200 = b at *
  generalize 2 ^ w = X at *
  nlinarith
end num
section circ
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem sortC_le {n : ℕ} (hn : n ≤ 2 ^ w) :
    45 * n + 10 ^ 65 * 3 * n * Nat.clog 2 n ≤ n * 2 ^ w := by
  have hc := clog_le_w (w := w) hn
  have hs := w_small h
  have h1 : 10 ^ 65 * 3 ≤ 2 ^ 1200 := by
    calc 10 ^ 65 * 3 ≤ 2 ^ 220 := by norm_num
      _ ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h45 : 45 ≤ 2 ^ 1200 := le_trans (by norm_num) h1
  generalize 2 ^ 1200 = B at *
  generalize 2 ^ w = X at *
  generalize Nat.clog 2 n = k at *
  have : 10 ^ 65 * 3 * n * k ≤ B * n * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have : B * n * k ≤ B * n * w := Nat.mul_le_mul_left _ hc
  have : 45 * n ≤ B * n := Nat.mul_le_mul_right _ h45
  have e : n * (B * (w + 2)) = B * n * w + 2 * (B * n) := by ring
  have : 45 * n + B * n * k ≤ n * (B * (w + 2)) := by omega
  have : n * (B * (w + 2)) ≤ n * X := Nat.mul_le_mul_left _ hs
  omega
end circ
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h
theorem nV_le : nV (bI hX hC h) (EE N lam) ≤ 2 * 2 ^ (LL N - 1) := by
  have h1 := pl0_lt h; have h2 := E_small h
  show 2 ^ (l0 lam + 1) + EE N lam ≤ _
  rw [pow_succ]; omega
theorem nBA_le : nBA (bI hX hC h) (nTv N lam) (EE N lam) ≤ 5 * N := by
  have h1 := nV_le hX hC h; have h2 := sum_nT h; have h3 := N_gt h
  show nV (bI hX hC h) (EE N lam) + ∑ i ∈ Finset.range (KK N lam), nTv N lam i ≤ _
  omega
theorem n2_le : n2v N lam + mS lam + mS lam ≤ 2 ^ (LL N - 1) := by
  have := E_small h; unfold EE at this; omega
theorem fA_lt : fA (bI hX hC h) (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h1 := nV_le hX hC h; have h2 := n2_le h; have h3 := N_gt h; have h4 := h.hNw
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 ^ w := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  have he : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) + n2v N lam ≤ 2 ^ w := by
    show nV (bI hX hC h) (EE N lam) + _ ≤ _; omega
  have s1 := sortC_le h hv
  have s2 := sortC_le h he
  have hsum : 2 * (nV (bI hX hC h) (n2v N lam + mS lam + mS lam) + n2v N lam) +
      nV (bI hX hC h) (n2v N lam + mS lam + mS lam) < 2 ^ w := by
    show 2 * (nV (bI hX hC h) (EE N lam) + _) + nV (bI hX hC h) (EE N lam) < _; omega
  unfold fA
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  generalize v + n2v N lam = e at *
  generalize 2 ^ w = X at *
  have : (2 * e + v) * X < X * X := Nat.mul_lt_mul_of_pos_right hsum (by omega)
  nlinarith
theorem fC_lt : fC (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h2 := n2_le h; have h3 := N_gt h; have h4 := h.hNw
  have he : n2v N lam + mS lam + mS lam ≤ 2 ^ w := by omega
  have s := sortC_le h he
  have hl : n2v N lam + mS lam + mS lam < 2 ^ w := by omega
  unfold fC
  generalize n2v N lam + mS lam + mS lam = e at *
  generalize 2 ^ w = X at *
  have : e * X < X * X := Nat.mul_lt_mul_of_pos_right hl (by omega)
  nlinarith
theorem sum_cSp : ∑ i ∈ Finset.range (KK N lam), cSpv N lam i ≤ 2 ^ 1142 * N := by
  have h1 := sum_nT h
  have h2 := E_small h; have h3 := N_gt h
  have e : ∑ i ∈ Finset.range (KK N lam), cSpv N lam i =
      (2 ^ 1140 + 3) * ∑ i ∈ Finset.range (KK N lam), nTv N lam i + KK N lam * (3 * (mS lam + mS lam)) := by
    unfold cSpv; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_range, smul_eq_mul, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  have hK : KK N lam * (3 * (mS lam + mS lam)) ≤ EE N lam * 3 := by
    unfold EE n2v; nlinarith
  rw [e]
  have h5 : (2 ^ 1140 + 3) * ∑ i ∈ Finset.range (KK N lam), nTv N lam i ≤ (2 ^ 1140 + 3) * (3 * N) :=
    Nat.mul_le_mul_left _ h1
  have h6 : (2 ^ 1140 + 3) * (3 * N) + 3 * N ≤ 2 ^ 1142 * N := by
    have e4 : 2 ^ 1142 = 2 ^ 1140 * 4 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    have hq : 12 ≤ 2 ^ 1140 := le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ 1140 by norm_num))
    rw [e4]
    generalize 2 ^ 1140 = q at *
    have h7 := Nat.mul_le_mul_right N hq
    have e5 : (q + 3) * (3 * N) + 3 * N = 3 * (q * N) + 12 * N := by ring
    have e6 : q * 4 * N = 4 * (q * N) := by ring
    omega
  omega
omit hX hC in
theorem K_le_w : KK N lam ≤ w := by
  have := h.hNw
  have hL : LL N ≤ w := by unfold LL; exact clog_le_w (by omega)
  unfold KK; omega
omit hX hC in
theorem sumW_le : ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i ≤ w * (3 * N) := by
  calc ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i
      ≤ ∑ i ∈ Finset.range (KK N lam), w * nTv N lam i :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := K_le_w h; omega)
    _ = w * ∑ i ∈ Finset.range (KK N lam), nTv N lam i := by rw [Finset.mul_sum]
    _ ≤ w * (3 * N) := Nat.mul_le_mul_left _ (sum_nT h)
theorem qS_le : qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) ≤ 2 ^ 1008 * (N * (w + 2)) := by
  have h1 := nBA_le hX hC h; have hv0 := nV_le hX hC h; have h3 := N_gt h; have h4 := h.hNw
  have hK := K_le_w h; have hW := sumW_le h
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 * N := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  have hcl : Nat.clog 2 (nV (bI hX hC h) (n2v N lam + mS lam + mS lam)) ≤ w := clog_le_w (by omega)
  have hA : nBA (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) ≤ 5 * N := h1
  unfold qS
  have eK : (bI hX hC h).K = KK N lam := rfl
  rw [eK]
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  generalize nBA (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) = A at *
  generalize Nat.clog 2 v = l at *
  generalize ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i = S at *
  generalize KK N lam = K at *
  have t1 : v * (l + 1) ≤ 2 * N * (w + 1) := Nat.mul_le_mul hv (by omega)
  have t2 : (K + 1) * v ≤ (w + 1) * (2 * N) := Nat.mul_le_mul (by omega) hv
  have e1 : 2 ^ 1003 * 3 * v * (l + 1) = 2 ^ 1003 * 3 * (v * (l + 1)) := by ring
  have e8 : (2 : ℕ) ^ 1008 = 2 ^ 1003 * 32 := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
  have e2 : (2 : ℕ) ^ 1003 = 2 ^ 1000 * 8 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  have e3 : (2 : ℕ) ^ 1002 = 2 ^ 1000 * 4 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
  rw [e1, e8, e3, e2]
  generalize (2 : ℕ) ^ 1000 = q at *
  have u1 := Nat.mul_le_mul_left (q * 8 * 3) t1
  have u2 := Nat.mul_le_mul_left (q * 8 * 3) (Nat.add_le_add t2 hW)
  have u3 := Nat.mul_le_mul_left (q * 3) hA
  have u4 := Nat.mul_le_mul_left (q * 4 * 3) hA
  have kq : q * N * (168 * w + 171) ≤ q * N * (256 * w + 512) := Nat.mul_le_mul_left _ (by omega)
  have key : q * 8 * 3 * (2 * N * (w + 1)) + q * 8 * 3 * ((w + 1) * (2 * N) + w * (3 * N)) + q * 3 * (5 * N) +
      q * 4 * 3 * (5 * N) ≤ q * 8 * 32 * (N * (w + 2)) := by
    have : q * 8 * 3 * (2 * N * (w + 1)) + q * 8 * 3 * ((w + 1) * (2 * N) + w * (3 * N)) + q * 3 * (5 * N) +
      q * 4 * 3 * (5 * N) = q * N * (168 * w + 171) := by ring
    have : q * 8 * 32 * (N * (w + 2)) = q * N * (256 * w + 512) := by ring
    omega
  omega
theorem fB_lt : fB (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h1 := nBA_le hX hC h; have h2 := sum_cSp h; have h3 := sum_nT h; have h4 := h.hNw
  have hq := qS_le hX hC h; have hws := w_small h; have hv0 := nV_le hX hC h; have h5 := N_gt h
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 * N := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  unfold fB
  show 4 * qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) +
    15 * nBA (bI hX hC h) (nTv N lam) (EE N lam) + 2 * ∑ i ∈ Finset.range (KK N lam), cSpv N lam i +
    12 * ∑ i ∈ Finset.range (KK N lam), nTv N lam i + 3 * nV (bI hX hC h) (n2v N lam + mS lam + mS lam) < _
  have e1 : (2 : ℕ) ^ 1200 = 2 ^ 1008 * 2 ^ 192 := by rw [← pow_add]
  have e2 : (2 : ℕ) ^ 1142 ≤ 2 ^ 1008 * 2 ^ 192 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e3 : (100 : ℕ) ≤ 2 ^ 192 := le_trans (by norm_num : (100 : ℕ) ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  generalize qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) = Qs at *
  generalize nBA (bI hX hC h) (nTv N lam) (EE N lam) = A at *
  generalize ∑ i ∈ Finset.range (KK N lam), cSpv N lam i = S at *
  generalize ∑ i ∈ Finset.range (KK N lam), nTv N lam i = T at *
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  rw [e1] at hws
  have ha : 1 ≤ (2 : ℕ) ^ 1008 := Nat.one_le_two_pow
  have hw2 := w_ge h
  generalize (2 : ℕ) ^ 1142 = d at *
  generalize (2 : ℕ) ^ 1008 = a at *
  generalize (2 : ℕ) ^ 192 = b at *
  generalize 2 ^ w = X at *
  have hN1 : 1 ≤ N := h.hN
  have f1 : Qs ≤ a * N * w + 2 * (a * N) := by
    have : a * (N * (w + 2)) = a * N * w + 2 * (a * N) := by ring
    omega
  have f2 : S ≤ a * b * N := le_trans h2 (Nat.mul_le_mul_right _ e2)
  have f3 : 100 * (a * N * w) ≤ a * b * N * w := by
    have := Nat.mul_le_mul_left (a * N * w) e3
    have e : a * b * N * w = a * N * w * b := by ring
    rw [e]; rw [Nat.mul_comm] at this; exact this
  have f4 : N ≤ a * N := Nat.le_mul_of_pos_left _ ha
  have f5 : 2 * (a * N) ≤ a * N * w := by
    have := Nat.mul_le_mul_left (a * N) (show 2 ≤ w by omega); rw [Nat.mul_comm] at this; exact this
  have k2 : 4 * Qs + 15 * A + 2 * S + 12 * T + 3 * v ≤ a * b * (N * (w + 2)) := by
    have e : a * b * (N * (w + 2)) = a * b * N * w + 2 * (a * b * N) := by ring
    omega
  have k3 : a * b * (N * (w + 2)) = a * b * (w + 2) * N := by ring
  have k4 : a * b * (w + 2) * N ≤ X * N := Nat.mul_le_mul_right _ hws
  have k5 : X * N < X * X := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega
end inst
section hyp
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h
theorem w990 : 990 < 2 ^ w := lt_of_lt_of_le (by norm_num) (le_trans
  (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 10 ≤ 1200 by norm_num)) (w_big h))
theorem l0_small : l0 lam + 1 ≤ 2 ^ 20 := by
  have := h.hx; unfold l0 xx ell at *; omega
theorem E_lt : EE N lam < 2 ^ w := by
  have h1 := E_small h; have h2 := N_gt h; have h3 := h.hNw; omega
theorem nbB_le : nbBv N lam ≤ w := by
  have h1 := E_lt h
  have : Nat.log 2 (EE N lam) < w := Nat.log_lt_of_lt_pow (by have := E_pos (N := N) (lam := lam); omega) h1
  unfold nbBv; omega
theorem lv_pow : 2 * 2 ^ (l0 lam + 1) ≤ 2 ^ w / 8 := by
  have h1 := pl0_lt h; have h2 := N_gt h; have h3 := h.hNw
  rw [pow_succ]; omega
theorem lenL_lt (c bB nB : ℕ) :
    (lookupP (w := w) (l0 lam + 1) c bB nB (nbBv N lam)).length < 2 ^ w := by
  rw [length_lookupP]
  have h1 := lkc_le (l0 lam + 1) 0
  have h2 := l0_small h
  have h3 := nbB_le h
  have h4 : (l0 lam + 1) * (0 + (l0 lam + 1) + 4) ≤ 2 ^ 20 * (2 ^ 20 + 4) :=
    Nat.mul_le_mul h2 (by omega)
  have h5 := w_small h
  have h6 : 2 ^ 20 * (2 ^ 20 + 4) + 2 ^ 20 + 5 ≤ 2 ^ 1200 :=
    le_trans (by norm_num : 2 ^ 20 * (2 ^ 20 + 4) + 2 ^ 20 + 5 ≤ 2 ^ 41) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  generalize 2 ^ 1200 = B at *
  generalize 2 ^ w = X at *
  nlinarith
theorem lenI_lt (c : ℕ) : (insertP (w := w) (l0 lam + 1) c).length < 2 ^ w := by
  have h1 := length_insertP (w := w) (l0 lam + 1) c
  have h2 := l0_small h
  have h3 := lv_pow h
  have h4 := w_big h
  have h5 : 2 ^ 30 ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  generalize 2 ^ (l0 lam + 1) = a at *
  generalize 2 ^ 1200 = B at *
  generalize 2 ^ w = X at *
  omega
theorem ahyp_all (c : ℕ) (hc : c + 1 < 2 ^ w * 2 ^ w) : AHyp (hJ hX hC h).toA c := by
  have hK := K_le_N h
  have hp := Nat.two_pow_pos w
  refine IPar.ahyp (hJ hX hC h) c (w990 h) (by show KK N lam < 2 ^ w; omega)
    (fun j _ => cCL_lt h j) hc (budP_lt w N lam c) ?_ ?_ ?_ ?_
  · show 2 ^ (l0 lam + 1) ≤ 2 ^ w - 1
    have := lv_pow h; omega
  · intro _; show EE N lam ≤ 2 ^ w - 1; have := E_lt h; omega
  · exact lenL_lt h _ _ _
  · exact lenI_lt h _
theorem rhyp_all (c : ℕ) : RHyp (hJ hX hC h).toA (hJ hX hC h).toR c := by
  have hK := K_le_N h
  have hp := Nat.two_pow_pos w
  have hok := cok_all (I := bI hX hC h) (nT := nTv N lam) (n2 := n2v N lam) (m₁ := mS lam) (m₂ := mS lam) hC
    (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam))
    (lt_of_lt_of_le (by norm_num) (w990 h).le) (fA_lt hX hC h) (fB_lt hX hC h) (fC_lt h) c
  refine IPar.rhyp (hJ hX hC h) c (w990 h) (by show KK N lam < 2 ^ w; omega) (K_pos h) (NP_lt h)
    (budP_lt w N lam c) (fun j _ => cCB_lt h j) (fun j _ => cCB_lt h j) ?_ (budP_lt w N lam c)
    hok.1 hok.2.1 hok.2.2
  show 3 * EE N lam + 1 < 2 ^ w
  have h1 := E_small h; have h2 := N_gt h; have h3 := h.hNw; omega
end hyp
section cap
theorem card_due_le (P0 c : ℕ) (hP : 0 < P0) :
    ((Finset.range (c + 1)).filter fun c' => due P0 c' = true).card ≤ c / P0 := by
  calc ((Finset.range (c + 1)).filter fun c' => due P0 c' = true).card
      ≤ (Finset.Icc 1 (c / P0)).card := by
        refine Finset.card_le_card_of_injOn (fun c' => c' / P0) ?_ ?_
        · intro c' hc'
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, due, decide_eq_true_eq] at hc'
          simp only [Finset.coe_Icc, Set.mem_Icc]
          obtain ⟨h1, h2, h3⟩ := hc'
          refine ⟨?_, Nat.div_le_div_right (by omega)⟩
          obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
          rw [Nat.mul_div_cancel_left q hP]
          rcases Nat.eq_zero_or_pos q with hq | hq
          · subst hq; simp at h2
          · exact hq
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, due, decide_eq_true_eq] at ha hb
          simp only at hab
          rw [← Nat.div_add_mod a P0, ← Nat.div_add_mod b P0, ha.2.2, hb.2.2, hab]
    _ = c / P0 := by simp
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem xx_ge : 4 ≤ xx lam := by
  have h1 := ell_pos h
  have : 16 ≤ ell lam := by
    unfold ell
    have : Nat.log 2 (2 ^ 16) ≤ Nat.log 2 lam := Nat.log_mono_right h.hlam
    rwa [Nat.log_pow (by norm_num)] at this
  unfold xx
  have : Nat.log 2 (2 ^ 4) ≤ Nat.log 2 (ell lam) := Nat.log_mono_right (by norm_num; omega)
  rwa [Nat.log_pow (by norm_num)] at this
omit h in
theorem sp_le (i : ℕ) : 2 ^ 1140 * nTv N lam i ≤ cSpv N lam i := by unfold cSpv; omega
end cap
end Headline.HBud
end
section
set_option autoImplicit false
namespace Headline.HCost
open OblivRAM Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.HBud Headline.HSched
section triv
variable {w N lam : ℕ} (h : Hard w N lam) (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h ht
theorem L_triv : 4 * (LL N - 1) < (xx lam + 1) * ell lam := by
  have h1 := N_gt h
  have h2 : (2 ^ (LL N - 1)) ^ 4 < (N + 1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : ell lam ^ ell lam ≤ (2 ^ (xx lam + 1)) ^ ell lam := Nat.pow_le_pow_left (ell_lt (lam := lam)).le _
  rw [← pow_mul] at h2 h3
  have ht' : (N + 1) ^ 4 < ell lam ^ ell lam := ht
  have h4 : 2 ^ ((LL N - 1) * 4) < 2 ^ ((xx lam + 1) * ell lam) := lt_of_lt_of_le (h2.trans ht') h3
  rw [Nat.pow_lt_pow_iff_right (by norm_num)] at h4
  omega
theorem E6 : 6 * EE N lam ≤ 2 ^ l0 lam := by
  have hL := L_triv h ht
  have hl := ell_lt (lam := lam)
  have hx4 := xx_ge h
  set y := 2 ^ (xx lam + 1) with hy
  have hy32 : 32 ≤ y := by
    rw [hy]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 5 ≤ xx lam + 1 by omega))
  have hxy : xx lam + 1 ≤ y := (Nat.lt_two_pow_self).le
  have hK : KK N lam + 1 ≤ LL N := by
    have := l0_le h; have : 1 ≤ l0 lam := by unfold l0; omega
    unfold KK; omega
  have hE : 6 * EE N lam = 12 * (4 * (KK N lam + 1)) * (ell lam + 1) := by unfold EE n2v mS; ring
  have h1 : 4 * (KK N lam + 1) ≤ y * y + 4 := by
    have : (xx lam + 1) * ell lam ≤ y * y := Nat.mul_le_mul hxy hl.le
    omega
  have h2 : 12 * (4 * (KK N lam + 1)) * (ell lam + 1) ≤ 12 * (y * y + 4) * y :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
  have h3 : 12 * (y * y + 4) * y ≤ y ^ 4 := by
    have e : y ^ 4 = y * y * y * y := by ring
    have : 4 * y ≤ y * y := Nat.mul_le_mul_right _ (by omega)
    have : 12 * (y * y + 4) * y ≤ 13 * (y * y) * y := by nlinarith
    nlinarith
  have h4 : y ^ 4 ≤ 2 ^ l0 lam := by
    rw [hy, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by unfold l0; omega)
  omega
theorem rqR_le' : rqR N lam ≤ 25 * 2 ^ l0 lam := by
  have hE := E6 h ht
  have hb : bBv lam + 6 = 24 * 2 ^ l0 lam := by
    unfold bBv lA
    rw [show l0 lam + 1 + 1 = l0 lam + 2 by ring, pow_add]
    have := Nat.two_pow_pos (l0 lam)
    omega
  unfold rqR NPv; omega
theorem NP_le' : NPv N lam ≤ 2 ^ (l0 lam + 5) := by
  have hE := E6 h ht
  have hb : bBv lam ≤ 24 * 2 ^ l0 lam := by
    unfold bBv lA; rw [show l0 lam + 1 + 1 = l0 lam + 2 by ring, pow_add]; omega
  rw [pow_add]; unfold NPv; omega
theorem clogNP_le : Nat.clog 2 (NPv N lam) ≤ l0 lam + 5 := Nat.clog_le_of_le_pow (NP_le' h ht)
theorem nbB_le' : nbBv N lam ≤ l0 lam := by
  have hE := E6 h ht
  have h1 : EE N lam < 2 ^ l0 lam := by have := E_pos (N := N) (lam := lam); omega
  have : Nat.log 2 (EE N lam) < l0 lam :=
    Nat.log_lt_of_lt_pow (by have := E_pos (N := N) (lam := lam); omega) h1
  unfold nbBv
  omega
end triv
theorem sum_icnt_mod (n P : ℕ) (hP : 0 < P) :
    ∀ C, ∑ c ∈ Finset.range C, icnt n 0 (c % P) ≤ 30 * n * C := by
  intro C
  induction C using Nat.strong_induction_on with
  | _ C ih =>
    by_cases hC : C ≤ P
    · rw [Finset.sum_congr rfl (fun c hc => by
          rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.1 hc) hC)])]
      exact Headline.Dict.sum_icnt_le n C
    · obtain ⟨C', rfl⟩ : ∃ C', C = P + C' := ⟨C - P, by omega⟩
      rw [Finset.sum_range_add]
      have h1 : ∑ c ∈ Finset.range P, icnt n 0 (c % P) ≤ 30 * n * P := by
        rw [Finset.sum_congr rfl (fun c hc => by rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hc)])]
        exact Headline.Dict.sum_icnt_le n P
      have h2 := ih C' (by omega)
      have e : ∑ x ∈ Finset.range C', icnt n 0 ((P + x) % P) = ∑ x ∈ Finset.range C', icnt n 0 (x % P) :=
        Finset.sum_congr rfl (fun x _ => by rw [Nat.add_mod_left])
      rw [e, Nat.mul_add]
      exact Nat.add_le_add h1 h2
def Bq (N lam : ℕ) : ℕ := lkc (l0 lam + 1) 0 + nbBv N lam + 6 + 30 * (l0 lam + 1) + 25
section rq
variable {w N lam : ℕ} (h : Hard w N lam) (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h ht
theorem RqP_le' (c : ℕ) : RqP N lam c ≤ (c + 1) * Bq N lam := by
  have hP := Nat.two_pow_pos (l0 lam)
  have hR := rqR_le' h ht
  have hpt : ∀ c', rqC N lam c' ≤ (lkc (l0 lam + 1) 0 + nbBv N lam + 6) + icnt (l0 lam + 1) 0 (c' % 2 ^ l0 lam) +
      (if due (2 ^ l0 lam) c' then rqR N lam else 0) := by
    intro c'; unfold rqC; rw [cDs_eq hP c']; omega
  unfold RqP
  refine (Finset.sum_le_sum fun c' _ => hpt c').trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h1 := sum_icnt_mod (l0 lam + 1) (2 ^ l0 lam) hP (c + 1)
  have h2 : ∑ c' ∈ Finset.range (c + 1), (if due (2 ^ l0 lam) c' then rqR N lam else 0) ≤ 25 * c := by
    rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, smul_eq_mul]
    calc ((Finset.range (c + 1)).filter fun c' => due (2 ^ l0 lam) c' = true).card * rqR N lam
        ≤ (c / 2 ^ l0 lam) * (25 * 2 ^ l0 lam) := Nat.mul_le_mul (card_due_le _ c hP) hR
      _ = 25 * (c / 2 ^ l0 lam * 2 ^ l0 lam) := by ring
      _ ≤ 25 * c := Nat.mul_le_mul_left _ (Nat.div_mul_le_self c _)
  unfold Bq
  have e : (c + 1) * (lkc (l0 lam + 1) 0 + nbBv N lam + 6 + 30 * (l0 lam + 1) + 25) =
      (c + 1) * (lkc (l0 lam + 1) 0 + nbBv N lam + 6) + 30 * (l0 lam + 1) * (c + 1) + 25 * (c + 1) := by
    ring
  rw [e]
  omega
theorem Bq_le : Bq N lam ≤ 2 ^ 9 * xx lam ^ 2 := by
  have hx := xx_ge h
  have hn := nbB_le' h ht
  have hk := lkc_le (l0 lam + 1) 0
  have h1 : l0 lam + 1 ≤ 14 * xx lam := by unfold l0; omega
  have h2 : 0 + (l0 lam + 1) + 4 ≤ 15 * xx lam := by unfold l0; omega
  have h3 : (l0 lam + 1) * (0 + (l0 lam + 1) + 4) ≤ 14 * xx lam * (15 * xx lam) := Nat.mul_le_mul h1 h2
  have h4 : 4 * xx lam ≤ xx lam * xx lam := Nat.mul_le_mul_right _ hx
  unfold Bq
  have e : 2 ^ 9 * xx lam ^ 2 = 512 * (xx lam * xx lam) := by ring
  have e2 : 14 * xx lam * (15 * xx lam) = 210 * (xx lam * xx lam) := by ring
  rw [e]; rw [e2] at h3
  have : l0 lam ≤ 14 * xx lam := by omega
  omega
theorem P_le (c : ℕ) :
    2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c ≤ 2 ^ 1121 * xx lam ^ 9 * (c + 1) := by
  have hx := xx_ge h
  have hc := clogNP_le h ht
  have h1 : Nat.clog 2 (NPv N lam) + 1 ≤ 16 * xx lam := by unfold l0 at hc; omega
  have h2 : (Nat.clog 2 (NPv N lam) + 1) ^ 3 ≤ (16 * xx lam) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 := RqP_le' h ht c
  have h4 := Bq_le h ht
  have h5 : xx lam ^ 5 ≤ xx lam ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c
      ≤ 2 ^ 1100 * (16 * xx lam) ^ 3 * ((c + 1) * (2 ^ 9 * xx lam ^ 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) (h3.trans (Nat.mul_le_mul_left _ h4))
    _ = 2 ^ 1121 * xx lam ^ 5 * (c + 1) := by
        rw [show (2 : ℕ) ^ 1121 = 2 ^ 1100 * 2 ^ 21 by rw [← pow_add]]
        generalize (2 : ℕ) ^ 1100 = B
        ring
    _ ≤ 2 ^ 1121 * xx lam ^ 9 * (c + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5)
end rq
end Headline.HCost
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PGuard
open OblivRAM OblivRAMLib
variable {w K N : ℕ}
theorem take_supp (M : Machine w K) (f : ℕ) (O : Oracle w) (A : Adversary w N) :
    ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w),
      some h' ∈ (realRun M f O A T r m h).support →
      ∀ k ≤ T, some (h'.take (h.length + k)) ∈ (realRun M f O A k r m h).support := by
  intro T
  induction T with
  | zero =>
    intro r m h h' hh k hk
    obtain rfl : k = 0 := by omega
    rw [mem_support_realRun_zero] at hh
    cases hh
    simp [realRun]
  | succ T ih =>
    intro r m h h' hh k hk
    rcases k with _ | k
    · have hp := (prefix_of_mem_support_realRun M f O A _ r m h h' hh).1
      rw [mem_support_realRun_zero, Nat.add_zero, ← List.prefix_iff_eq_take.mp hp]
    · obtain ⟨r', m', tr, hrun, hh'⟩ := (mem_support_realRun_succ _ _ _ _ _ _ _ _ _).mp hh
      have := ih r' m' _ h' hh' k (by omega)
      rw [List.length_append, List.length_singleton] at this
      rw [mem_support_realRun_succ]
      exact ⟨r', m', tr, hrun, by rw [show h.length + (k + 1) = h.length + 1 + k by omega]; exact this⟩
theorem gok_of_sum (Sp C : ℕ) : ∀ (g : ℕ) (hs : Hist w), (∀ x ∈ hs, ∀ e ∈ x.2, e.2 < Sp) →
    g + (hs.map fun x => x.2.length).sum ≤ C → DOpP.gok Sp C g hs = true := by
  intro g hs
  induction hs generalizing g with
  | nil => intro _ _; rfl
  | cons x hs ih =>
    intro ha hc
    simp only [List.map_cons, List.sum_cons] at hc
    simp only [DOpP.gok, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨fun e he => ha x List.mem_cons_self e he, by omega⟩, ih _ ?_ (by omega)⟩
    exact fun y hy => ha y (List.mem_cons_of_mem _ hy)
theorem gok_of_cost {M : Machine w K} {f : ℕ} {Cf : ℕ → ℝ} {S : ℕ} (hc : CostBound N M f Cf S)
    (O : Oracle w) (A : Adversary w N) (T : ℕ) (hs : Hist w)
    (hh : some hs ∈ (realRun M f O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support)
    (pre seg : Hist w) (hp : pre ++ seg <+: hs) (C : ℕ) (hC : Cf (pre ++ seg).length ≤ C) :
    DOpP.gok S C ((pre.map fun x => x.2.length).sum) seg = true := by
  have hT := (prefix_of_mem_support_realRun M f O A T _ _ [] hs hh).2
  have hk : (pre ++ seg).length ≤ T := by
    have := hp.length_le; simp only [List.length_nil, Nat.zero_add] at hT; omega
  have h1 := take_supp M f O A T _ _ [] hs hh _ hk
  rw [List.length_nil, Nat.zero_add, ← List.prefix_iff_eq_take.mp hp] at h1
  obtain ⟨hsum, hadr⟩ := hc O A _ _ h1
  refine gok_of_sum S C _ seg (fun x hx => hadr x (List.mem_append_right _ hx)) ?_
  have e : ((pre ++ seg).map fun x => x.2.length).sum =
      (pre.map fun x => x.2.length).sum + (seg.map fun x => x.2.length).sum := by
    rw [List.map_append, List.sum_append]
  have : ((((pre ++ seg).map fun x => x.2.length).sum : ℕ) : ℝ) ≤ (C : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map]; exact hsum.trans hC
  rw [← e]; exact_mod_cast this
theorem ideal_supp {M : Machine w K} {f : ℕ} {Sim : ℕ → PMF (List Trace)} {A : Adversary w N} {T : ℕ}
    (hS : Close (realExp M f A T) (idealExp Sim A T) 0) (x : Option (Hist w))
    (hx : x ∈ (idealExp Sim A T).support) :
    ∃ O, x ∈ (realRun M f O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support := by
  rw [← close_zero_eq hS, mem_support_realExp] at hx
  exact hx
theorem gok_ideal {M : Machine w K} {f : ℕ} {Cf : ℕ → ℝ} {S : ℕ} (hc : CostBound N M f Cf S)
    {Sim : ℕ → PMF (List Trace)} {A : Adversary w N} {T : ℕ}
    (hS : Close (realExp M f A T) (idealExp Sim A T) 0) (hs : Hist w)
    (hh : some hs ∈ (idealExp Sim A T).support)
    (pre seg : Hist w) (hp : pre ++ seg <+: hs) (C : ℕ) (hC : Cf (pre ++ seg).length ≤ C) :
    DOpP.gok S C ((pre.map fun x => x.2.length).sum) seg = true := by
  obtain ⟨O, hO⟩ := ideal_supp hS _ hh
  exact gok_of_cost hc O A T hs hO pre seg hp C hC
end Headline.PGuard
namespace Headline.PGuard
open OblivRAM OblivRAMLib Headline.HInst Headline.HBud
section inst
variable {w N lam : ℕ} (hC : RInst.AccC) (h : Hard w N lam)
include hC h in
theorem cost_P : CostBound (NPv N lam) (MPv hC h) (fPv hC h)
    (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 (NPv N lam) : ℝ) + 1) ^ 3)
    (2 ^ 1100 * (NPv N lam + 1)) :=
  (Classical.choose_spec (Classical.choose_spec (pex (N := N) (lam := lam) hC h))).1
end inst
section last
variable {w N lam : ℕ} (hC : RInst.AccC) (h : Hard w N lam)
  (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h ht in
theorem budP_eq' (c : ℕ) (hc : c ≤ 2 ^ w) :
    budP w N lam c = 2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c := by
  unfold budP
  refine min_eq_right ?_
  have h1 := HCost.P_le h ht c
  have hw0 : (10 * (xx lam + 1)) ^ 4 ≤ w := h.hw
  have hw1 : 10000 * (xx lam + 1) ≤ (10 * (xx lam + 1)) ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) _)
  generalize xx lam = x at h1 hw0 hw1
  have hx1 : x ^ 9 < 2 ^ (9 * x) := by
    rw [pow_mul']; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have hY : 2 ^ 1121 * 2 ^ (9 * x) * 2 ≤ 2 ^ w := by
    rw [← pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have hA : 0 < (2 : ℕ) ^ 1121 := Nat.two_pow_pos _
  generalize 2 ^ w = B at hc hY hB0 ⊢
  generalize (2 : ℕ) ^ 1121 = A at h1 hY hA ⊢
  have hc2 : c + 1 ≤ 2 * B := by omega
  have k1 : A * x ^ 9 * (c + 1) ≤ A * x ^ 9 * (2 * B) := Nat.mul_le_mul_left _ hc2
  have k2 : A * x ^ 9 < A * 2 ^ (9 * x) := Nat.mul_lt_mul_of_pos_left hx1 hA
  have k3 : A * x ^ 9 * (2 * B) < A * 2 ^ (9 * x) * (2 * B) :=
    Nat.mul_lt_mul_of_pos_right k2 (by omega)
  have k4 : A * 2 ^ (9 * x) * (2 * B) = A * 2 ^ (9 * x) * 2 * B := by ring
  have k5 : A * 2 ^ (9 * x) * 2 * B ≤ B * B := Nat.mul_le_mul_right _ hY
  generalize 2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c = U at h1 ⊢
  generalize A * x ^ 9 * (c + 1) = V1 at h1 k1
  generalize A * x ^ 9 * (2 * B) = V2 at k1 k3
  generalize A * 2 ^ (9 * x) * (2 * B) = V3 at k3 k4
  generalize A * 2 ^ (9 * x) * 2 * B = V4 at k4 k5
  generalize B * B = V5 at k5 ⊢
  omega
include h ht in
theorem P_cost_le' (c t : ℕ) (hc : c ≤ 2 ^ w) (hq : t ≤ RqP N lam c) :
    (2 ^ 1100 * (t : ℝ) * ((Nat.clog 2 (NPv N lam) : ℝ) + 1) ^ 3) ≤ (budP w N lam c : ℝ) := by
  rw [budP_eq' h ht c hc]
  have : 2 ^ 1100 * t * (Nat.clog 2 (NPv N lam) + 1) ^ 3 ≤
      2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c := by
    rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_left _ hq
  exact_mod_cast this
include ht in
theorem P_gok_ideal' {Sim : ℕ → PMF (List Trace)} {A : Adversary w (NPv N lam)} {T : ℕ}
    (hS : Close (realExp (MPv hC h) (fPv hC h) A T) (idealExp Sim A T) 0) (hs : Hist w)
    (hh : some hs ∈ (idealExp Sim A T).support)
    (pre seg : Hist w) (hp : pre ++ seg <+: hs) (c : ℕ) (hc : c ≤ 2 ^ w)
    (hq : (pre ++ seg).length ≤ RqP N lam c) :
    DOpP.gok (2 ^ 1100 * (NPv N lam + 1)) (budP w N lam c)
      ((pre.map fun x => x.2.length).sum) seg = true :=
  gok_ideal (cost_P hC h) hS hs hh pre seg hp _ (P_cost_le' h ht c _ hc hq)
end last
end Headline.PGuard
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section rpf
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
noncomputable def pfD_sReb (c : ℕ) (hdue : a.due c = true) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sReb a O hw c hdue) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) (dueU a) _ _ (qi_ph10 a _ c) (dueU_hu a) (dueU_lo a)
noncomputable def pfD_sEntR (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sEntR a p O hw c) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) r10U _ _ (qi_L0 a _ 12 c) hm_r10U.1 hm_r10U.2
noncomputable def pfD_sXe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sXe a p O hw c) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) _ _ _ (qi_Z a _ 13 c) ((hm_setLx 0).comp (hm_setPh 13)).1
    ((hm_setLx 0).comp (hm_setPh 13)).2
noncomputable def pfD_sSpR (c : ℕ) (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sSpR a p O hw c) (.win 0) .spl 0 :=
  PFormD.det _ _ _ _ _ _ _ (.win 0) .spl 991 _ _ _ (qi_Z a _ 14 c) fun _ _ _ _ _ _ _ hJ _ =>
    ⟨jr_spill a.baseP a.SpP a.sbP hdis 0 spR hm_spR.1 hJ, rfl⟩
noncomputable def pfD_sZP (c : ℕ) (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sZP a p O hw c) .spl (.win 0) 0 :=
  PFormD.det _ _ _ _ _ _ _ .spl (.win 0) 991 _ _ _ (qi_L0 a _ 27 c) fun _ _ _ _ _ _ _ hJ _ =>
    ⟨jr_reload a.baseP a.SpP a.sbP hdis bI hm_bI.1 hm_bI.2 hJ, rfl⟩
noncomputable def pfD_sCEnd (md : Md) (k : ℕ) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (nx : Regs w 1021 → Regs w 1021) (Q : Regs w 1021 → Prop)
    (hs : ∀ r, ¬ IsDead r → phOf r = k → (oramM (withR a p)).step r = cOp (cf (ctrOf r)) nx r)
    (hQ : ∀ r, phOf r = k → Ok c r → Q (nx r)) (hQI : QI a.baseP a.SpP a.sbP md Q) (hnx : HiMap nx) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCEnd _ O k cf c nx Q hs hQ) md md 0 :=
  PFormD.skip _ _ _ _ _ _ _ md nx _ _ hQI hnx.1 hnx.2
noncomputable def pfD_sCAe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCAe a p O hw c) .spl .spl 0 :=
  pfD_sCEnd a p O fP .spl 15 p.cA c _ _ _ _ (qi_I16 a _ c 0)
    ((hm_setLv 0).comp ((hm_setLx 0).comp (hm_setPh 16)))
noncomputable def pfD_sCBe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCBe a p O hw c) .spl .spl 0 :=
  pfD_sCEnd a p O fP .spl 20 p.cB c _ _ _ _ (qi_Z a _ 21 c) ((hm_setLx 0).comp (hm_setPh 21))
noncomputable def pfD_sCCe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCCe a p O hw c) .spl .spl 0 :=
  pfD_sCEnd a p O fP .spl 25 p.cC c _ _ _ _ (qi_Z a _ 26 c) ((hm_setLx 0).comp (hm_setPh 26))
noncomputable def pfD_sBe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sBe a p O hw c) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) _ _ _ (qi_P11' a _ c) (hm_setPh 11).1 (hm_setPh 11).2
end rpf
end Headline.PRun
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section gen
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021}
  {O : Oracle w}
noncomputable def PFormD.congr {P Q P' Q' : Regs w 1021 → Prop} {S : PhS N O P Q} {S' : PhS N O P' Q'}
    {mi mo : Md} {n : ℕ} (hP : ∀ r, P r → P' r) (hQ : ∀ r, Q' r → Q r)
    (h : ∀ G r m, P r → S.W G r m = S'.W G r m) (hS : PFormD bP SpP sbP MP fP NP hNP S' mi mo n) :
    PFormD bP SpP sbP MP fP NP hNP S mi mo n := by
  refine ⟨hS.V, hS.ν, hS.prog, ?_⟩
  obtain ⟨V, ν, prog, hc, hd, hu, hW⟩ := hS
  dsimp only
  refine ⟨hc, hd, fun rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h1 h2 => ?_,
    fun G hG rh mh rP mP r m t0 y hr hJ hz => ?_⟩
  · obtain ⟨q1, z1⟩ := hu rh mh rP mP r m t0 y (hP r hr) hJ hz v x' rP' mP' hs rh' mh' t' h1 h2
    exact ⟨hQ _ q1, z1⟩
  · rw [h G r m hr]
    exact hW G (fun rh mh rP mP r m hq => hG rh mh rP mP r m (hQ r hq)) rh mh rP mP r m t0 y (hP r hr)
      hJ hz
noncomputable def PFormD.chainN (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ)
    (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j)) :
    ∀ k, PFormD bP SpP sbP MP fP NP hNP (PhS.chain I s k) md md (∑ j ∈ Finset.range k, n j)
  | 0 => PFormD.idS bP SpP sbP MP fP NP hNP md (hI 0)
  | k + 1 => PFormD.cnt_eq (PFormD.comp bP SpP sbP MP fP NP hNP (PFormD.chainN I s md hI n h k) (h k) (hI k))
      (Finset.sum_range_succ n k).symm
end gen
section glue
variable (bP SpP sbP : ℕ)
variable (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
noncomputable def PFormD.glue (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop) (g : GOp w) (j : ℕ)
    (hs : ∀ r, P r → N.step r = glOp g j r) (hQ : ∀ r m, P r → Q (Flat.glS g j r m).1)
    (hQI : QI bP SpP sbP (.win 0) Q) (hg : GAv bP SpP sbP g) :
    PFormD bP SpP sbP MP fP NP hNP (PhS.glue N O P Q g j hs hQ) (.win 0) (.win 0) 0 :=
  PFormD.det bP SpP sbP MP fP NP hNP (.win 0) (.win 0) 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJ _ =>
    jr_glue bP SpP sbP g j hg hJ
end glue
section loop
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
include hdis hInP hInX hlen hn hst hgl hw hC hI in
noncomputable def PFormD.loop (hPhi : ∀ r r', PForm.HiEq r r' → InP r → InP r') (hG : ∀ j < n, GAv bP SpP sbP (g j)) :
    PFormD bP SpP sbP MP fP NP hNP
      (PhS.loop N O fP MP bP SpP C NP hNP q g n InP hInP hInX hlen hn hst hgl hw hC hI) (.win 0) (.win 0)
      (∑ j ∈ Finset.range n, Dict.cnt (q j)) := by
  have hLI : ∀ j, QI bP SpP sbP (.win 0) (LI InP j) := fun j =>
    qi_hi _ _ _ _ _ fun r r' h hq => by
      obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h 0
      exact ⟨⟨hPhi r r' h hq.1.1, e2 ▸ hq.1.2⟩, e4 ▸ hq.2.1, e5 ▸ hq.2.2⟩
  have hit : ∀ j, PFormD bP SpP sbP MP fP NP hNP
      (itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI j) (.win 0) (.win 0)
      (if j < n then Dict.cnt (q j) else 0) := by
    intro j
    delta itS
    refine PFormD.dite (fun hj => ?_) (fun hj => ?_)
    · have h := PFormD.comp bP SpP sbP MP fP NP hNP
        (PFormD.dop bP SpP sbP MP fP NP hNP hdis C (q j) (fun r => InP r ∧ lxOf r = j)
          (inDj_stab InP hInP j) (fun r h h' => hst j r hj h.1 h.2 h') hw (hlen j hj) hC (hI j hj) 0
          (qi_hi _ _ _ _ _ fun r r' h hq => by
            obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h 0
            exact ⟨⟨hPhi r r' h hq.1.1, e2 ▸ hq.1.2⟩, e4 ▸ hq.2.1, e5 ▸ hq.2.2⟩))
        (PFormD.glue bP SpP sbP MP fP NP hNP N O _ _ (g j) j
          (fun r h => hgl j r hj h.1.1 h.1.2 h.2.1 h.2.2)
          (fun r m h => glue_LI q g n InP hInP hInX hn j hj r m h) (hLI (j + 1)) (hG j hj))
        (qi_hi _ _ _ _ _ fun r r' h hq => by
            obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h 0
            exact ⟨⟨hPhi r r' h hq.1.1, e2 ▸ hq.1.2⟩, e4 ▸ hq.2.1, e5 ▸ hq.2.2⟩)
      exact PFormD.cnt_eq h (by rw [if_pos hj]; rfl)
    · exact PFormD.cnt_eq (PFormD.bot bP SpP sbP MP fP NP hNP _ _) (by rw [if_neg hj])
  have hch0 := PFormD.chainN bP SpP sbP MP fP NP hNP (LI InP) _ (.win 0) hLI _ hit n
  have hs : (∑ j ∈ Finset.range n, if j < n then Dict.cnt (q j) else 0) =
      ∑ j ∈ Finset.range n, Dict.cnt (q j) :=
    Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj)
  have hch := PFormD.cnt_eq hch0 hs
  refine PFormD.congr bP SpP sbP MP fP NP hNP (fun r h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    (fun r h => ⟨h.1.1, h.1.2, h.2⟩) (fun G r m _ => ?_) hch
  have e := loop_chainW bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI G n 0
    (Nat.add_zero n)
  rw [Nat.add_zero] at e
  show lpWG O fP MP bP SpP C NP hNP q g G n 0 r m = _
  rw [← e]
  rfl
end loop
section circ
open PerfORAM.EmbedR
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
noncomputable def PFormD.circ (P Q : Regs w 1021 → Prop) (c : Circ w) (Qc : Regs w 1021 → Prop)
    (hQc : ∀ r r' : Regs w 1021, (∀ i, KeptR i → r' i = r i) → Qc r → Qc r')
    (hM : ∀ r, Qc r → gateAt c (idx r) ≠ none → N.step r = embedStep c r)
    (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
    (kpre : ℕ) (d : Regs w 1021 → Mem w → Regs w 1021 × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 m (d r m).2 kpre)
    (hdQ : ∀ r m, P r → Qc (d r m).1 ∧ Clean (d r m).1 ∧ idx (d r m).1 = 0)
    (hQ : ∀ r m, P r → Q (setIdx (d r m).1 c.length))
    (hdJ : ∀ rh mh rP mP r m, P r → JR bP SpP sbP .spl rh mh rP mP r m →
      PForm.HiEq (d r m).1 (d rh mh).1 ∧ (d r m).2 = (d rh mh).2)
    (hgate : ∀ g ∈ c, ∀ i, ¬ PS bP SpP sbP (g.addr i)) (hQI : QI bP SpP sbP .spl Q) :
    PFormD bP SpP sbP MP fP NP hNP (PhS.circ N O P Q c Qc hQc hM hlen hk hm h2k kpre d hd hdQ hQ) .spl .spl 0 := by
  let dt : OblivCircuit.Circuit.Tape c → Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace :=
    fun t r m => (setIdx (d r m).1 c.length, OblivCircuit.Circuit.run c t m, (d r m).2 ++ circTrace c)
  have hJt : ∀ t rh mh rP mP r m, P r → JR bP SpP sbP .spl rh mh rP mP r m →
      JR bP SpP sbP .spl (dt t rh mh).1 (dt t rh mh).2.1 rP mP (dt t r m).1 (dt t r m).2.1 := by
    intro t rh mh rP mP r m hr hJ
    refine ⟨hiEq_setIdx (hdJ _ _ _ _ _ _ hr hJ).1 _, ?_⟩
    show OblivCircuit.Circuit.run c t m = _
    rw [hJ.2]
    exact run_ovl bP SpP sbP c hgate t rP mh mP
  refine ⟨OblivCircuit.Circuit.Tape c, PMF.uniformOfFintype _, fun t => [PIns.up (detU (dt t))],
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; rfl
  · intro rh mh rP mP r m t0 y hr hJr hz v x' rP' mP' hs rh' mh' t' h hx
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, h3, -⟩ := h
    subst rP' mP'
    simp only [detU, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, -⟩ := hx
    exact ⟨hQI _ _ _ _ _ _ (hJt v rh mh rP mP r m hr hJr) (hQ r m hr), hz⟩
  · intro G hG rh mh rP mP r m t0 y hr hJr hz
    show ((PMF.uniformOfFintype _).bind fun t => (G (setIdx (d r m).1 c.length)
      (OblivCircuit.Circuit.run c t m)).map (Machine.appendOut ((d r m).2 ++ circTrace c))).map
        (appendOut t0) = _
    rw [PMF.map_bind]
    congr 1; funext t
    rw [qexec_up1, PMF.pure_bind]
    have e := hG _ _ _ _ _ _ (hQ r m hr) (hJt t rh mh rP mP r m hr hJr) hz
    simp only [dt] at e
    rw [e, PMF.map_comp, appendOut_appendOut, (hdJ _ _ _ _ _ _ hr hJr).2]
    rfl
end circ
end Headline.PRun
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.Access Headline.Rebuild
variable {w : ℕ}
section rpf
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hdis in
noncomputable def pfD_sXl (c : ℕ) (hnX : p.nX < 2 ^ w) (hCX : p.CX c < 2 ^ w * 2 ^ w)
    (hxo : ∀ j < p.nX, Av a (p.xout + j)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sXl a p O hw fP c hnX hCX) (.win 0) (.win 0)
      (∑ j ∈ Finset.range p.nX, Dict.cnt (qX (w := w) p.xa0 j)) := by
  delta sXl
  exact PFormD.loop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis _ O _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inL_hi 12 c) fun j hj => hxo j hj
include hdis in
noncomputable def pfD_sBl (c : ℕ) (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w)
    (hsr : ∀ j < p.nB c + 1, Av a (p.src + j)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sBl a p O hw fP c hnB hCB) (.win 0) (.win 0)
      (∑ j ∈ Finset.range (p.nB c + 1), Dict.cnt (qB (w := w) p.bB j)) := by
  delta sBl
  exact PFormD.loop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis _ O _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inL_hi 27 c) fun j hj => hsr j hj
noncomputable def pfD_sCirc (N : Machine w 1021) (k : ℕ) (hk : k + 1 < 2 ^ w) (cf : ℕ → PerfORAM.EmbedR.Circ w)
    (c : ℕ) (hz : ∀ r, ¬ IsDead r → phOf r = k → N.step r = zC k r)
    (hcs : ∀ r, ¬ IsDead r → phOf r = k + 1 →
      (PerfORAM.EmbedR.gateAt (cf (ctrOf r)) (PerfORAM.EmbedR.idx r)).isSome = true →
      N.step r = PerfORAM.EmbedR.embedStep (cf (ctrOf r)) r)
    (hcc : COk (cf c)) (hgate : ∀ g ∈ cf c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCirc N O hw k hk cf c hz hcs hcc) .spl .spl 0 := by
  delta sCirc
  exact PFormD.circ a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP N O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun rh mh rP mP r m _ hJ => ⟨hi_prep k hJ.1, rfl⟩) hgate (qi_CE a .spl (k + 1) (cf c) c)
noncomputable def pfD_sCA (c : ℕ) (hcc : COk (p.cA c)) (hg : ∀ g ∈ p.cA c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCA a p O hw c hcc) .spl .spl 0 :=
  pfD_sCirc a O hw fP _ 14 _ p.cA c _ _ hcc hg
noncomputable def pfD_sCB (c : ℕ) (hcc : COk (p.cB c)) (hg : ∀ g ∈ p.cB c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCB a p O hw c hcc) .spl .spl 0 :=
  pfD_sCirc a O hw fP _ 19 _ p.cB c _ _ hcc hg
noncomputable def pfD_sCC (c : ℕ) (hcc : COk (p.cC c)) (hg : ∀ g ∈ p.cC c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCC a p O hw c hcc) .spl .spl 0 :=
  pfD_sCirc a O hw fP _ 24 _ p.cC c _ _ hcc hg
noncomputable def pfD_sBld (fB : ℕ → ℕ) (c : ℕ) (hC : p.cCB (p.tj c) < 2 ^ w * 2 ^ w)
    (hl : ∀ x, ((a.csb (p.tj c) ≤ x ∧ x < a.csb (p.tj c) + 990) ∨
      (a.cbase (p.tj c) ≤ x ∧ x < a.cbase (p.tj c) + a.cSp (p.tj c))) →
      (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sBld a p O hw fB c hC) .spl .spl 0 := by
  delta sBld PhS.bcall
  refine PFormD.pcall a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP _ _ _ _ O _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun rh mh rP mP r m _ hJ => ⟨bnx_hi _ _ (r0_zW hJ.1), rfl, hJ.2⟩)
    (fun rP mh mP => view_spl a.baseP a.SpP a.sbP (cBld a p c) (a.csb (p.tj c)) hl rfl)
    (fun X mh rP mP mi => ?_)
  simp only [Prod.mk.injEq, true_and, and_true]
  exact mem_after_spl a.baseP a.SpP a.sbP (cBld a p c) (a.csb (p.tj c)) hl rfl X mi
end rpf
section whole
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hdis hlay in
noncomputable def pfD_rbS (c : ℕ) (H : RHyp a p c) (HL : RLay a p c) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (rbS a p O fP fB fE c H) (.win 0) (.win 0) (nRb p c) := by
  have hw := H.hw
  refine PFormD.cnt_eq (PFormD.comp _ _ _ _ _ _ _ (pfD_sEntR a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sXl a p O hw fP hdis c H.hnX H.hCX HL.xo)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sXe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sSpR a p O hw fP c hdis)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCA a p O hw fP c H.hA HL.gA)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCAe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (PFormD.chain _ _ _ _ _ _ _ (I16 c) _ .spl (fun j => qi_I16 a _ c j)
        (pfD_sLevX a p O hw fP hlay fE H.hLw H.hcCE c) a.L)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sXEnd a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCB a p O hw fP c H.hB HL.gB)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCBe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sBld a p O hw fP fB c H.hcCB HL.tj)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCC a p O hw fP c H.hC HL.gC)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCCe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sZP a p O hw fP c hdis)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sBl a p O hw fP hdis c H.hnB H.hCB HL.sr)
      (pfD_sBe a p O hw fP c) (qi_LE a _ _ 27 c))
      (qi_L0 a _ 27 c)) (qi_Z a _ 26 c)) (qi_CE a _ 25 _ c)) (qi_Z a _ 24 c)) (qi_Z a _ 21 c))
      (qi_CE a _ 20 _ c)) (qi_Z a _ 19 c)) (qi_I16 a _ c a.L)) (qi_I16 a _ c 0)) (qi_CE a _ 15 _ c))
      (qi_Z a _ 14 c)) (qi_Z a _ 13 c)) (qi_LE a _ _ 12 c)) (qi_L0 a _ 12 c)) ?_
  unfold nRb
  omega
include hdis hlay in
noncomputable def pfD_accR (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true)
    (HL : RLay a p (c + 1)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accR a p O fP fB fE fC c H Hr hdue) (.win 3) (.win 2)
      (Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + nRb p (c + 1)) := by
  refine PFormD.cnt_eq (PFormD.comp _ _ _ _ _ _ _
    (pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sReb (withR a p) O H.hw fP (c + 1) hdue)
      (PFormD.comp _ _ _ _ _ _ _ (pfD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL)
        (pfD_sAns (withR a p) O H.hw fP (c + 1)) (qi_P11' a _ (c + 1)))
      (qi_R10 a _ (c + 1))) (qi_P9 (withR a p) _ (c + 1))) ?_
  dsimp only [withR]
  omega
end whole
section fam
variable (a : APar w) (p : RPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
variable (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HL : ∀ c, a.due c = true → RLay a p c)
include hdis hlay HL in
noncomputable def pfD_accFam (O : Oracle w) (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accFam a p O fP fB fE fC c) (.win 3) (.win 2)
      (nR a p c) := by
  delta accFam
  refine PFormD.dite (fun h => ?_) (fun h => ?_)
  · delta accX
    refine PFormD.dite (fun hd => ?_) (fun hd => ?_)
    · exact PFormD.cnt_eq (pfD_accR a p O fP fB fE fC hdis hlay c h.1 (h.2 hd) hd (HL (c + 1) hd))
        (by unfold nR; rw [if_pos h, if_pos hd])
    · exact PFormD.cnt_eq (pfD_accF (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hdis hlay h.1.hc h.1.hCP
        h.1.hlL h.1.hlI h.1.hIL h.1.hII _) (by unfold nR; rw [if_pos h, if_neg hd]; dsimp only [withR]; omega)
  · exact PFormD.cnt_eq (PFormD.bot _ _ _ _ _ _ _ _ _) (by unfold nR; rw [if_neg h])
include hdis hlay HL in
noncomputable def pfoD_accFam (O : Oracle w) (c : ℕ) :
    PFormOD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accFam a p O fP fB fE fC c) (.win 3) (.win 2)
      (nR a p c) :=
  PFormD.obs _ _ _ _ _ _ _ (pfD_accFam a p fP fB fE fC hdis hlay HL O c) (lin_accFam a p O fP fB fE fC c)
end fam
end Headline.PRun
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ} {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
  {N : Machine w 1021} {O : Oracle w}
theorem PFormD.ofEq_prog {P Q : Regs w 1021 → Prop} {S S' : PhS N O P Q} {mi mo : Md} {n : ℕ}
    (e : S = S') (h : PFormD bP SpP sbP MP fP NP hNP S' mi mo n) :
    (PFormD.ofEq e h).V = h.V ∧ HEq (PFormD.ofEq e h).ν h.ν ∧ HEq (PFormD.ofEq e h).prog h.prog :=
  ⟨rfl, HEq.rfl, HEq.rfl⟩
theorem PFormD.dite_neg {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) (h : ¬c) :
    @PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo n d1 d2 =
      PFormD.ofEq (dif_neg h) (d2 h) := dif_neg h
end Headline.PForm
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PProc Headline.PForm Headline.Seg Headline.Access Headline.Rebuild
variable {w : ℕ}
section famE
variable (a : APar w) (p : RPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HL : ∀ c, a.due c = true → RLay a p c)
noncomputable def VAcc (O : Oracle w) (c : ℕ) : Type := (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).V
noncomputable def νAcc (O : Oracle w) (c : ℕ) : PMF (VAcc a p fP fB fE fC hdis hlay HL O c) :=
  (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).ν
noncomputable def progAcc (O : Oracle w) (c : ℕ) :
    VAcc a p fP fB fE fC hdis hlay HL O c → List (PIns (CS w) w) :=
  (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).prog
include hdis hlay HL in
theorem accFam_dataF (O : Oracle w) (c : ℕ) (Φ : ∀ V : Type, PMF V → (V → List (PIns (CS w) w)) → Prop)
    (h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1))) (hd : ¬ a.due (c + 1) = true)
    (hΦ : Φ _ (pfD_accF (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hdis hlay h.1.hc h.1.hCP
        h.1.hlL h.1.hlI h.1.hIL h.1.hII (by simp only [Bool.not_eq_true] at hd; exact hd)).ν
      (pfD_accF (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hdis hlay h.1.hc h.1.hCP
        h.1.hlL h.1.hlI h.1.hIL h.1.hII (by simp only [Bool.not_eq_true] at hd; exact hd)).prog) :
    Φ _ (νAcc a p fP fB fE fC hdis hlay HL O c) (progAcc a p fP fB fE fC hdis hlay HL O c) := by
  show Φ _ (pfD_accFam a p fP fB fE fC hdis hlay HL O c).ν (pfD_accFam a p fP fB fE fC hdis hlay HL O c).prog
  unfold pfD_accFam
  rw [PFormD.dite_pos _ _ h]
  dsimp only [PFormD.ofEq]
  rw [PFormD.dite_neg _ _ hd]
  exact hΦ
end famE
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.WIdeal
open OblivRAM Headline.Dict Headline.PExec Headline.PProc
section coup
variable {α β γ δ : Type}
theorem bind_le_of_map (μ : PMF α) (ψ : α → β) (ν : PMF β) (hψ : μ.map ψ = ν)
    (f : α → PMF γ) (g : β → PMF δ) (c : γ) (d : δ) (h : ∀ a ∈ μ.support, f a c ≤ g (ψ a) d) :
    (μ.bind f) c ≤ (ν.bind g) d := by
  rw [← hψ, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 ha, zero_mul, zero_mul]
end coup
end Headline.WIdeal
end
section
set_option autoImplicit false
namespace Headline.WSys
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy
noncomputable def oB {Ω β : Type} (f : Ω → PMF (Option β)) : Option Ω → PMF (Option β)
  | none => PMF.pure none
  | some s => f s
noncomputable def runS {Ω : Type} : List (Step Ω) → Ω → PMF (Option Ω)
  | [], s => PMF.pure (some s)
  | f :: l, s => (f s).bind (oB (runS l))
theorem runS_nil {Ω : Type} (s : Ω) : runS [] s = PMF.pure (some s) := rfl
theorem runS_cons {Ω : Type} (f : Step Ω) (l : List (Step Ω)) (s : Ω) :
    runS (f :: l) s = (f s).bind (oB (runS l)) := rfl
theorem oB_bind {Ω β γ : Type} (f : Ω → PMF (Option β)) (g : β → PMF (Option γ)) (o : Option Ω) :
    (oB f o).bind (oB g) = oB (fun s => (f s).bind (oB g)) o := by
  rcases o with _ | s
  · simp only [oB, PMF.pure_bind]
  · rfl
theorem runS_append {Ω : Type} (l₁ l₂ : List (Step Ω)) (s : Ω) :
    runS (l₁ ++ l₂) s = (runS l₁ s).bind (oB (runS l₂)) := by
  induction l₁ generalizing s with
  | nil => simp only [List.nil_append, runS_nil, PMF.pure_bind, oB]
  | cons f l ih =>
    simp only [List.cons_append, runS_cons, PMF.bind_bind]
    congr 1; funext o
    rw [oB_bind]
    rcases o with _ | s'
    · rfl
    · exact ih s'
theorem split {Ω : Type} (pre life post : List (Step Ω)) (s : Ω) :
    runS (pre ++ life ++ post) s =
      (runS pre s).bind (oB fun p => (runS life p).bind (oB (runS post))) := by
  rw [runS_append, runS_append, PMF.bind_bind]
  congr 1; funext o
  rw [oB_bind]
end Headline.WSys
end
section
set_option autoImplicit false
namespace Headline.WOram
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys
variable {w K m₁ m₂ : ℕ}
def Ev.off {Lab : Type} (X : ℕ) : Ev Lab → Prop
  | .bld i => i ≠ X
  | .lk i => i ≠ X
  | .ext i => i ≠ X
  | _ => True
def Ev.tok {Lab : Type} (k : ℕ) : Ev Lab → Prop
  | .ext i => k < i
  | _ => True
def Ev.isX {Lab : Type} (X : ℕ) : Ev Lab → Bool
  | .bld i => decide (i = X)
  | .lk i => decide (i = X)
  | .ext i => decide (i = X)
  | _ => false
section steps
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem runF_append (l₁ l₂ : List (Ev P.Lab)) (ω : P.St) :
    runF P k O (l₁ ++ l₂) ω = (runF P k O l₁ ω).bind (runF P k O l₂) := by
  induction l₁ generalizing ω with
  | nil => simp only [List.nil_append, runF, PMF.pure_bind]
  | cons e l ih =>
    simp only [List.cons_append, runF, PMF.bind_bind]
    congr 1; funext ω'; exact ih ω'
end steps
section dead
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem supp_some {α β : Type} {μ : PMF α} {f : α → Option β} {b : β}
    (h : some b ∈ (μ.map f).support) : ∃ a, f a = some b := by
  rw [PMF.support_map] at h; obtain ⟨a, -, ha⟩ := h; exact ⟨a, ha⟩
theorem stepN_dead (e : Ev P.Lab) (ω : P.St) :
    ∀ ω', some ω' ∈ (stepN P k O e ω).support → ω'.dead = ω.dead := by
  intro ω' h
  cases e with
  | env l => obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
  | mrg i => obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
  | bld i =>
    simp only [stepN, bldS] at h
    split_ifs at h
    · obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
    · obtain ⟨o, ho⟩ := supp_some h
      rcases o with _ | ⟨r1, mem1, tb⟩
      · cases ho
      · cases ho; rfl
  | lk i =>
    simp only [stepN, lkS] at h
    split_ifs at h
    · split at h <;> (rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl)
    · split at h
      · obtain ⟨o, ho⟩ := supp_some h
        rcases o with _ | ⟨r', mem', tr⟩
        · cases ho
        · cases ho; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
  | ext i =>
    simp only [stepN, extS] at h
    split_ifs at h
    · split at h
      · simp only [extI, PMF.mem_support_bind_iff] at h
        obtain ⟨f, -, σ₁, -, σ₂, -, h⟩ := h
        obtain ⟨σ, hσ⟩ := supp_some h; cases hσ; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
    · split at h
      · obtain ⟨o, ho⟩ := supp_some h
        rcases o with _ | ⟨_, mem3, te⟩
        · cases ho
        · cases ho; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
theorem stepF_dead (e : Ev P.Lab) (ω : P.St) (hd : ω.dead = true) :
    ∀ ω' ∈ (stepF P k O e ω).support, ω'.dead = true := by
  intro ω' h
  rw [stepF, PMF.support_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  rcases o with _ | ω''
  · rfl
  · show ω''.dead = true
    rw [stepN_dead P k O e ω ω'' ho, hd]
theorem runF_dead (l : List (Ev P.Lab)) (ω : P.St) (hd : ω.dead = true) :
    ∀ ω' ∈ (runF P k O l ω).support, ω'.dead = true := by
  induction l generalizing ω with
  | nil => intro ω' h; rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact hd
  | cons e l ih =>
    intro ω' h
    rw [runF, PMF.mem_support_bind_iff] at h
    obtain ⟨ω'', h1, h2⟩ := h
    exact ih ω'' (stepF_dead P k O e ω hd ω'' h1) ω' h2
end dead
section frame
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem mkX_sl {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).sl i = ω.sl i := Function.update_of_ne h _ _
theorem mkX_gl {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).gl i = ω.gl i := Function.update_of_ne h _ _
theorem gq_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    gq P i (mkX P X ω L s) = gq P i ω := by
  simp only [gq, mkX_gl P h]; rfl
theorem bldI_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (Lt : List Trace) : bldI P i (mkX P X ω L s) Lt = mkX P X (bldI P i ω Lt) L s := by
  simp only [bldI, mkX, Function.update_comm (Ne.symm h)]
theorem bldR_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (r1 : Regs w K) (mem1 : Mem w) (tb : Trace) :
    bldR P i (mkX P X ω L s) r1 mem1 tb = mkX P X (bldR P i ω r1 mem1 tb) L s := by
  simp only [bldR, mkX, Function.update_comm (Ne.symm h)]
theorem lkR_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (x : XSt w K m₁ m₂) (r' : Regs w K) (mem' : Mem w) (tr : Trace) :
    lkR P i (mkX P X ω L s) x r' mem' tr = mkX P X (lkR P i ω x r' mem' tr) L s := by
  rw [lkR, gq_mkX P h, mkX_gl P h]
  simp only [lkR, mkX, Function.update_comm (Ne.symm h)]
theorem lkI_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (I : ℕ → Elem w) (Lt : List Trace) (hh : LHist w) (Q : List (Option (Word w))) :
    lkI P i (mkX P X ω L s) I Lt hh Q = mkX P X (lkI P i ω I Lt hh Q) L s := by
  rw [lkI, gq_mkX P h, mkX_gl P h]
  simp only [lkI, mkX, Function.update_comm (Ne.symm h)]
theorem finW_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (z : OutcomeX w (P.n i) m₁ m₂) : finW P i (mkX P X ω L s) z = mkX P X (finW P i ω z) L s := by
  rw [finW, mkX_gl P h]
  simp only [finW, mkX, Function.update_comm (Ne.symm h)]
theorem stepN_frame (X : ℕ) (e : Ev P.Lab) (he : e.off X) (ω : P.St) (L : List (Option (Word w)))
    (s : Slot w K m₁ m₂) :
    stepN P k O e (mkX P X ω L s) = (stepN P k O e ω).map (Option.map fun ω' => mkX P X ω' L s) := by
  cases e with
  | env l => simp only [stepN, PMF.map_comp]; rfl
  | mrg i => simp only [stepN, PMF.map_comp]; rfl
  | bld i =>
    have h : i ≠ X := he
    simp only [stepN, bldS]
    split_ifs
    · rw [PMF.map_comp]; congr 1; funext Lt
      simp only [Function.comp, Option.map_some, bldI_mkX P h]
    · rw [PMF.map_comp]
      show _ = PMF.map _ (Machine.run (P.M i) O (P.fu i) _ (loadArr (rsA (P.n i) ((mkX P X ω L s).inp i))))
      congr 1; funext o
      rcases o with _ | ⟨r1, mem1, tb⟩
      · rfl
      · simp only [Function.comp, Option.map_some, bldR_mkX P h]
  | lk i =>
    have h : i ≠ X := he
    simp only [stepN, lkS, mkX_sl P h, gq_mkX P h]
    split_ifs
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩ <;>
        simp only [PMF.pure_map, Option.map_some, lkI_mkX P h]
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.map_comp]
        congr 1; funext o
        rcases o with _ | ⟨r', mem', tr⟩
        · rfl
        · simp only [Function.comp, Option.map_some, lkR_mkX P h]
      · simp only [PMF.pure_map, Option.map_some]
  | ext i =>
    have h : i ≠ X := he
    simp only [stepN, extS, mkX_sl P h]
    split_ifs
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [extI, PMF.map_bind, PMF.map_comp]
        congr 1; funext f; congr 1; funext σ₁; congr 1; funext σ₂; congr 1; funext σ
        simp only [Function.comp, Option.map_some, finW_mkX P h]
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.map_comp]
        congr 1; funext o
        rcases o with _ | ⟨_, mem3, te⟩
        · rfl
        · simp only [Function.comp, Option.map_some, finW_mkX P h]
      · simp only [PMF.pure_map, Option.map_some]
theorem stepF_frame (X : ℕ) (e : Ev P.Lab) (he : e.off X) (ω : P.St) (L : List (Option (Word w)))
    (s : Slot w K m₁ m₂) :
    stepF P k O e (mkX P X ω L s) = (stepF P k O e ω).map fun ω' => mkX P X ω' L s := by
  rw [stepF, stepN_frame P k O X e he, stepF, PMF.map_comp, PMF.map_comp]
  congr 1; funext o
  rcases o with _ | ω' <;> rfl
end frame
section tape
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem map_const' {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const _ _
theorem stepF_tape (e : Ev P.Lab) (he : e.tok k) (ω : P.St) :
    stepF P k O e ω = (evν P e).map (evg P k O e ω) := by
  cases e with
  | env l => simp only [stepF, stepN, evν, evg, PMF.map_comp]; rfl
  | mrg i => simp only [stepF, stepN, evν, evg, PMF.map_comp]; rfl
  | bld i =>
    simp only [stepF, stepN, bldS, evν, evg]
    split_ifs with hk
    · rw [PMF.map_comp, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def, map_const']
      rw [← PMF.bind_pure_comp]; rfl
    · rw [PMF.map_comp, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      rw [PMF.bind_const, Tape.run_tape, PMF.map_comp]
      congr 1; funext t
      simp only [Function.comp]
      split <;> rfl
  | lk i =>
    simp only [stepF, stepN, lkS, evν, evg]
    split_ifs with hk
    · rcases hs : ω.sl i with _ | x | ⟨I, L, h, Q⟩ <;>
        simp only [PMF.pure_map, Option.getD_some, map_const']
    · rcases hs : ω.sl i with _ | x | ⟨I, L, h, Q⟩
      · simp only [PMF.pure_map, Option.getD_some, map_const']
      · simp only
        rw [Tape.run_tape, PMF.map_comp, PMF.map_comp]
        congr 1; funext t
        simp only [Function.comp]
        split <;> rfl
      · simp only [PMF.pure_map, Option.getD_some, map_const']
  | ext i =>
    have hk : ¬ i ≤ k := by have : k < i := he; omega
    simp only [stepF, stepN, extS, evν, evg, if_neg hk]
    rcases hs : ω.sl i with _ | x | ⟨I, L, h, Q⟩
    · simp only [PMF.pure_map, Option.getD_some, map_const']
    · simp only
      rw [Tape.run_tape, PMF.map_comp, PMF.map_comp]
      congr 1; funext t
      simp only [Function.comp]
      split <;> rfl
    · simp only [PMF.pure_map, Option.getD_some, map_const']
end tape
section life
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem mkX_sl_self (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).sl X = s := Function.update_self _ _ _
theorem mkX_gl_self (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).gl X = L := Function.update_self _ _ _
end life
end Headline.WOram
end
section
set_option autoImplicit false
namespace Headline.WSched
open OblivRAM OblivRAMLib Headline.WOram Headline.WHyb Headline.HSched
section alive
variable (K : ℕ)
theorem alive_iff (b r : ℕ) :
    aliveB K b r = true ↔ fullR K r (tgt K b) = true ∧ bt K r (tgt K b) = b := by
  simp [aliveB]
end alive
section filt
variable {Lab : Type} {P0 K : ℕ} (G : Glue Lab) (T : ℕ)
theorem envs_filter (X : ℕ) (l : List Lab) : (envs l).filter (Ev.isX X) = [] := by
  simp [envs, List.filter_map, Function.comp_def, Ev.isX]
theorem flatMap_single {β : Type} (t : ℕ) (L : List β) :
    ∀ n, (List.range n).flatMap (fun i => if i = t then L else []) = if t < n then L else []
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_single t L n]
    by_cases h : t < n
    · simp [h, show t < n + 1 by omega, show n ≠ t by omega]
    · by_cases h' : t = n
      · subst h'; simp
      · simp [h, show ¬ t < n + 1 by omega, show n ≠ t by omega]
theorem filt_lks (hK : 0 < K) (X c : ℕ) :
    (lks P0 K G T c).filter (Ev.isX X) =
      if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else [] := by
  unfold lks
  rw [List.filter_flatMap]
  rw [List.flatMap_congr (g := fun i => if i = tgt K X then
      (if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) else []) ?_]
  · rw [flatMap_single, if_pos (tgt_lt hK X)]
  · intro i _
    simp only [lvl, List.filter_append, envs_filter, List.nil_append]
    by_cases hf : fullR K (c / P0) i = true
    · rw [if_pos hf]
      by_cases hb : bt K (c / P0) i = X
      · have ht : tgt K X = i := by rw [← hb]; exact (fullR_bt K _ i hf).2.1
        have ha : aliveB K X (c / P0) = true := by rw [alive_iff, ht]; exact ⟨hf, hb⟩
        rw [if_pos ht.symm, if_pos ha, hb]
        simp [Ev.isX, extIf]
      · rw [List.filter_cons]
        have h1 : (Ev.lk (bt K (c / P0) i) : Ev Lab).isX X = false := by simp [Ev.isX, hb]
        have h2 : (extIf P0 K T c (bt K (c / P0) i) : List (Ev Lab)).filter (Ev.isX X) = [] := by
          unfold extIf; split_ifs <;> simp [Ev.isX, hb]
        rw [if_neg (by simp [h1]), h2]
        split_ifs with hi ha
        · subst hi; exact absurd ((alive_iff K X _).1 ha).2 hb
        · rfl
        · rfl
    · rw [if_neg hf]
      split_ifs with hi ha
      · subst hi; exact absurd ((alive_iff K X _).1 ha).1 hf
      · rfl
      · rfl
theorem filt_rbd (X c : ℕ) :
    (rbd P0 G T c).filter (Ev.isX X) =
      if due P0 (c + 1) = true ∧ (c + 1) / P0 = X then
        Ev.bld X :: (if c + 1 = T then [Ev.ext X] else []) else [] := by
  unfold rbd
  by_cases hd : due P0 (c + 1) = true
  · rw [if_pos hd]
    by_cases hq : (c + 1) / P0 = X
    · rw [if_pos (show due P0 (c + 1) = true ∧ (c + 1) / P0 = X from ⟨hd, hq⟩)]
      subst hq
      by_cases hT : c + 1 = T
      · rw [if_pos hT]; simp [envs_filter, Ev.isX]
      · rw [if_neg hT]; simp [envs_filter, Ev.isX]
    · rw [if_neg (show ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) from fun h => hq h.2)]
      by_cases hT : c + 1 = T
      · rw [if_pos hT]; simp [envs_filter, Ev.isX, hq]
      · rw [if_neg hT]; simp [envs_filter, Ev.isX, hq]
  · rw [if_neg hd, if_neg (show ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) from fun h => hd h.1)]; rfl
theorem filt_acc (hK : 0 < K) (X c : ℕ) :
    (acc P0 K G T c).filter (Ev.isX X) =
      (if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) ++
      (if due P0 (c + 1) = true ∧ (c + 1) / P0 = X then
        Ev.bld X :: (if c + 1 = T then [Ev.ext X] else []) else []) := by
  simp only [acc, List.filter_append, envs_filter, filt_lks G T hK, filt_rbd G T, List.nil_append,
    List.append_nil]
theorem flatMap_nil' {α β : Type} (l : List α) (f : α → List β) (h : ∀ a ∈ l, f a = []) :
    l.flatMap f = [] := by
  rw [List.flatMap_congr h]; simp
theorem rbd_none (_hP : 0 < P0) {X c : ℕ} (hc : c + 1 ≠ X * P0) :
    ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) := by
  rintro ⟨hd, hq⟩
  simp only [due, decide_eq_true_eq] at hd
  apply hc
  rw [← hq]
  exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd.2)).symm
end filt
end Headline.WSched
end
section
set_option autoImplicit false
namespace Headline.WSim
open OblivRAM Headline.WOram Headline.WIdeal Headline.PRun Headline.PForm Headline.PProc
variable {w K m₁ m₂ : ℕ}
section flag
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem stepN_flag (e : Ev P.Lab) (ω : P.St) (hf : ω.flag = true) :
    ∀ o ∈ (stepN P k O e ω).support, ∀ ω', o = some ω' → ω'.flag = true := by
  intro o ho ω' hω'
  subst hω'
  cases e with
  | env l =>
    simp only [stepN, PMF.support_map, Set.mem_image] at ho
    obtain ⟨u, -, hu⟩ := ho
    cases hu; exact hf
  | mrg i =>
    simp only [stepN, PMF.support_map, Set.mem_image] at ho
    obtain ⟨u, -, hu⟩ := ho
    cases hu; simp [setInp, hf]
  | bld i =>
    simp only [stepN, bldS] at ho
    split_ifs at ho
    · simp only [PMF.support_map, Set.mem_image] at ho
      obtain ⟨L, -, hL⟩ := ho
      cases hL; exact hf
    · simp only [PMF.support_map, Set.mem_image] at ho
      obtain ⟨z, -, hz⟩ := ho
      rcases z with _ | ⟨r1, mem1, tb⟩
      · cases hz
      · cases hz; exact hf
  | lk i =>
    simp only [stepN, lkS] at ho
    split_ifs at ho
    · split at ho
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
    · split at ho
      · simp only [PMF.support_map, Set.mem_image] at ho
        obtain ⟨z, -, hz⟩ := ho
        rcases z with _ | ⟨r', mem', tr⟩
        · cases hz
        · cases hz; exact hf
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
  | ext i =>
    simp only [stepN, extS] at ho
    split_ifs at ho
    · split at ho
      · simp only [extI, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho
        obtain ⟨_, -, _, -, _, -, _, -, hz⟩ := ho
        cases hz; simp [finW, hf]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
    · split at ho
      · simp only [PMF.support_map, Set.mem_image] at ho
        obtain ⟨z, -, hz⟩ := ho
        rcases z with _ | ⟨_, mem3, te⟩
        · cases hz
        · cases hz; simp [finW, hf]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
theorem stepF_flag (e : Ev P.Lab) (ω : P.St) (hf : ω.flag = true) :
    ∀ ω' ∈ (stepF P k O e ω).support, ω'.flag = true := by
  intro ω' h
  rw [stepF, PMF.support_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  rcases o with _ | ω''
  · exact hf
  · exact stepN_flag P k O e ω hf _ ho ω'' rfl
theorem runF_flag (l : List (Ev P.Lab)) (ω : P.St) (hf : ω.flag = true) :
    ∀ ω' ∈ (runF P k O l ω).support, ω'.flag = true := by
  induction l generalizing ω with
  | nil => intro ω' h; rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact hf
  | cons e l ih =>
    intro ω' h
    rw [runF, PMF.mem_support_bind_iff] at h
    obtain ⟨ω1, h1, h2⟩ := h
    exact ih ω1 (stepF_flag P k O e ω hf ω1 h1) ω' h2
end flag
end Headline.WSim
end
section
set_option autoImplicit false
namespace Headline.WIdealD
open OblivRAM Headline.Dict Headline.PExec Headline.PProc Headline.PForm Headline.WIdeal Headline.DOpP Headline.Regmap Headline.DOp Headline.GCall Headline.PCorr CombX.Call
variable {w : ℕ}
section gen
variable {σ : Type} (NP : ℕ) (hNP : 0 < NP)
theorem ievl_append_full (q : List (PIns σ w)) : ∀ (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w)
    (S : ℕ → Trace) (i : ℕ),
    ievl NP hNP (p ++ q) s D S i =
      ((ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).1,
       (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.1,
       (ievl NP hNP p s D S i).2.2.1 ++
         (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.2.1,
       (ievl NP hNP p s D S i).2.2.2 ++
         (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.2.2) := by
  intro p
  induction p with
  | nil => intro s D S i; simp [ievl, cntQ]
  | cons ins p ih =>
    intro s D S i
    cases ins with
    | up u => simp only [List.cons_append, ievl, cntQ]; exact ih _ D S i
    | acc a u =>
      simp only [List.cons_append, ievl, cntQ]
      rw [ih, show i + (cntQ p + 1) = i + 1 + cntQ p by omega]
theorem ievl_up (u : σ → σ) (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl NP hNP (PIns.up u :: p) s D S i = ievl NP hNP p (u s) D S i := rfl
end gen
section dprog
variable (NP : ℕ) (hNP : 0 < NP)
theorem toReq_addr' (q : LReq w) (hq : q.2.1 < NP) : (toReq NP hNP q).addr = ⟨q.2.1, hq⟩ := by
  apply Fin.ext
  show q.2.1 % NP = q.2.1
  exact Nat.mod_eq_of_lt hq
theorem ievl_liftD (S : ℕ → Trace) : ∀ (p : List (LIns (DS w) w)) (a : Option (Regs w 1021 × Mem w × Trace))
    (s : DS w) (b : Hist w) (D : Fin NP → Word w) (m : Mem w) (i : ℕ),
    (∀ j : Fin NP, D j = m j) → AddrRun NP p s m →
    (ievl NP hNP (p.map liftD) (a, s, b) D S i).1 = (a, (lexec p s m).1, b ++ seg S p s m i) ∧
    (∀ j : Fin NP, (ievl NP hNP (p.map liftD) (a, s, b) D S i).2.1 j = (lexec p s m).2.1 j) ∧
    (ievl NP hNP (p.map liftD) (a, s, b) D S i).2.2.1 = seg S p s m i ∧
    (ievl NP hNP (p.map liftD) (a, s, b) D S i).2.2.2 = (lexec p s m).2.2 := by
  intro p
  induction p with
  | nil => intro a s b D m i hD _; exact ⟨by simp [ievl, lexec, seg], hD, rfl, rfl⟩
  | cons ins p ih =>
    intro a s b D m i hD hA
    cases ins with
    | up u =>
      have hA' : AddrRun NP p (u s) m := fun q hq => hA q (by simpa [lexec] using hq)
      exact ih a (u s) b D m i hD hA'
    | rd ad u =>
      have h0 : ad s < NP := hA (false, ad s, Word.zero w) (by simp [lexec])
      have hA' : AddrRun NP p (u s (m (ad s))) m := fun q hq => hA q (by simp [lexec, hq])
      have hv : D (toReq NP hNP (false, ad s, Word.zero w)).addr = m (ad s) := by
        rw [toReq_addr' NP hNP _ h0]; exact hD _
      have hiD : iD NP (toReq NP hNP (false, ad s, Word.zero w)) D = D := rfl
      have e := ih a (u s (m (ad s))) (b ++ [(m (ad s), S i)]) D m (i + 1) hD hA'
      simp only [List.map_cons, liftD, ievl, hv, hiD]
      refine ⟨?_, e.2.1, ?_, ?_⟩
      · rw [e.1]; simp [lexec, seg]
      · rw [e.2.2.1]; rfl
      · rw [e.2.2.2]; rfl
    | wr ad v u =>
      have h0 : ad s < NP := hA (true, ad s, v s) (by simp [lexec])
      have hA' : AddrRun NP p (u s) (Function.update m (ad s) (v s)) := fun q hq =>
        hA q (by simp [lexec, hq])
      have hv : D (toReq NP hNP (true, ad s, v s)).addr = m (ad s) := by
        rw [toReq_addr' NP hNP _ h0]; exact hD _
      have hD' : ∀ j : Fin NP, iD NP (toReq NP hNP (true, ad s, v s)) D j =
          Function.update m (ad s) (v s) j := by
        intro j
        have e1 : iD NP (toReq NP hNP (true, ad s, v s)) D = Function.update D ⟨ad s, h0⟩ (v s) := by
          unfold iD; rw [toReq_addr' NP hNP (true, ad s, v s) h0]; rfl
        rw [e1]
        by_cases hj : (j : ℕ) = ad s
        · have : j = ⟨ad s, h0⟩ := Fin.ext hj
          subst this; simp
        · rw [Function.update_of_ne (fun h => hj (by rw [h])), Function.update_of_ne hj]
          exact hD j
      have e := ih a (u s) (b ++ [(m (ad s), S i)]) (iD NP (toReq NP hNP (true, ad s, v s)) D)
        (Function.update m (ad s) (v s)) (i + 1) hD' hA'
      simp only [List.map_cons, liftD, ievl, hv]
      refine ⟨?_, e.2.1, ?_, ?_⟩
      · rw [e.1]; simp [lexec, seg]
      · rw [e.2.2.1]; rfl
      · rw [e.2.2.2]; rfl
theorem trs_seg (S : ℕ → Trace) : ∀ (p : List (LIns (DS w) w)) (s : DS w) (m : Mem w) (i : ℕ),
    trs (seg S p s m i) = ((List.range (Dict.cnt p)).map fun k => S (i + k)).flatten := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons ins p ih =>
    intro s m i
    cases ins with
    | up u => exact ih _ _ _
    | rd ad u =>
      simp only [seg, trs, List.map_cons, List.flatten_cons, Dict.cnt, List.range_succ_eq_map,
        List.map_map]
      have := ih (u s (m (ad s))) m (i + 1)
      simp only [trs] at this
      rw [this]
      simp only [Nat.add_zero, Function.comp_def]
      congr 2
      exact List.map_congr_left fun k _ => by congr 1; omega
    | wr ad v u =>
      simp only [seg, trs, List.map_cons, List.flatten_cons, Dict.cnt, List.range_succ_eq_map,
        List.map_map]
      have := ih (u s) (Function.update m (ad s) (v s)) (i + 1)
      simp only [trs] at this
      rw [this]
      simp only [Nat.add_zero, Function.comp_def]
      congr 2
      exact List.map_congr_left fun k _ => by congr 1; omega
variable (bP SpP : ℕ)
theorem ievl_dopProg (S : ℕ → Trace) (p : List (LIns (DS w) w)) (C : ℕ) (x : CS w) (D : Fin NP → Word w)
    (m : Mem w) (i : ℕ) (hD : ∀ j : Fin NP, D j = m j) (hA : AddrRun NP p (startU x).2.1 m) :
    (ievl NP hNP (dopProg bP SpP p C) x D S i).1 =
      finD bP SpP p C (x.1, (lexec p (startU x).2.1 m).1, seg S p (startU x).2.1 m i) ∧
    (∀ j : Fin NP, (ievl NP hNP (dopProg bP SpP p C) x D S i).2.1 j = (lexec p (startU x).2.1 m).2.1 j) ∧
    (ievl NP hNP (dopProg bP SpP p C) x D S i).2.2.1 = seg S p (startU x).2.1 m i ∧
    (ievl NP hNP (dopProg bP SpP p C) x D S i).2.2.2 = (lexec p (startU x).2.1 m).2.2 := by
  have e := ievl_liftD NP hNP S p (startU x).1 (startU x).2.1 [] D m i hD hA
  simp only [dopProg, ievl_up]
  rw [ievl_append_full]
  have hs : startU x = ((startU x).1, (startU x).2.1, []) := rfl
  rw [hs, e.1]
  simp only [ievl, List.nil_append, List.append_nil]
  exact ⟨rfl, e.2.1, e.2.2.1, e.2.2.2⟩
theorem finD_ok (p : List (LIns (DS w) w)) (C : ℕ) (rh : Regs w 1021) (mh : Mem w) (t : Trace)
    (s : DS w) (hs : Hist w) (hg : gok SpP C (gcnt rh) hs = true) :
    finD bP SpP p C (some (rh, mh, t), s, hs) = (some (dctl p rh hs, mh, t ++ relT bP (trs hs)), s, hs) := by
  simp only [finD, if_pos hg]
theorem getDS_dctl_seg (hw : 1 ≤ w) (S : ℕ → Trace) (p : List (LIns (DS w) w)) (rh : Regs w 1021)
    (m : Mem w) (i : ℕ) (hB : AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) p (getDS rh)) :
    getDS (dctl p rh (seg S p (getDS rh) m i)) = (lexec p (getDS rh) m).1 := by
  rw [Flat.getDS_dctl hw p rh _ hB]
  have := aexec_seg S p (getDS rh) m i []
  rw [List.append_nil] at this
  rw [this]
end dprog
end Headline.WIdealD
end
section
set_option autoImplicit false
namespace Headline.WSeg
open OblivRAM Headline.WOram Headline.WIdeal Headline.WSim Headline.PRun Headline.PForm Headline.PProc Headline.WIdealD
variable {w K m₁ m₂ : ℕ}
section cfg
variable (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
theorem cstep_append (p q : List (PIns (MS w) w)) (x : CSt w NP) :
    cstep NP hNP S (p ++ q) x = cstep NP hNP S q (cstep NP hNP S p x) := by
  simp only [cstep]
  rw [ievl_append_full, cntQ_append, Nat.add_assoc]
theorem cstep_nil (x : CSt w NP) : cstep NP hNP S [] x = x := by
  simp [cstep, ievl, cntQ]
theorem cstep_up (u : MS w → MS w) (p : List (PIns (MS w) w)) (x : CSt w NP) :
    cstep NP hNP S (PIns.up u :: p) x = cstep NP hNP S p (u x.1, x.2.1, x.2.2) := by
  simp only [cstep, ievl_up, cntQ]
theorem cacc_eq {V : ℕ → Type} (prog : ∀ c, V c → List (PIns (CS w) w)) {NL : ℕ}
    (A : Adversary w NL) (c : ℕ) (a : V c) (x : CSt w NP) :
    cacc NP hNP prog A S c a x =
      cstep NP hNP S (PIns.up (reqU A) :: ((prog c a).map liftH ++ [PIns.up (endU c)])) x := by
  rw [cstep_up, cstep_append]
  simp only [cstep, cacc, ievl, cntQ, cntQ_liftH, Nat.add_zero]
end cfg
section seg
variable (P : WPar w K m₁ m₂) (O : Oracle w) (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
def SegSim {V : Type} (lw : List (Ev P.Lab)) (ν : PMF V) (prog : V → List (PIns (MS w) w))
    (R R' : P.St → CSt w NP → Prop) : Prop :=
  ∀ ω x, R ω x → ¬ Bad P ω → ∀ {β γ : Type} (f : P.St → PMF β) (g : CSt w NP → PMF γ) (b : β) (c : γ),
    (∀ ω' x', R' ω' x' → ¬ Bad P ω' → f ω' b ≤ g x' c) → (∀ ω', Bad P ω' → f ω' b = 0) →
      ((runF P 0 O lw ω).bind f) b ≤ (ν.bind fun v => g (cstep NP hNP S (prog v) x)) c
theorem bad_runF (l : List (Ev P.Lab)) (ω : P.St) (hb : Bad P ω) :
    ∀ ω' ∈ (runF P 0 O l ω).support, Bad P ω' := by
  intro ω' h
  rcases hb with hd | hf
  · exact Or.inl (runF_dead P 0 O l ω hd ω' h)
  · exact Or.inr (runF_flag P 0 O l ω hf ω' h)
theorem bind_zero_of_bad {β : Type} (l : List (Ev P.Lab)) (f : P.St → PMF β) (b : β)
    (hf : ∀ ω', Bad P ω' → f ω' b = 0) (ω : P.St) (hb : Bad P ω) : ((runF P 0 O l ω).bind f) b = 0 := by
  rw [PMF.bind_apply]
  refine ENNReal.tsum_eq_zero.2 fun ω' => ?_
  by_cases h : ω' ∈ (runF P 0 O l ω).support
  · rw [hf ω' (bad_runF P O l ω hb ω' h), mul_zero]
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 h, zero_mul]
theorem SegSim.comp {V₁ V₂ : Type} {l₁ l₂ : List (Ev P.Lab)} {ν₁ : PMF V₁} {ν₂ : PMF V₂}
    {p₁ : V₁ → List (PIns (MS w) w)} {p₂ : V₂ → List (PIns (MS w) w)} {R₀ R₁ R₂ : P.St → CSt w NP → Prop}
    (h₁ : SegSim P O NP hNP S l₁ ν₁ p₁ R₀ R₁) (h₂ : SegSim P O NP hNP S l₂ ν₂ p₂ R₁ R₂) :
    SegSim P O NP hNP S (l₁ ++ l₂) (ν₁.bind fun a => ν₂.map fun b => (a, b)) (fun v => p₁ v.1 ++ p₂ v.2)
      R₀ R₂ := by
  intro ω x hR hb β γ f g b c hfg hbad
  rw [runF_append, PMF.bind_bind, PMF.bind_bind]
  have e : ∀ a, (ν₂.map fun b => (a, b)).bind (fun v => g (cstep NP hNP S (p₁ v.1 ++ p₂ v.2) x)) =
      ν₂.bind fun v => g (cstep NP hNP S (p₂ v) (cstep NP hNP S (p₁ a) x)) := by
    intro a
    rw [PMF.bind_map]
    congr 1; funext v
    simp only [Function.comp, cstep_append]
  simp_rw [e]
  refine h₁ ω x hR hb (fun ω₁ => (runF P 0 O l₂ ω₁).bind f)
    (fun x₁ => ν₂.bind fun v => g (cstep NP hNP S (p₂ v) x₁)) b c
    (fun ω₁ x₁ hR₁ hb₁ => h₂ ω₁ x₁ hR₁ hb₁ f g b c hfg hbad) ?_
  intro ω₁ hb₁
  exact bind_zero_of_bad P O l₂ f b hbad ω₁ hb₁
theorem SegSim.nil {R : P.St → CSt w NP → Prop} :
    SegSim P O NP hNP S [] (PMF.pure ()) (fun _ => []) R R := by
  intro ω x hR hb β γ f g b c hfg _
  simp only [runF, PMF.pure_bind, cstep_nil]
  exact hfg ω x hR hb
theorem SegSim.mono {V : Type} {lw : List (Ev P.Lab)} {ν : PMF V} {prog : V → List (PIns (MS w) w)}
    {R R' Q Q' : P.St → CSt w NP → Prop} (h : SegSim P O NP hNP S lw ν prog R R')
    (hQ : ∀ ω x, Q ω x → ¬ Bad P ω → R ω x) (hQ' : ∀ ω x, R' ω x → ¬ Bad P ω → Q' ω x) :
    SegSim P O NP hNP S lw ν prog Q Q' := by
  intro ω x hR hb β γ f g b c hfg hbad
  exact h ω x (hQ ω x hR hb) hb f g b c (fun ω' x' h' hb' => hfg ω' x' (hQ' ω' x' h' hb') hb') hbad
theorem SegSim.of_map {V U : Type} (lw : List (Ev P.Lab)) (ν : PMF V) (prog : V → List (PIns (MS w) w))
    (R R' : P.St → CSt w NP → Prop) (μ : PMF U) (fw : P.St → U → P.St) (ψ : P.St → CSt w NP → U → V)
    (hlaw : ∀ ω x, R ω x → ¬ Bad P ω → runF P 0 O lw ω = μ.map (fw ω))
    (hψ : ∀ ω x, R ω x → ¬ Bad P ω → μ.map (ψ ω x) = ν)
    (hrel : ∀ ω x, R ω x → ¬ Bad P ω → ∀ u ∈ μ.support,
      Bad P (fw ω u) ∨ R' (fw ω u) (cstep NP hNP S (prog (ψ ω x u)) x)) :
    SegSim P O NP hNP S lw ν prog R R' := by
  intro ω x hR hb β γ f g b c hfg hbad
  rw [hlaw ω x hR hb, PMF.bind_map]
  refine bind_le_of_map μ (ψ ω x) ν (hψ ω x hR hb) _ _ b c fun u hu => ?_
  rcases hrel ω x hR hb u hu with h1 | h1
  · simp only [Function.comp]; rw [hbad _ h1]; exact zero_le
  · by_cases h2 : Bad P (fw ω u)
    · simp only [Function.comp]; rw [hbad _ h2]; exact zero_le
    · exact hfg _ _ h1 h2
theorem SegSim.of_det {V : Type} (lw : List (Ev P.Lab)) (v₀ : V) (prog : V → List (PIns (MS w) w))
    (R R' : P.St → CSt w NP → Prop) (fw : P.St → P.St)
    (hlaw : ∀ ω x, R ω x → ¬ Bad P ω → runF P 0 O lw ω = PMF.pure (fw ω))
    (hrel : ∀ ω x, R ω x → ¬ Bad P ω → Bad P (fw ω) ∨ R' (fw ω) (cstep NP hNP S (prog v₀) x)) :
    SegSim P O NP hNP S lw (PMF.pure v₀) prog R R' :=
  SegSim.of_map P O NP hNP S lw (PMF.pure v₀) prog R R' (PMF.pure ()) (fun ω _ => fw ω) (fun _ _ _ => v₀)
    (fun ω x h hb => by rw [hlaw ω x h hb, PMF.pure_map])
    (fun _ _ _ _ => PMF.pure_map _ _)
    (fun ω x h hb u _ => hrel ω x h hb)
end seg
section step
variable (P : WPar w K m₁ m₂) (O : Oracle w) (NP : ℕ) (hNP : 0 < NP) {V : ℕ → Type}
  (ν : ∀ c, PMF (V c)) (prog : ∀ c, V c → List (PIns (CS w) w)) {NL : ℕ} (A : Adversary w NL)
  (S : ℕ → Trace) (accW : ℕ → List (Ev P.Lab)) (Rel : ℕ → P.St → CSt w NP → Prop)
theorem stepRel_of_seg (c : ℕ)
    (h : SegSim P O NP hNP S (accW c) (ν c)
      (fun a => PIns.up (reqU A) :: ((prog c a).map liftH ++ [PIns.up (endU c)])) (Rel c) (Rel (c + 1))) :
    StepRel P O NP hNP ν prog A S accW Rel c := by
  intro ω x hR hb f g hh hfg hbad
  have e : ∀ a, g (cacc NP hNP prog A S c a x) =
      g (cstep NP hNP S (PIns.up (reqU A) :: ((prog c a).map liftH ++ [PIns.up (endU c)])) x) :=
    fun a => by rw [cacc_eq]
  simp_rw [e]
  exact h ω x hR hb f g (some (hh, false)) (some hh) hfg hbad
end step
end Headline.WSeg
end
section
set_option autoImplicit false
namespace Headline.WAccF
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall Headline.Access Headline.PRun Headline.WOram Headline.WIdeal Headline.WSim Headline.WSeg Headline.WSched
variable {w K m₁ m₂ : ℕ}
section more
variable (P : WPar w K m₁ m₂) (O : Oracle w) (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
theorem SegSim.of_map_draw {V U : Type} {lw : List (Ev P.Lab)} {ν : PMF U} (e : U → V)
    {prog : V → List (PIns (MS w) w)} {R R' : P.St → CSt w NP → Prop}
    (h : SegSim P O NP hNP S lw ν (fun u => prog (e u)) R R') :
    SegSim P O NP hNP S lw (ν.map e) prog R R' := by
  intro ω x hR hb β γ f g b c hfg hbad
  rw [PMF.bind_map]
  exact h ω x hR hb f g b c hfg hbad
theorem SegSim.det_left {V : Type} {l₁ l₂ : List (Ev P.Lab)} {ν : PMF V} {p₁ : List (PIns (MS w) w)}
    {p₂ : V → List (PIns (MS w) w)} {R₀ R₁ R₂ : P.St → CSt w NP → Prop}
    (h₁ : SegSim P O NP hNP S l₁ (PMF.pure ()) (fun _ => p₁) R₀ R₁) (h₂ : SegSim P O NP hNP S l₂ ν p₂ R₁ R₂) :
    SegSim P O NP hNP S (l₁ ++ l₂) ν (fun v => p₁ ++ p₂ v) R₀ R₂ := by
  have h := SegSim.comp P O NP hNP S h₁ h₂
  have e : ((PMF.pure ()).bind fun a => ν.map fun b => (a, b)) = ν.map fun b => ((), b) := by
    rw [PMF.pure_bind]
  rw [e] at h
  intro ω x hR hb β γ f g b c hfg hbad
  have := h ω x hR hb f g b c hfg hbad
  rw [PMF.bind_map] at this
  exact this
theorem SegSim.det_right {V : Type} {l₁ l₂ : List (Ev P.Lab)} {ν : PMF V} {p₁ : V → List (PIns (MS w) w)}
    {p₂ : List (PIns (MS w) w)} {R₀ R₁ R₂ : P.St → CSt w NP → Prop}
    (h₁ : SegSim P O NP hNP S l₁ ν p₁ R₀ R₁) (h₂ : SegSim P O NP hNP S l₂ (PMF.pure ()) (fun _ => p₂) R₁ R₂) :
    SegSim P O NP hNP S (l₁ ++ l₂) ν (fun v => p₁ v ++ p₂) R₀ R₂ := by
  have h := SegSim.comp P O NP hNP S h₁ h₂
  have e : (ν.bind fun a => (PMF.pure ()).map fun b => (a, b)) = ν.map fun a => (a, ()) := by
    simp only [PMF.pure_map]; rfl
  rw [e] at h
  intro ω x hR hb β γ f g b c hfg hbad
  have := h ω x hR hb f g b c hfg hbad
  rw [PMF.bind_map] at this
  exact this
theorem SegSim.congr_prog {V : Type} {l : List (Ev P.Lab)} {ν : PMF V} {prog prog' : V → List (PIns (MS w) w)}
    {R R' : P.St → CSt w NP → Prop} (e : ∀ v, prog v = prog' v) (h : SegSim P O NP hNP S l ν prog R R') :
    SegSim P O NP hNP S l ν prog' R R' := by
  have : prog = prog' := funext e
  exact this ▸ h
end more
section loop
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
noncomputable abbrev chainD (n : ℕ) :=
  PFormD.chain a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (I3 c) (sLev a O hw fC hLw hcC c) .spl (qi_I3 a c _)
    (pfD_sLev a O hw fP fC hLw hcC c hlay) n
end loop
section acc
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
  (hdue : a.due (c + 1) = false)
noncomputable def preA : List (PIns (CS w) w) :=
  [PIns.up (detU fun r m => (entU r, m, []))] ++
    (dopProg a.baseP a.SpP (a.pL c) (a.CP c) ++
      ([PIns.up (detU fun r m => (lkU r, m, []))] ++
        [PIns.up (detU fun r m => (spU (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))]))
noncomputable def postB : List (PIns (CS w) w) :=
  [PIns.up (detU fun r m => (lvU a r, m, []))] ++
    ([PIns.up (detU fun r m => (riU (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))] ++
      (dopProg a.baseP a.SpP (a.pI c) (a.CP c) ++
        ([PIns.up (detU fun r m => (finU r, m, []))] ++
          ([PIns.up (detU fun r m => (dueU a r, m, []))] ++ [PIns.up (detU fun r m => (ansU r, m, []))]))))
noncomputable def embF (u : (chainD a O hw fP fC hLw hcC c hlay a.L).V) :
    (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue).V :=
  (((), ((), ((), ((), ((u, ()), ((), ((), ()))))))), ((), ()))
theorem accF_prog (u : (chainD a O hw fP fC hLw hcC c hlay a.L).V) :
    (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue).prog
        (embF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue u) =
      preA a c ++ ((chainD a O hw fP fC hLw hcC c hlay a.L).prog u ++ postB a c) := by
  have e1 : (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue).prog
        (embF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue u) =
      ([PIns.up (detU fun r m => (entU r, m, []))] ++
        (dopProg a.baseP a.SpP (a.pL c) (a.CP c) ++
          ([PIns.up (detU fun r m => (lkU r, m, []))] ++
            ([PIns.up (detU fun r m => (spU (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))] ++
              ((pfD_sLoop a O hw fP fC hLw hcC c hlay).prog (u, ()) ++
                ([PIns.up (detU fun r m => (riU (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))] ++
                  (dopProg a.baseP a.SpP (a.pI c) (a.CP c) ++
                    [PIns.up (detU fun r m => (finU r, m, []))])))))) ++
      ([PIns.up (detU fun r m => (dueU a r, m, []))] ++ [PIns.up (detU fun r m => (ansU r, m, []))])) := rfl
  have e2 : (pfD_sLoop a O hw fP fC hLw hcC c hlay).prog (u, ()) =
      (chainD a O hw fP fC hLw hcC c hlay a.L).prog u ++ [PIns.up (detU fun r m => (lvU a r, m, []))] := rfl
  rw [e1, e2]
  simp only [preA, postB, List.append_assoc]
noncomputable def cp {α β : Type} (μ : PMF α) (ν : PMF β) : PMF (α × β) := μ.bind fun a => ν.map fun b => (a, b)
theorem cp_pure_left {α β : Type} (x : α) (ν : PMF β) : cp (PMF.pure x) ν = ν.map fun b => (x, b) := by
  simp only [cp, PMF.pure_bind]
theorem cp_pure_right {α β : Type} (μ : PMF α) (y : β) : cp μ (PMF.pure y) = μ.map fun a => (a, y) := by
  simp only [cp, PMF.pure_map]; rfl
theorem accF_ν :
    (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue).ν =
      (chainD a O hw fP fC hLw hcC c hlay a.L).ν.map (embF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue) := by
  have e : (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue).ν =
      cp (cp (PMF.pure ()) (cp (PMF.pure ()) (cp (PMF.pure ()) (cp (PMF.pure ())
        (cp (cp (chainD a O hw fP fC hLw hcC c hlay a.L).ν (PMF.pure ()))
          (cp (PMF.pure ()) (cp (PMF.pure ()) (PMF.pure ())))))))) (cp (PMF.pure ()) (PMF.pure ())) := rfl
  rw [e]
  simp only [cp_pure_left, cp_pure_right, PMF.map_comp, PMF.pure_map]
  rfl
end acc
end Headline.WAccF
end
section
set_option autoImplicit false
namespace Headline.WDoom
open OblivRAM OblivHT OblivHT2 Headline.WOram Headline.WSim Headline.WSeg Headline.WIdeal Headline.PProc Headline.PRun
variable {w K m₁ m₂ : ℕ}
section doom
variable (P : WPar w K m₁ m₂) (O : Oracle w)
theorem doom_append (l₁ l₂ : List (Ev P.Lab)) (ω : P.St) :
    Doom P O (l₁ ++ l₂) ω ↔ ∀ ω' ∈ (runF P 0 O l₁ ω).support, Doom P O l₂ ω' := by
  simp only [Doom, runF_append, PMF.mem_support_bind_iff]
  constructor
  · intro h ω' h1 ω'' h2; exact h ω'' ⟨ω', h1, h2⟩
  · rintro h ω'' ⟨ω', h1, h2⟩; exact h ω' h1 ω'' h2
theorem bad_doom (l : List (Ev P.Lab)) (ω : P.St) (hb : Bad P ω) : Doom P O l ω :=
  bad_runF P O l ω hb
variable (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
theorem SegSim.or_doom {V : Type} (lw l : List (Ev P.Lab)) (ν : PMF V) (prog : V → List (PIns (MS w) w))
    (G R' : P.St → CSt w NP → Prop) (h : SegSim P O NP hNP S lw ν prog G R')
    (hR' : ∀ ω x, Doom P O l ω → R' ω x) :
    SegSim P O NP hNP S lw ν prog (fun ω x => Doom P O (lw ++ l) ω ∨ G ω x) R' := by
  intro ω x hR hb β γ f g b c hfg hbad
  rcases hR with hd | hg
  ·
    have hd' := (doom_append P O lw l ω).1 hd
    have key : ∀ ω' ∈ (runF P 0 O lw ω).support, ∀ v, f ω' b ≤ g (cstep NP hNP S (prog v) x) c := by
      intro ω' h' v
      by_cases hb' : Bad P ω'
      · rw [hbad ω' hb']; exact zero_le
      · exact hfg ω' _ (hR' ω' _ (hd' ω' h')) hb'
    rw [PMF.bind_apply, PMF.bind_apply]
    calc ∑' ω', (runF P 0 O lw ω) ω' * f ω' b
        ≤ ∑' ω', (runF P 0 O lw ω) ω' * ⨅ v ∈ ν.support, g (cstep NP hNP S (prog v) x) c := by
          refine ENNReal.tsum_le_tsum fun ω' => ?_
          by_cases h' : ω' ∈ (runF P 0 O lw ω).support
          · gcongr; exact le_iInf₂ fun v _ => key ω' h' v
          · rw [PMF.apply_eq_zero_iff _ _ |>.2 h', zero_mul, zero_mul]
      _ = ⨅ v ∈ ν.support, g (cstep NP hNP S (prog v) x) c := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' v, ν v * g (cstep NP hNP S (prog v) x) c := by
          calc (⨅ v ∈ ν.support, g (cstep NP hNP S (prog v) x) c)
              = ∑' v, ν v * ⨅ v ∈ ν.support, g (cstep NP hNP S (prog v) x) c := by
                rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            _ ≤ ∑' v, ν v * g (cstep NP hNP S (prog v) x) c := by
                refine ENNReal.tsum_le_tsum fun v => ?_
                by_cases hv : v ∈ ν.support
                · gcongr; exact iInf₂_le v hv
                · rw [PMF.apply_eq_zero_iff _ _ |>.2 hv, zero_mul, zero_mul]
  · exact h ω x hg hb f g b c hfg hbad
end doom
section badx
variable (P : WPar w K m₁ m₂) (O : Oracle w)
def BadXI (X : ℕ) (ω : P.St) : Prop :=
  Bad P ω ∨ ∃ x, ω.sl X = .real x ∧ badX (ω.gl X) x.S₁ x.S₂ = true
theorem rep_append (L : List (Option (Word w))) (q : Option (Word w)) (h : rep L = true) :
    rep (L ++ [q]) = true := by
  simp only [rep, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  intro hn
  apply h
  rw [List.filter_append] at hn
  exact hn.sublist (List.sublist_append_left _ _)
theorem badX_append (L : List (Option (Word w))) (q : Option (Word w)) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) (h : badX L S₁ S₂ = true) : badX (L ++ [q]) S₁ S₂ = true := by
  unfold badX at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (rep_append L q h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
theorem mkX_own (X : ℕ) (ω : P.St) : mkX P X ω (ω.gl X) (ω.sl X) = ω := by
  cases ω
  simp only [mkX, Function.update_eq_self]
theorem stepF_badXI {X : ℕ} (hX : 0 < X) (e : Ev P.Lab) (hb : e ≠ .bld X) (he : e ≠ .ext X)
    (ω : P.St) (h : BadXI P X ω) : ∀ ω' ∈ (stepF P 0 O e ω).support, BadXI P X ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hbx⟩
  · rcases hB with hd | hf
    · exact Or.inl (Or.inl (stepF_dead P 0 O e ω hd ω' hω'))
    · exact Or.inl (Or.inr (stepF_flag P 0 O e ω hf ω' hω'))
  by_cases hoff : e.off X
  · rw [← mkX_own P X ω, stepF_frame P 0 O X e hoff, PMF.support_map] at hω'
    obtain ⟨ω'', -, rfl⟩ := hω'
    refine Or.inr ⟨x, ?_, ?_⟩
    · rw [mkX_sl_self, hsl]
    · rw [mkX_gl_self]; exact hbx
  ·
    cases e with
    | env l => exact absurd trivial hoff
    | mrg i => exact absurd trivial hoff
    | bld i => exact absurd (by intro h; exact hb (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | ext i => exact absurd (by intro h; exact he (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | lk i =>
      have hi : i = X := by simpa [Ev.off] using hoff
      subst hi
      rw [stepF, PMF.support_map] at hω'
      obtain ⟨o, ho, rfl⟩ := hω'
      simp only [stepN, lkS, if_neg (show ¬ i ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
      obtain ⟨o', -, rfl⟩ := ho
      rcases o' with _ | ⟨r', mem', tr⟩
      · exact Or.inl (Or.inl rfl)
      · refine Or.inr ⟨⟨x.tb, x.S₁, x.S₂, r', mem',
          x.h ++ [(combAnswer x.S₁ x.S₂ (gq P i ω) (answer r'), tr)]⟩, ?_, ?_⟩
        · show (lkR P i ω x r' mem' tr).sl i = _
          simp only [lkR, Function.update_self]
        · show badX ((lkR P i ω x r' mem' tr).gl i) x.S₁ x.S₂ = true
          simp only [lkR, Function.update_self]
          exact badX_append _ _ _ _ hbx
theorem stepF_ext_bad {X : ℕ} (hX : 0 < X) (ω : P.St) (h : BadXI P X ω) :
    ∀ ω' ∈ (stepF P 0 O (.ext X) ω).support, Bad P ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hbx⟩
  · rcases hB with hd | hf
    · exact Or.inl (stepF_dead P 0 O _ ω hd ω' hω')
    · exact Or.inr (stepF_flag P 0 O _ ω hf ω' hω')
  rw [stepF, PMF.support_map] at hω'
  obtain ⟨o, ho, rfl⟩ := hω'
  simp only [stepN, extS, if_neg (show ¬ X ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
  obtain ⟨o', -, rfl⟩ := ho
  rcases o' with _ | ⟨r3, mem3, te⟩
  · exact Or.inl rfl
  · refine Or.inr ?_
    show (finW P X ω _).flag = true
    simp only [finW, hbx, Bool.or_true]
theorem runF_badXI {X : ℕ} (hX : 0 < X) : ∀ (l : List (Ev P.Lab)), (∀ e ∈ l, e ≠ .bld X ∧ e ≠ .ext X) →
    ∀ ω, BadXI P X ω → ∀ ω' ∈ (runF P 0 O l ω).support, BadXI P X ω'
  | [], _, ω, h, ω', hω' => by
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at hω'; subst hω'; exact h
  | e :: l, hl, ω, h, ω', hω' => by
    rw [runF, PMF.mem_support_bind_iff] at hω'
    obtain ⟨ω1, h1, h2⟩ := hω'
    have he := hl e (List.mem_cons_self ..)
    exact runF_badXI hX l (fun e' h' => hl e' (List.mem_cons_of_mem _ h')) ω1
      (stepF_badXI P O hX e he.1 he.2 ω h ω1 h1) ω' h2
theorem doom_badX {X : ℕ} (hX : 0 < X) (l₁ l₂ : List (Ev P.Lab))
    (hl : ∀ e ∈ l₁, e ≠ .bld X ∧ e ≠ .ext X) (ω : P.St) (h : BadXI P X ω) :
    Doom P O (l₁ ++ Ev.ext X :: l₂) ω := by
  refine (doom_append P O l₁ _ ω).2 fun ω1 h1 => ?_
  have h1' := runF_badXI P O hX l₁ hl ω h ω1 h1
  refine (doom_append P O [Ev.ext X] l₂ ω1).2 fun ω2 h2 => ?_
  have hb : Bad P ω2 := by
    rw [runF, PMF.mem_support_bind_iff] at h2
    obtain ⟨ω3, h3, h4⟩ := h2
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h4
    rw [h4]
    exact stepF_ext_bad P O hX ω1 h1' ω3 h3
  exact bad_doom P O l₂ ω2 hb
end badx
section chainL
open OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall Headline.Access Headline.PRun Headline.WAccF Headline.WSched
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (P : WPar w K m₁ m₂) (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
  (lw : ℕ → List (Ev P.Lab)) (Rl : ℕ → P.St → CSt w NP → Prop)
theorem segSim_chainL (N : ℕ)
    (hlev : ∀ j < N, SegSim P O NP hNP S (lw j) (pfD_sLev a O hw fP fC hLw hcC c hlay j).ν
      (fun u => ((pfD_sLev a O hw fP fC hLw hcC c hlay j).prog u).map liftH) (Rl j) (Rl (j + 1))) :
    ∀ n ≤ N, SegSim P O NP hNP S ((List.range n).flatMap lw) (chainD a O hw fP fC hLw hcC c hlay n).ν
      (fun u => ((chainD a O hw fP fC hLw hcC c hlay n).prog u).map liftH) (Rl 0) (Rl n)
  | 0, _ => SegSim.nil P O NP hNP S (R := Rl 0)
  | n + 1, hn => by
    have h := SegSim.comp P O NP hNP S (segSim_chainL N hlev n (by omega)) (hlev n (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine SegSim.congr_prog P O NP hNP S (fun v => ?_) h
    show ((chainD a O hw fP fC hLw hcC c hlay n).prog v.1).map liftH ++
        ((pfD_sLev a O hw fP fC hLw hcC c hlay n).prog v.2).map liftH =
      ((chainD a O hw fP fC hLw hcC c hlay n).prog v.1 ++ (pfD_sLev a O hw fP fC hLw hcC c hlay n).prog v.2).map liftH
    rw [List.map_append]
end chainL
section accL
open OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall Headline.Access Headline.PRun Headline.WAccF Headline.WSched
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
  (hdue : a.due (c + 1) = false)
  (P : WPar w K m₁ m₂) (NP : ℕ) (hNP : 0 < NP) {NL : ℕ} (A : OblivRAM.Adversary w NL) (S : ℕ → Trace)
  (G : Glue P.Lab) (P0 T KL : ℕ) (R₀ R₁ : P.St → CSt w NP → Prop) (Rl : ℕ → P.St → CSt w NP → Prop)
theorem segSim_accFL (hKL : KL = a.L) (hrbd : rbd P0 G T c = [])
    (hA : SegSim P O NP hNP S (envs (G.ga c)) (PMF.pure ()) (fun _ => PIns.up (reqU A) :: (preA a c).map liftH)
      R₀ (Rl 0))
    (hB : ∀ j < a.L, SegSim P O NP hNP S (lvl P0 KL G T c j) (pfD_sLev a O hw fP fC hLw hcC c hlay j).ν
      (fun u => ((pfD_sLev a O hw fP fC hLw hcC c hlay j).prog u).map liftH) (Rl j) (Rl (j + 1)))
    (hC : SegSim P O NP hNP S (envs (G.gb c)) (PMF.pure ())
      (fun _ => (postB a c).map liftH ++ [PIns.up (endU c)]) (Rl a.L) R₁) :
    SegSim P O NP hNP S (acc P0 KL G T c) (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue).ν
      (fun v => PIns.up (reqU A) :: (((pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue).prog v).map
        liftH ++ [PIns.up (endU c)])) R₀ R₁ := by
  rw [accF_ν]
  refine SegSim.of_map_draw P O NP hNP S _ ?_
  have hL := segSim_chainL a O hw fP fC hLw hcC c hlay P NP hNP S (lvl P0 KL G T c) Rl a.L hB a.L le_rfl
  have h1 := SegSim.det_right P O NP hNP S (SegSim.det_left P O NP hNP S hA hL) hC
  have el : acc P0 KL G T c = envs (G.ga c) ++ (List.range a.L).flatMap (lvl P0 KL G T c) ++ envs (G.gb c) := by
    simp only [acc, lks, hrbd, List.append_nil, hKL]
  rw [el]
  refine SegSim.congr_prog P O NP hNP S (fun u => ?_) h1
  rw [accF_prog]
  simp only [List.map_append, List.cons_append, List.append_assoc]
end accL
section famL
open OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall Headline.Access Headline.PRun Headline.WAccF Headline.WSched Headline.Rebuild
variable (a : APar w) (p : RPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HL : ∀ c, a.due c = true → RLay a p c) (O : Oracle w)
  (P : WPar w K m₁ m₂) {NL : ℕ} (A : OblivRAM.Adversary w NL) (S : ℕ → Trace) (G : Glue P.Lab) (P0 T KL : ℕ)
  (Rel : ℕ → P.St → CSt w a.NP → Prop) (Rl : ℕ → P.St → CSt w a.NP → Prop)
theorem stepRel_noRebL (c : ℕ) (h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)))
    (hd : ¬ a.due (c + 1) = true) (hKL : KL = a.L) (hrbd : rbd P0 G T c = [])
    (hA : SegSim P O a.NP a.hNP S (envs (G.ga c)) (PMF.pure ())
      (fun _ => PIns.up (reqU A) :: (preA (withR a p) c).map liftH) (Rel c) (Rl 0))
    (hB : ∀ j < a.L, SegSim P O a.NP a.hNP S (lvl P0 KL G T c j)
      (pfD_sLev (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hlay j).ν
      (fun u => ((pfD_sLev (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hlay j).prog u).map liftH) (Rl j) (Rl (j + 1)))
    (hC : SegSim P O a.NP a.hNP S (envs (G.gb c)) (PMF.pure ())
      (fun _ => (postB (withR a p) c).map liftH ++ [PIns.up (endU c)]) (Rl a.L) (Rel (c + 1))) :
    StepRel P O a.NP a.hNP (νAcc a p fP fB fE fC hdis hlay HL O) (progAcc a p fP fB fE fC hdis hlay HL O) A S
      (acc P0 KL G T) Rel c := by
  apply stepRel_of_seg
  refine accFam_dataF a p fP fB fE fC hdis hlay HL O c
    (fun V ν prog => SegSim P O a.NP a.hNP S (acc P0 KL G T c) ν
      (fun v => PIns.up (reqU A) :: ((prog v).map liftH ++ [PIns.up (endU c)])) (Rel c) (Rel (c + 1))) h hd ?_
  exact segSim_accFL (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hdis hlay h.1.hc h.1.hCP h.1.hlL h.1.hlI
    h.1.hIL h.1.hII _ P a.NP a.hNP A S G P0 T KL (Rel c) (Rel (c + 1)) Rl hKL hrbd hA hB hC
end famL
end Headline.WDoom
end
section
set_option autoImplicit false
namespace Headline.WReach
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.WOram Headline.WSim Headline.WDoom
variable {w K m₁ m₂ : ℕ}
section lk
variable {n : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
theorem lkX_len (a : OblivHT.Adversary w n) : ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h0 : LHist w)
    (r' : Regs w K) (m' : Mem w) (h : LHist w),
    some (r', m', h) ∈ (realLookupsX M fuel O a S₁ S₂ T r m h0).support → h.length = h0.length + T
  | 0, r, m, h0, r', m', h, hh => by
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at hh
    rw [hh.2.2]; rfl
  | T + 1, r, m, h0, r', m', h, hh => by
    simp only [realLookupsX, PMF.mem_support_bind_iff] at hh
    obtain ⟨o, -, ho⟩ := hh
    rcases o with _ | ⟨r1, m1, tr⟩
    · simp at ho
    · have := lkX_len a T r1 m1 _ r' m' h ho
      rw [this, List.length_append, List.length_singleton]; omega
theorem lkX_congr (a a' : OblivHT.Adversary w n) : ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h0 : LHist w),
    (∀ h : LHist w, h.length < h0.length + T → a.next h = a'.next h) →
    realLookupsX M fuel O a S₁ S₂ T r m h0 = realLookupsX M fuel O a' S₁ S₂ T r m h0
  | 0, _, _, _, _ => rfl
  | T + 1, r, m, h0, hq => by
    simp only [realLookupsX]
    rw [hq h0 (by omega)]
    congr 1; funext o
    rcases o with _ | ⟨r1, m1, tr⟩
    · rfl
    · exact lkX_congr a a' T r1 m1 _ fun h hh => hq h (by
        rw [List.length_append, List.length_singleton] at hh; omega)
theorem lkX_snoc (a : OblivHT.Adversary w n) : ∀ (T : ℕ) (r0 : Regs w K) (m0 : Mem w) (h0 : LHist w)
    (r : Regs w K) (m : Mem w) (h : LHist w) (r' : Regs w K) (m' : Mem w) (tr : Trace),
    some (r, m, h) ∈ (realLookupsX M fuel O a S₁ S₂ T r0 m0 h0).support →
    some (r', m', tr) ∈ (M.run O fuel (setIn r (lookupCmdX S₁ S₂ (a.next h))) m).support →
    some (r', m', h ++ [(combAnswer S₁ S₂ (a.next h) (answer r'), tr)]) ∈
      (realLookupsX M fuel O a S₁ S₂ (T + 1) r0 m0 h0).support
  | 0, r0, m0, h0, r, m, h, r', m', tr, h1, h2 => by
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    simp only [realLookupsX, PMF.mem_support_bind_iff]
    exact ⟨_, h2, by simp⟩
  | T + 1, r0, m0, h0, r, m, h, r', m', tr, h1, h2 => by
    rw [realLookupsX, PMF.mem_support_bind_iff] at h1
    obtain ⟨o, ho, h1⟩ := h1
    rcases o with _ | ⟨r1, m1, tr1⟩
    · simp at h1
    · rw [realLookupsX, PMF.mem_support_bind_iff]
      exact ⟨_, ho, lkX_snoc a T r1 m1 _ r m h r' m' tr h1 h2⟩
end lk
section reach
variable (P : WPar w K m₁ m₂) (O : Oracle w)
theorem reach_lk (X : ℕ) (x : WSys.XSt w K m₁ m₂) (hx : Reach P O X x) (q : Option (Word w))
    (r' : Regs w K) (mem' : Mem w) (tr : Trace)
    (h : some (r', mem', tr) ∈ ((P.M X).run O (P.fu X) (setIn x.r (lookupCmdX x.S₁ x.S₂ q)) x.mem).support) :
    Reach P O X ⟨x.tb, x.S₁, x.S₂, r', mem', x.h ++ [(combAnswer x.S₁ x.S₂ q (answer r'), tr)]⟩ := by
  obtain ⟨I, qs, r1, mem1, hb, h1, h2, hl⟩ := hx
  have hlen := lkX_len (P.M X) (P.fu X) O x.S₁ x.S₂ (advQ I qs) _ _ _ _ _ _ _ hl
  simp only [List.length_nil, Nat.zero_add] at hlen
  refine ⟨I, qs ++ [q], r1, mem1, hb, h1, h2, ?_⟩
  have hc : realLookupsX (P.M X) (P.fu X) O (advQ I qs) x.S₁ x.S₂ qs.length r1 mem1 [] =
      realLookupsX (P.M X) (P.fu X) O (advQ I (qs ++ [q])) x.S₁ x.S₂ qs.length r1 mem1 [] :=
    lkX_congr (P.M X) (P.fu X) O x.S₁ x.S₂ _ _ _ _ _ _ fun hh hl' => by
      simp only [advQ, List.length_nil, Nat.zero_add] at hl' ⊢
      rw [List.getD_append _ _ _ _ hl']
  rw [hc] at hl
  have hq : (advQ I (qs ++ [q])).next x.h = q := by
    simp only [advQ, hlen]
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  have := lkX_snoc (P.M X) (P.fu X) O x.S₁ x.S₂ (advQ I (qs ++ [q])) qs.length r1 mem1 [] x.r x.mem x.h
    r' mem' tr hl (by rw [hq]; exact h)
  rw [hq] at this
  simpa only [List.length_append, List.length_singleton] using this
theorem reach_cost {Cb Cl Ce : ℝ} {Sp : ℕ} (X : ℕ)
    (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp) (x : WSys.XSt w K m₁ m₂)
    (hx : Reach P O X x) (r3 : Regs w K) (mem3 : Mem w) (te : Trace)
    (h : some (r3, mem3, te) ∈ ((P.M X).run O (P.fu X) (setIn x.r extractCmd) x.mem).support) :
    (∀ p ∈ x.h, (p.2.length : ℝ) ≤ Cl) ∧
      (∀ e ∈ x.tb ++ x.h.flatMap (fun p => p.2) ++ te, e.2 < Sp) := by
  obtain ⟨I, qs, r1, mem1, hb, h1, h2, hl⟩ := hx
  have hs : some (x.tb, x.S₁, x.S₂, x.h, readArr (P.n X) mem3, te) ∈
      (realWithX m₁ m₂ (P.M X) (P.fu X) O (advQ I qs) qs.length 1).support := by
    simp only [realWithX, PMF.mem_support_bind_iff]
    refine ⟨some (r1, mem1, x.tb), by simpa [advQ] using hb, ?_⟩
    dsimp only
    rw [← h1, ← h2]
    simp only [PMF.mem_support_bind_iff]
    refine ⟨some (x.r, x.mem, x.h), hl, ?_⟩
    simp only [PMF.support_map, Set.mem_image]
    exact ⟨some (r3, mem3, te), h, rfl⟩
  have := hc O (advQ I qs) qs.length 1 _ hs
  exact ⟨this.2.1, this.2.2.2⟩
end reach
section doomc
variable (P : WPar w K m₁ m₂) (O : Oracle w) (X : ℕ) (Cl : ℝ) (Sp : ℕ)
def Over (x : WSys.XSt w K m₁ m₂) : Prop :=
  (∃ p ∈ x.h, Cl < (p.2.length : ℝ)) ∨ ∃ p ∈ x.h, ∃ e ∈ p.2, Sp ≤ e.2
def OverXI (ω : P.St) : Prop :=
  Bad P ω ∨ ∃ x, ω.sl X = .real x ∧ Reach P O X x ∧ Over Cl Sp x
theorem over_snoc (x : WSys.XSt w K m₁ m₂) (hx : Over Cl Sp x) (tb : Trace) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) (r : Regs w K) (mem : Mem w) (z : Option (Word w) × Trace) :
    Over Cl Sp (⟨tb, S₁, S₂, r, mem, x.h ++ [z]⟩ : WSys.XSt w K m₁ m₂) := by
  rcases hx with ⟨p, hp, h⟩ | ⟨p, hp, e, he, h⟩
  · exact Or.inl ⟨p, List.mem_append_left _ hp, h⟩
  · exact Or.inr ⟨p, List.mem_append_left _ hp, e, he, h⟩
theorem stepF_overXI (hX : 0 < X) (e : Ev P.Lab) (hb : e ≠ .bld X) (he : e ≠ .ext X)
    (ω : P.St) (h : OverXI P O X Cl Sp ω) : ∀ ω' ∈ (stepF P 0 O e ω).support, OverXI P O X Cl Sp ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hre, hov⟩
  · rcases hB with hd | hf
    · exact Or.inl (Or.inl (stepF_dead P 0 O e ω hd ω' hω'))
    · exact Or.inl (Or.inr (stepF_flag P 0 O e ω hf ω' hω'))
  by_cases hoff : e.off X
  · rw [← mkX_own P X ω, stepF_frame P 0 O X e hoff, PMF.support_map] at hω'
    obtain ⟨ω'', -, rfl⟩ := hω'
    exact Or.inr ⟨x, by rw [mkX_sl_self, hsl], hre, hov⟩
  · cases e with
    | env l => exact absurd trivial hoff
    | mrg i => exact absurd trivial hoff
    | bld i => exact absurd (by intro h; exact hb (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | ext i => exact absurd (by intro h; exact he (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | lk i =>
      have hi : i = X := by simpa [Ev.off] using hoff
      subst hi
      rw [stepF, PMF.support_map] at hω'
      obtain ⟨o, ho, rfl⟩ := hω'
      simp only [stepN, lkS, if_neg (show ¬ i ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      rcases o' with _ | ⟨r', mem', tr⟩
      · exact Or.inl (Or.inl rfl)
      · refine Or.inr ⟨⟨x.tb, x.S₁, x.S₂, r', mem',
          x.h ++ [(combAnswer x.S₁ x.S₂ (gq P i ω) (answer r'), tr)]⟩, ?_, ?_, ?_⟩
        · show (lkR P i ω x r' mem' tr).sl i = _
          simp only [lkR, Function.update_self]
        · exact reach_lk P O i x hre _ r' mem' tr ho'
        · exact over_snoc Cl Sp x hov _ _ _ _ _ _
theorem stepF_ext_overBad {Cb Ce : ℝ} (hX : 0 < X)
    (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp) (ω : P.St) (h : OverXI P O X Cl Sp ω) :
    ∀ ω' ∈ (stepF P 0 O (.ext X) ω).support, Bad P ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hre, hov⟩
  · rcases hB with hd | hf
    · exact Or.inl (stepF_dead P 0 O _ ω hd ω' hω')
    · exact Or.inr (stepF_flag P 0 O _ ω hf ω' hω')
  rw [stepF, PMF.support_map] at hω'
  obtain ⟨o, ho, rfl⟩ := hω'
  simp only [stepN, extS, if_neg (show ¬ X ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rcases o' with _ | ⟨r3, mem3, te⟩
  · exact Or.inl rfl
  · exfalso
    obtain ⟨hcl, hsp⟩ := reach_cost P O X hc x hre r3 mem3 te ho'
    rcases hov with ⟨p, hp, hlt⟩ | ⟨p, hp, e, he, hle⟩
    · exact absurd (hcl p hp) (not_le.2 hlt)
    · have := hsp e (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, he⟩)))
      omega
theorem runF_overXI (hX : 0 < X) : ∀ (l : List (Ev P.Lab)), (∀ e ∈ l, e ≠ .bld X ∧ e ≠ .ext X) →
    ∀ ω, OverXI P O X Cl Sp ω → ∀ ω' ∈ (runF P 0 O l ω).support, OverXI P O X Cl Sp ω'
  | [], _, ω, h, ω', hω' => by
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at hω'; subst hω'; exact h
  | e :: l, hl, ω, h, ω', hω' => by
    rw [runF, PMF.mem_support_bind_iff] at hω'
    obtain ⟨ω1, h1, h2⟩ := hω'
    have he := hl e (List.mem_cons_self ..)
    exact runF_overXI hX l (fun e' h' => hl e' (List.mem_cons_of_mem _ h')) ω1
      (stepF_overXI P O X Cl Sp hX e he.1 he.2 ω h ω1 h1) ω' h2
theorem doom_cost {Cb Ce : ℝ} (hX : 0 < X) (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp)
    (l₁ l₂ : List (Ev P.Lab)) (hl : ∀ e ∈ l₁, e ≠ .bld X ∧ e ≠ .ext X) (ω : P.St)
    (h : OverXI P O X Cl Sp ω) : Doom P O (l₁ ++ Ev.ext X :: l₂) ω := by
  refine (doom_append P O l₁ _ ω).2 fun ω1 h1 => ?_
  have h1' := runF_overXI P O X Cl Sp hX l₁ hl ω h ω1 h1
  refine (doom_append P O [Ev.ext X] l₂ ω1).2 fun ω2 h2 => ?_
  have hb : Bad P ω2 := by
    rw [runF, PMF.mem_support_bind_iff] at h2
    obtain ⟨ω3, h3, h4⟩ := h2
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h4
    rw [h4]
    exact stepF_ext_overBad P O X Cl Sp hX hc ω1 h1' ω3 h3
  exact bad_doom P O l₂ ω2 hb
end doomc
end Headline.WReach
end
section
set_option autoImplicit false
namespace Headline.WOL
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.WOram Headline.WInst Headline.WSched Headline.Access Headline.DView CombX.Call Headline.CCall Headline.HSched Headline.HInst Headline.RInst Headline.HBud
variable {w : ℕ}
variable (P : Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL)
theorem absorb_wt {m₁ m₂ : ℕ} (X : ℕ) (r : WR w)
    (z : Trace × (Fin m₁ → Elem w) × (Fin m₂ → Elem w) × LHist w × Trace) :
    (absorb P X r z).wt = r.wt ++ (if X ∈ P.srcs r.c then freshSt P X r z.2.1 z.2.2.1 else []) := rfl
theorem absorb_wt_nsrc {m₁ m₂ : ℕ} (X : ℕ) (r : WR w)
    (z : Trace × (Fin m₁ → Elem w) × (Fin m₂ → Elem w) × LHist w × Trace) (h : X ∉ P.srcs r.c) :
    (absorb P X r z).wt = r.wt := by
  rw [absorb_wt, if_neg h, List.append_nil]
end Headline.WOL
end
section
set_option autoImplicit false
namespace Headline.WPre
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall Headline.Access Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WAccF Headline.PCorr
variable {w : ℕ}
section lift
variable (NP : ℕ) (hNP : 0 < NP)
theorem ievl_liftH (S : ℕ → Trace) : ∀ (p : List (PIns (CS w) w)) (h : Hist w) (s : CS w)
    (D : Fin NP → Word w) (i : ℕ),
    ievl NP hNP (p.map liftH) (h, s) D S i =
      ((h, (ievl NP hNP p s D S i).1), (ievl NP hNP p s D S i).2.1, (ievl NP hNP p s D S i).2.2.1,
        (ievl NP hNP p s D S i).2.2.2) := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons ins p ih =>
    intro h s D i
    cases ins with
    | up u => exact ih h (u s) D i
    | acc q u =>
      simp only [List.map_cons, liftH, ievl]
      rw [ih]
theorem detU_some (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (rh : Regs w 1021) (mh : Mem w)
    (t : Trace) (s : DS w) (b : Hist w) :
    detU d (some (rh, mh, t), s, b) = (some ((d rh mh).1, (d rh mh).2.1, t ++ (d rh mh).2.2), s, b) := rfl
end lift
section glue
variable (a : APar w) (c : ℕ) (S : ℕ → Trace)
theorem ievl_preA (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (b : Hist w)
    (D : Fin a.NP → Word w) (mL : Mem w) (i : ℕ) (hD : ∀ j : Fin a.NP, D j = mL j)
    (hA : AddrRun a.NP (a.pL c) (getDS (entU rh)) mL)
    (hg : gok a.SpP (a.CP c) (gcnt (entU rh)) (seg S (a.pL c) (getDS (entU rh)) mL i) = true) :
    (ievl a.NP a.hNP (preA a c) (some (rh, mh, t), ds, b) D S i).1 =
      (some (spU (setLx (lkU (dctl (a.pL c) (entU rh) (seg S (a.pL c) (getDS (entU rh)) mL i))) 990),
          svMem a.sbP (lkU (dctl (a.pL c) (entU rh) (seg S (a.pL c) (getDS (entU rh)) mL i))) mh 990,
          t ++ (relT a.baseP (trs (seg S (a.pL c) (getDS (entU rh)) mL i)) ++ svTr a.sbP 990)),
        (lexec (a.pL c) (getDS (entU rh)) mL).1, seg S (a.pL c) (getDS (entU rh)) mL i) ∧
    (∀ j : Fin a.NP, (ievl a.NP a.hNP (preA a c) (some (rh, mh, t), ds, b) D S i).2.1 j =
      (lexec (a.pL c) (getDS (entU rh)) mL).2.1 j) ∧
    cntQ (preA a c) = Dict.cnt (a.pL c) := by
  have hs : startU ((some (entU rh, mh, t ++ []), ds, b) : CS w) =
      (some (entU rh, mh, t ++ []), getDS (entU rh), []) := rfl
  have e := ievl_dopProg a.NP a.hNP a.baseP a.SpP S (a.pL c) (a.CP c) (some (entU rh, mh, t ++ []), ds, b) D mL i hD
    (by rw [hs]; exact hA)
  rw [hs] at e
  simp only at e
  simp only [preA, List.singleton_append, ievl_up, detU_some]
  rw [ievl_append_full]
  rw [e.1]
  rw [finD_ok a.baseP a.SpP _ _ _ _ _ _ _ hg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ievl, detU_some, List.append_nil, List.append_assoc]
  · intro j
    simp only [ievl]
    exact e.2.1 j
  · simp only [cntQ, cntQ_append, cntQ_dopProg, Nat.add_zero]
theorem ievl_postB (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (b : Hist w)
    (D : Fin a.NP → Word w) (mL : Mem w) (i : ℕ) (hD : ∀ j : Fin a.NP, D j = mL j)
    (hA : AddrRun a.NP (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL)
    (hg : gok a.SpP (a.CP c) (gcnt (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990)))
      (seg S (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL i) = true) :
    (ievl a.NP a.hNP (postB a c) (some (rh, mh, t), ds, b) D S i).1 =
      (some (ansU (dueU a (finU (dctl (a.pI c) (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))
            (seg S (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL i)))), mh,
          t ++ (ldTr a.sbP 990 ++
            relT a.baseP (trs (seg S (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL i)))),
        (lexec (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL).1,
        seg S (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL i) ∧
    (∀ j : Fin a.NP, (ievl a.NP a.hNP (postB a c) (some (rh, mh, t), ds, b) D S i).2.1 j =
      (lexec (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL).2.1 j) ∧
    cntQ (postB a c) = Dict.cnt (a.pI c) := by
  have hs : startU ((some (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990), mh, t ++ [] ++ ldTr a.sbP 990), ds, b) : CS w) =
      (some (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990), mh, t ++ [] ++ ldTr a.sbP 990),
        getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990)), []) := rfl
  have e := ievl_dopProg a.NP a.hNP a.baseP a.SpP S (a.pI c) (a.CP c)
    (some (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990), mh, t ++ [] ++ ldTr a.sbP 990), ds, b) D mL i hD
    (by rw [hs]; exact hA)
  rw [hs] at e
  simp only at e
  simp only [postB, List.singleton_append, ievl_up, detU_some]
  rw [ievl_append_full]
  rw [e.1]
  rw [finD_ok a.baseP a.SpP _ _ _ _ _ _ _ hg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ievl, detU_some, List.append_nil, List.append_assoc]
  · intro j
    simp only [ievl]
    exact e.2.1 j
  · simp only [cntQ, cntQ_append, cntQ_dopProg, Nat.add_zero]
end glue
end Headline.WPre
end
section
set_option autoImplicit false
namespace Headline.WRel
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched
section sched
variable {Lab : Type} (P0 K : ℕ) (G : Glue Lab) (T : ℕ)
def restL (c j : ℕ) : List (Ev Lab) :=
  (List.range' j (K - j)).flatMap (lvl P0 K G T c) ++
    (envs (G.gb c) ++ (rbd P0 G T c ++ restA P0 K G T (c + 1)))
theorem restA_of_lt {c : ℕ} (hc : c < T) :
    restA P0 K G T c = envs (G.ga c) ++ restL P0 K G T c 0 := by
  simp only [restA, restL]
  rw [show T - c = (T - (c + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
  simp only [acc, lks, List.range_eq_range', Nat.sub_zero, List.append_assoc]
theorem restL_of_lt (c : ℕ) {j : ℕ} (hj : j < K) :
    restL P0 K G T c j = lvl P0 K G T c j ++ restL P0 K G T c (j + 1) := by
  simp only [restL]
  rw [show K - j = (K - (j + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]
theorem restL_K (c : ℕ) :
    restL P0 K G T c K = envs (G.gb c) ++ (rbd P0 G T c ++ restA P0 K G T (c + 1)) := by
  simp [restL]
def NoBE (X : ℕ) (l : List (Ev Lab)) : Prop := ∀ e ∈ l, e ≠ Ev.bld X ∧ e ≠ Ev.ext X
theorem split_ext (X : ℕ) : ∀ (l : List (Ev Lab)) (n : ℕ) (M : List (Ev Lab)),
    l.filter (Ev.isX X) = List.replicate n (Ev.lk X) ++ Ev.ext X :: M →
    ∃ l₁ l₂, l = l₁ ++ Ev.ext X :: l₂ ∧ NoBE X l₁
  | [], n, M, h => by cases n <;> simp at h
  | e :: l, n, M, h => by
    by_cases he : e.isX X = true
    · rw [List.filter_cons_of_pos he] at h
      cases n with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
        exact ⟨[], l, by rw [h.1]; rfl, fun _ h => (List.not_mem_nil h).elim⟩
      | succ n =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
        obtain ⟨l₁, l₂, hl, hn⟩ := split_ext X l n M h.2
        refine ⟨e :: l₁, l₂, by rw [hl]; rfl, fun e' he' => ?_⟩
        rcases List.mem_cons.1 he' with rfl | h'
        · rw [h.1]; exact ⟨by simp, by simp⟩
        · exact hn e' h'
    · rw [List.filter_cons_of_neg he] at h
      obtain ⟨l₁, l₂, hl, hn⟩ := split_ext X l n M h
      refine ⟨e :: l₁, l₂, by rw [hl]; rfl, fun e' he' => ?_⟩
      rcases List.mem_cons.1 he' with rfl | h'
      · constructor <;> (intro hc; subst hc; simp [Ev.isX] at he)
      · exact hn e' h'
variable {P0 K}
theorem filt_lvl_ne {X c i : ℕ} (hi : i ≠ tgt K X) :
    (lvl P0 K G T c i).filter (Ev.isX X) = [] := by
  simp only [lvl, List.filter_append, envs_filter, List.nil_append]
  split_ifs with hf
  · have hb : bt K (c / P0) i ≠ X := by
      intro hb; apply hi; rw [← hb]; exact (fullR_bt K _ i hf).2.1.symm
    rw [List.filter_cons, if_neg (by simp [Ev.isX, hb])]
    unfold extIf; split_ifs <;> simp [Ev.isX, hb]
  · rfl
theorem life_tail {X : ℕ} :
    ∀ n c', T - c' = n → c' < T → aliveB K X (c' / P0) = true →
      ∃ k M, (List.range' c' (T - c')).flatMap (fun c'' =>
          if aliveB K X (c'' / P0) = true then Ev.lk X :: extIf P0 K T c'' X else ([] : List (Ev Lab))) =
        List.replicate (k + 1) (Ev.lk X) ++ Ev.ext X :: M
  | 0, c', hn, hc, _ => by omega
  | n + 1, c', hn, hc, ha => by
    rw [show T - c' = (T - (c' + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, if_pos ha]
    by_cases he : c' + 1 = T ∨ aliveB K X ((c' + 1) / P0) = false
    · rw [extIf, if_pos he]
      exact ⟨0, _, rfl⟩
    · push Not at he
      have ha' : aliveB K X ((c' + 1) / P0) = true := by simpa using he.2
      obtain ⟨k, M, hk⟩ := life_tail n (c' + 1) (by omega) (by omega) ha'
      refine ⟨k + 1, M, ?_⟩
      rw [extIf, if_neg (by push Not; exact ⟨he.1, by simpa using ha'⟩), hk]
      simp [List.replicate_succ]
theorem sched_fact (hP : 0 < P0) (hK : 0 < K) {c j : ℕ} (hc : c < T)
    (hf : fullR K (c / P0) j = true) :
    ∃ l₁ l₂, extIf P0 K T c (bt K (c / P0) j) ++ restL P0 K G T c (j + 1) =
      l₁ ++ Ev.ext (bt K (c / P0) j) :: l₂ ∧ NoBE (bt K (c / P0) j) l₁ := by
  set X := bt K (c / P0) j with hXdef
  obtain ⟨hX1, htX, hXc⟩ := fullR_bt K _ j hf
  rw [← hXdef] at hX1 htX hXc
  have hal : aliveB K X (c / P0) = true := by rw [alive_iff, htX]; exact ⟨hf, rfl⟩
  have hXP : X * P0 ≤ c := by
    have := Nat.mul_le_mul_right P0 hXc
    exact le_trans this (Nat.div_mul_le_self c P0)
  by_cases he : c + 1 = T ∨ aliveB K X ((c + 1) / P0) = false
  · refine ⟨[], restL P0 K G T c (j + 1), ?_, fun _ h => (List.not_mem_nil h).elim⟩
    rw [extIf, if_pos he]; rfl
  · push Not at he
    have ha' : aliveB K X ((c + 1) / P0) = true := by simpa using he.2
    have hext : extIf P0 K T c X = ([] : List (Ev Lab)) := by
      rw [extIf, if_neg (by push Not; exact ⟨he.1, by simpa using ha'⟩)]
    rw [hext, List.nil_append]
    have hlv : ((List.range' (j + 1) (K - (j + 1))).flatMap (lvl P0 K G T c)).filter (Ev.isX X) = [] := by
      rw [List.filter_flatMap]
      apply flatMap_nil'
      intro i hi
      rw [List.mem_range'_1] at hi
      exact filt_lvl_ne G T (by omega)
    have hrb : (rbd P0 G T c).filter (Ev.isX X) = [] := by
      rw [filt_rbd G T, if_neg (rbd_none hP (by omega))]
    have hra : (restA P0 K G T (c + 1)).filter (Ev.isX X) =
        (List.range' (c + 1) (T - (c + 1))).flatMap (fun c'' =>
          if aliveB K X (c'' / P0) = true then Ev.lk X :: extIf P0 K T c'' X else ([] : List (Ev Lab))) := by
      rw [restA, List.filter_flatMap]
      refine List.flatMap_congr fun c'' hc'' => ?_
      rw [List.mem_range'_1] at hc''
      rw [filt_acc G T hK, if_neg (rbd_none hP (by omega)), List.append_nil]
    obtain ⟨k, M, hk⟩ := life_tail (K := K) (P0 := P0) T (X := X) _ (c + 1) rfl (by omega) ha'
    refine split_ext X _ (k + 1) M ?_
    rw [restL, List.filter_append, List.filter_append, List.filter_append, hlv, envs_filter, hrb, hra, hk]
    simp
end sched
section wpw
variable {w KR m₁ m₂ : ℕ} (Pb : WOL.Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL)
variable (n : ℕ → ℕ) (M : ℕ → Machine w KR) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w) (O : Oracle w)
theorem runF_env (l : WOL.WLab) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) :
    runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O [Ev.env l] ω =
      PMF.pure { ω with r := WOL.eg Pb A l ω.r () } := by
  simp only [runF, stepF, stepN, WPW, PMF.pure_map, Option.getD_some, PMF.pure_bind]
end wpw
section guard
open Headline.DOpP Headline.GCall Headline.DOp Headline.Dict Headline.PExec Headline.Regmap
variable {w : ℕ}
theorem gok_eq_gokT (Sp C : ℕ) : ∀ (g : ℕ) (hs : Hist w), gok Sp C g hs = gokT Sp C g (hs.map Prod.snd)
  | _, [] => rfl
  | g, x :: hs => by simp only [gok, gokT, List.map_cons, gok_eq_gokT Sp C _ hs]
theorem gokT_mono (Sp C : ℕ) : ∀ (ts : List Trace) (g g' : ℕ), g ≤ g' → gokT Sp C g' ts = true →
    gokT Sp C g ts = true
  | [], _, _, _, _ => rfl
  | t :: ts, g, g', hg, h => by
    simp only [gokT, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, by omega⟩, gokT_mono Sp C ts _ _ (by omega) h.2⟩
theorem seg_traces {σ : Type} (S : ℕ → Trace) : ∀ (p : List (LIns σ w)) (s : σ) (m : Mem w) (i : ℕ),
    (seg S p s m i).map Prod.snd = (List.range (Dict.cnt p)).map fun k => S (i + k) := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons ins p ih =>
    intro s m i
    cases ins with
    | up u => exact ih _ _ _
    | rd ad u =>
      simp only [seg, List.map_cons, Dict.cnt, List.range_succ_eq_map, List.map_map, Nat.add_zero]
      rw [ih]
      congr 1
      exact List.map_congr_left fun k _ => by simp only [Function.comp]; congr 1; omega
    | wr ad v u =>
      simp only [seg, List.map_cons, Dict.cnt, List.range_succ_eq_map, List.map_map, Nat.add_zero]
      rw [ih]
      congr 1
      exact List.map_congr_left fun k _ => by simp only [Function.comp]; congr 1; omega
theorem gcnt_dstepR_le (r : Regs w 1021) (s : DS w) (g k : ℕ) : gcnt (dstepR r s g k) ≤ g := by
  by_cases hg : g < 2 ^ w * 2 ^ w
  · rw [gcnt_dstepR _ _ _ _ hg]
  · exact le_trans (gcnt_lt _).le (by omega)
theorem gcnt_dctl_le : ∀ (q : List (LIns (DS w) w)) (r : Regs w 1021) (hs : Hist w),
    gcnt (dctl q r hs) ≤ gcnt r + (hs.map fun x => x.2.length).sum := by
  intro q
  induction q with
  | nil => intro r hs; simp [dctl]
  | cons ins q ih =>
    intro r hs
    cases ins with
    | up u =>
      simp only [dctl]
      refine le_trans (ih _ hs) ?_
      rw [gcnt_setPc, gcnt_setDS]
    | rd ad u =>
      simp only [dctl]
      refine le_trans (ih _ _) ?_
      have h1 := gcnt_dstepR_le r (u (getDS r) (hs.headD (Word.zero w, [])).1)
        (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)
      cases hs with
      | nil => simp at h1 ⊢; omega
      | cons x hs => simp at h1 ⊢; omega
    | wr ad v u =>
      simp only [dctl]
      refine le_trans (ih _ _) ?_
      have h1 := gcnt_dstepR_le r (u (getDS r)) (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)
      cases hs with
      | nil => simp at h1 ⊢; omega
      | cons x hs => simp at h1 ⊢; omega
theorem sumLen_add (L : List Trace) (i n : ℕ) :
    sumLen L (i + n) = sumLen L i + (((List.range n).map fun k => L.getD (i + k) []).map List.length).sum := by
  induction n with
  | zero => simp [sumLen]
  | succ n ih =>
    rw [← Nat.add_assoc, sumLen, List.range_succ, List.map_append, List.sum_append, ← sumLen, ih,
      List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp [Nat.add_assoc]
end guard
section rel
open Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec
variable {w m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (P : WPar w 990 m₁ m₂)
  (ρ : P.R → WOL.WR w) (O : Oracle w)
def pgcnt (r : Regs w 1021) : ℕ := (r pgHi).val * 2 ^ w + (r pgLo).val
def VLA (P0 c k0 : ℕ) (r : WOL.WR w) : Prop :=
  ∀ k, k < 2 ^ w - 1 → ((∃ x ∈ r.V, key x = k) ∨ k = k0 ↔
    ∃ q ∈ r.lg, c / P0 * P0 ≤ q.1 ∧ q.1 < c + 1 ∧ q.2 = k)
def GoodL (c j : ℕ) (ω : P.St) (x : CSt w a.NP) : Prop :=
  ∃ (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w),
    x.1.2 = (some (rh, mh, t), ds, bh) ∧
    x.1.1 = (ρ ω.r).h ∧ (ρ ω.r).c = c ∧ I3 c j rh ∧
    x.2.2 = (ρ ω.r).ip ∧ (ρ ω.r).ip = b.ipF c + Dict.cnt (a.pL c) ∧ (ρ ω.r).L = b.L ∧
    pgcnt rh ≤ sumLen b.L x.2.2 ∧ t = (ρ ω.r).tr ∧
    ((rh fdR).val = 1 ↔ (ρ ω.r).fnd = true) ∧ rh anR = (ρ ω.r).an ∧
    rh opR = (ρ ω.r).rq 0 ∧ rh adR = (ρ ω.r).rq 1 ∧ rh daR = (ρ ω.r).rq 2 ∧
    DVG a Pb b P ρ c ω x.2.1 (fun V => LInv V rh) ∧
    (∀ j' < a.L, a.full c j' = true → (j ≤ j' ∨ c + 1 < b.T) → SlotG a b P O c j' ω mh) ∧
    (∀ q ∈ (ρ ω.r).lg, q.1 < c ∨ q = (c, (rh adR).val)) ∧ (ρ ω.r).wt = [] ∧
    VLA b.P0 c (rh adR).val (ρ ω.r)
def RelL (G : Glue P.Lab) (c j : ℕ) (ω : P.St) (x : CSt w a.NP) : Prop :=
  Doom P O (restL b.P0 b.KL G b.T c j) ω ∨ GoodL a Pb b P ρ O c j ω x
theorem vlA_of_vl {P0 c k0 : ℕ} {r r' : WOL.WR w} (hV : VL P0 c c r) (hlg : ∀ q ∈ r.lg, q.1 < c)
    (eV : r'.V = r.V) (elg : r'.lg = r.lg ++ [(c, k0)]) : VLA P0 c k0 r' := by
  intro k hk
  rw [eV, elg]
  constructor
  · rintro (h | rfl)
    · obtain ⟨q, hq, h1, h2, h3⟩ := (hV k hk).1 h
      exact ⟨q, List.mem_append_left _ hq, h1, by omega, h3⟩
    · exact ⟨(c, k), List.mem_append_right _ (List.mem_singleton_self _), Nat.div_mul_le_self c P0,
        Nat.lt_succ_self c, rfl⟩
  · rintro ⟨q, hq, h1, h2, h3⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact Or.inl ((hV k hk).2 ⟨q, hq, h1, hlg q hq, h3⟩)
    · rw [List.mem_singleton] at hq
      subst hq
      exact Or.inr h3.symm
theorem vl_of_vlA {P0 c k0 : ℕ} {r r' : WOL.WR w} (hV : VLA P0 c k0 r) (e0 : Ent w) (hk0 : key e0 = k0)
    (eV : r'.V = e0 :: r.V) (elg : r'.lg = r.lg) : VL P0 c (c + 1) r' := by
  intro k hk
  rw [eV, elg, ← hV k hk]
  constructor
  · rintro ⟨x, hx, hxk⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr (hxk.symm.trans hk0)
    · exact Or.inl ⟨x, hx, hxk⟩
  · rintro (⟨x, hx, hxk⟩ | rfl)
    · exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
    · exact ⟨e0, List.mem_cons_self .., hk0⟩
theorem base_nonfresh {L : ℕ} {live : ℕ → Bool} {St : ℕ → (Fin m₁ → OblivHT.Elem w) × (Fin m₂ → OblivHT.Elem w)}
    {σ : ℕ → ℕ → Bool} {B : List (Ent w)} (hL : 8 * L ≤ 2 ^ w) (hB : BOk L live St σ B) {e : Ent w}
    (he : e ∈ B) (hk : key e < 2 ^ w - 1) : tagSt (e 1) ≠ 0 := by
  obtain ⟨i, -, -, -, -, h⟩ := ls_tag hL ((hB.memb e hk).1 he)
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
theorem find_fresh {V B : List (Ent w)} {k : ℕ} (hV : ∀ e ∈ V, tagSt (e 1) = 0)
    (hB : ∀ e ∈ B, key e = k → tagSt (e 1) ≠ 0) :
    ((∃ e, (V ++ B).find? (fk k) = some e ∧ tagSt (e 1) = 0) ↔ (V.find? (fk k)).isSome = true) ∧
    ∀ e, V.find? (fk k) = some e → (V ++ B).find? (fk k) = some e := by
  refine ⟨⟨fun ⟨e, he, ht⟩ => ?_, fun h => ?_⟩, fun e he => by rw [List.find?_append, he]; rfl⟩
  · rw [List.find?_append] at he
    cases hv : V.find? (fk k) with
    | some e' => rfl
    | none =>
      rw [hv] at he
      simp only [Option.none_or] at he
      exact absurd ht (hB e (List.mem_of_find?_eq_some he) (key_of_find he))
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
    exact ⟨e, by rw [List.find?_append, he]; rfl, hV e (List.mem_of_find?_eq_some he)⟩
theorem markInv_snoc (Pb : WOL.Pub w) (X : ℕ) (lg : List (ℕ × ℕ)) (t : ℕ) (s : ℕ → Bool) (q : ℕ × ℕ)
    (hq : t ≤ q.1) (h : MarkInv Pb X lg t s) : MarkInv Pb X (lg ++ [q]) t s := by
  intro k hk
  rw [h k hk]
  constructor
  · rintro ⟨q', hq', h1⟩; exact ⟨q', List.mem_append_left _ hq', h1⟩
  · rintro ⟨q', hq', h1, h2, h3⟩
    rcases List.mem_append.1 hq' with h' | h'
    · exact ⟨q', h', h1, h2, h3⟩
    · rw [List.mem_singleton] at h'; subst h'; omega
theorem kd_saveG (r : Regs w 1021) : KD r (saveG r) :=
  kd_trans (kd_upd r _ _ (by unfold HD; decide)) (kd_upd _ _ _ (by unfold HD; decide))
theorem kd_spU (r : Regs w 1021) : KD r (spU (setLx r 990)) :=
  kd_trans (kd_setLx r 990) (kd_trans (kd_saveG _) (kd_trans (kd_setLx _ 0) (kd_setPh _ 3)))
theorem pgcnt_spU (r : Regs w 1021) : pgcnt (spU (setLx r 990)) = gcnt r := by
  simp (config := {decide := true}) only [pgcnt, gcnt, spU, saveG, setPh, setLx, Function.update_apply,
    if_true, if_false]
theorem gcnt_lkU (r : Regs w 1021) : gcnt (lkU r) = gcnt r := by
  simp (config := {decide := true}) only [gcnt, lkU, setPh, setLx, setLv, Function.update_apply,
    if_false]
theorem lkU_op (r : Regs w 1021) : lkU r opR = r opR ∧ lkU r daR = r daR := by
  constructor <;>
  simp (config := {decide := true}) only [lkU, setPh, setLx, setLv, Function.update_apply, if_false]
theorem gcnt_entU (r : Regs w 1021) : gcnt (entU r) = gcnt r := by
  simp only [entU, setPh]
  rw [gcnt_setPc, gcnt_setMd, gcnt_upd _ _ _ (by decide) (by decide), gcnt_setDS,
    gcnt_upd _ _ _ (by decide) (by decide), gcnt_upd _ _ _ (by decide) (by decide),
    gcnt_upd _ _ _ (by decide) (by decide)]
section obA
open Headline.Rebuild Headline.WAccF Headline.WPre Headline.WIdealD Headline.WSeg Headline.Ghost Headline.GKey Headline.XLoop Headline.PProc Headline.PCorr
variable {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
theorem goodA (c nbB : ℕ) (H : HypA a Pb b (NL := NL) c nbB) (hcT : c < b.T)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodB a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c ω x) :
    GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c 0
      { ω with r := WOL.stA Pb A c ω.r }
      (cstep a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A) :: (preA a c).map liftH) x) := by
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hph, hok, hi, hipF, hLL, hg, hD, hS, hlg, hwt, hVL⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hg hD
  subst hx
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, -⟩ := hD
  have hw := H.ah.hw
  have hw1 : 1 ≤ w := one_le_w hw
  have hw2 : 1 < 2 ^ w := by have := Nat.one_lt_two_pow_iff.mpr (by omega : w ≠ 0); omega
  set S : ℕ → Trace := fun k => b.L.getD k [] with hSdef
  set enc := (A hh0).encode with henc
  set rI := setIn rh enc with hrI
  have hk1 : (enc 1).val < 2 ^ w - 1 := by
    have h1 : (enc 1).val = (A hh0).addr.val := by
      simp only [henc, Req.encode, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact val_ofNat (by have := (A hh0).addr.isLt; have := H.hNL; omega)
    rw [h1]; have := (A hh0).addr.isLt; have := H.hNL; omega
  have hrI1 : rI 1 = enc 1 := by simp [hrI, setIn]
  have hP0 : Access.P0 c rI := ⟨by rw [(disp_setIn rh enc).ph]; exact hph,
    by rw [hrI1]; omega, ok_of_disp (disp_setIn rh enc) hok⟩
  obtain ⟨⟨-, hokE⟩, hpcE, -⟩ := entU_props hw c rI hP0
  set sE := getDS (entU rI) with hsE
  have hsEk : sE.key = (enc 1).val := by rw [hsE, getDS_entU hw1, hrI1]
  set sg := seg S (a.pL c) sE mL i with hsg
  have hAR : AddrRun a.NP (a.pL c) sE mL := by
    rw [H.pL]; exact addrRun_of (lookupP_addr _ _ _ _ _ H.lv) H.NPb _ mL
  have hgE : gcnt (entU rI) ≤ sumLen b.L i := by
    rw [gcnt_entU, hrI, gcnt_setIn]; exact hg
  have hgk : gok a.SpP (a.CP c) (gcnt (entU rI)) sg = true := by
    rw [gok_eq_gokT, hsg, seg_traces]
    refine gokT_mono _ _ _ _ _ hgE ?_
    rw [hi, hipF]; exact H.gk
  obtain ⟨e1, e2, e3⟩ := ievl_preA a c S rI mh [] ds bh D mL i hDm hAR hgk
  have ecs : cstep a.NP a.hNP S (PIns.up (reqU A) :: (preA a c).map liftH) ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0, (ievl a.NP a.hNP (preA a c) (some (rI, mh, []), ds, bh) D S i).1),
        (ievl a.NP a.hNP (preA a c) (some (rI, mh, []), ds, bh) D S i).2.1, i + Dict.cnt (a.pL c)) := by
    simp only [cstep, ievl, cntQ, cntQ_liftH, e3]
    rw [show reqU A (hh0, (some (rh, mh, t), ds, bh)) = (hh0, (some (rI, mh, []), ds, bh)) from rfl, ievl_liftH]
  rw [ecs, e1]
  set r1 := dctl (a.pL c) (entU rI) sg with hr1
  set r2 := lkU r1 with hr2
  have hst : Stab r1 (entU rI) := (dctl_props (a.pL c) (entU rI) sg (by rw [hpcE]; simpa using H.ah.hlL)).1
  have hok1 : Ok c r1 := ok_of_disp (disp_of_stab hst) hokE
  have hI3 : I3 c 0 (spU (setLx r2 990)) := spU_props hw c r2 (lkU_props hw c r1 hok1)
  have hKD := kd_spU r2
  have hgs1 : getDS r1 = (lexec (a.pL c) sE mL).1 := getDS_dctl_seg hw1 S (a.pL c) (entU rI) mL i
    (H.ah.hIL _ (bd_getDS _))
  have hlk := rep_lookup b.lv (b.cDf c) b.bB (b.nEf c) nbB sE mL _ hRep H.nb
  rw [← H.pL] at hlk
  have had1 : r1 adR = enc 1 := by
    rw [hst adR (by decide) (by decide) (by decide) (by decide) (by decide), entU_ad, hrI1]
  have hop1 : r1 opR = enc 0 := by
    rw [hst opR (by decide) (by decide) (by decide) (by decide) (by decide), entU_op]; simp [hrI, setIn]
  have hda1 : r1 daR = enc 2 := by
    rw [hst daR (by decide) (by decide) (by decide) (by decide) (by decide), entU_da]; simp [hrI, setIn]
  have hres : (getDS r1).res = List.find? (fk (r1 adR).val) (((fun r => r) ω.r : WOL.WR w).V ++ arr mL b.bB (b.nEf c)) := by
    rw [hgs1, hlk.2, hsEk, had1]
  obtain ⟨hLI, hlv0⟩ := linv_lkU hw2 r1 hres (by rw [had1]; exact hk1)
  obtain ⟨a1, a2, -, -, a5, a6, -⟩ := lkU_regs r1
  obtain ⟨k1, k2, k3, -, -, -⟩ := kd_lvOf hKD
  have hBnf : ∀ e ∈ arr mL b.bB (b.nEf c), key e = (enc 1).val → tagSt (e 1) ≠ 0 :=
    fun e he hke => base_nonfresh H.hL8 hBok he (by rw [hke]; exact hk1)
  obtain ⟨hff, hfs⟩ := find_fresh (k := (enc 1).val) hVf hBnf
  have hfd : foundD (getDS r1) ↔ (List.find? (fk (enc 1).val) ω.r.V).isSome = true := by
    rw [← hff]; unfold foundD; rw [hres, had1]
  have hmem : ∀ y, ¬ (a.sbP ≤ y ∧ y < a.sbP + 990) → svMem a.sbP r2 mh 990 y = mh y := by
    intro y hy; simp only [svMem]; rw [if_neg hy]
  have hhh : hh0 = ω.r.h := hh
  refine ⟨spU (setLx r2 990), svMem a.sbP r2 mh 990, [] ++ (relT a.baseP (trs sg) ++ svTr a.sbP 990), _, _,
    rfl, hh, hcc, hI3, ?_, ?_, hLL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show i + Dict.cnt (a.pL c) = ω.r.ip + Pb.nL c
    rw [hi, H.nL]
  · show ω.r.ip + Pb.nL c = b.ipF c + Dict.cnt (a.pL c)
    rw [hipF, H.nL]
  · rw [pgcnt_spU, hr2, gcnt_lkU, sumLen_add]
    refine le_trans (gcnt_dctl_le _ _ _) ?_
    have e : (sg.map fun x => x.2.length).sum =
        (((List.range (Dict.cnt (a.pL c))).map fun k => b.L.getD (i + k) []).map List.length).sum := by
      rw [← seg_traces S (a.pL c) sE mL i, List.map_map]; rfl
    rw [e]; omega
  · show [] ++ (relT a.baseP (trs sg) ++ svTr a.sbP 990) =
      relT Pb.baseP (WOL.simSeg ω.r.L ω.r.ip (Pb.nL c)) ++ svTr Pb.sbP 990
    rw [List.nil_append, H.baseP, H.sbP, H.nL, hLL, ← hi, hsg, trs_seg]; rfl
  · rw [k2, hr2, a5]
    simp only [WOL.stA]
    rw [← hhh, ← henc, WOL.lkV, ← hfd]
    by_cases hf : foundD (getDS r1)
    · simp only [hf, if_true, iff_true]; exact val_ofNat hw2
    · simp only [hf, if_false, iff_false]; rw [val_ofNat (by omega)]; omega
  · rw [k3, hr2]
    simp only [WOL.stA]
    rw [← hhh, ← henc, WOL.lkV]
    obtain ⟨-, -, -, -, -, a6', -⟩ := lkU_regs r1
    rw [a6']
    cases hv : List.find? (fk (enc 1).val) ω.r.V with
    | none =>
      have : ¬ foundD (getDS r1) := by rw [hfd, hv]; simp
      simp only [this, if_false, Option.map_none, Option.getD_none]
    | some e =>
      have : foundD (getDS r1) := by rw [hfd, hv]; rfl
      simp only [this, if_true, Option.map_some, Option.getD_some]
      rw [hres, had1, hfs e hv]; rfl
  · rw [hKD opR (by unfold HD; decide), hr2, (lkU_op r1).1, hop1, henc, hhh]; rfl
  · rw [k1, hr2, a1, had1, henc, hhh]; rfl
  · rw [hKD daR (by unfold HD; decide), hr2, (lkU_op r1).2, hda1, henc, hhh]; rfl
  · refine ⟨mL, σ, St, fun j => by rw [e2 j, hlk.1], hRep, hVf, hBok, hSt, fun j hj hf => ?_, ?_⟩
    · exact markInv_snoc Pb _ _ _ _ _ (Nat.div_mul_le_self c b.P0) (hMk j hj hf)
    · exact linv_congr hKD (by rw [hI3.2.2.1, hlv0]) hLI
  · intro j hj hf _
    obtain ⟨y, hsl, hr, hm, hre, hbx⟩ := hS j hj hf hcT
    refine ⟨y, hsl, fun k hk => ?_, ?_, hre, hbx⟩
    · rw [hr k hk, hmem]
      intro hy; exact (H.sp j hj _ hy.1 hy.2).1 ⟨by omega, by have := k.isLt; omega⟩
    · rw [hm]; funext z; simp only [view]
      split_ifs with hz
      · rw [hmem]; intro hy; exact (H.sp j hj _ hy.1 hy.2).2 ⟨by omega, by omega⟩
      · rfl
  · refine ⟨fun q hq => ?_, hwt, ?_⟩
    · rcases List.mem_append.1 hq with h' | h'
      · exact Or.inl (hlg q h')
      · rw [List.mem_singleton] at h'
        right; rw [h', k1, hr2, a1, had1, henc, hhh]
    · have hadv : (spU (setLx r2 990) adR).val = ((A ω.r.h).encode 1).val := by
        rw [k1, hr2, a1, had1, henc, hhh]
      rw [hadv]
      exact vlA_of_vl hVL hlg rfl rfl
theorem segA (c nbB : ℕ) (H : HypA a Pb b (NL := NL) c nbB) (hcT : c < b.T) :
    SegSim (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (envs (WOL.glue.ga c)) (PMF.pure ()) (fun _ => PIns.up (reqU A) :: (preA a c).map liftH)
      (RelA a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c)
      (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c 0) := by
  have hg : SegSim (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (envs (WOL.glue.ga c)) (PMF.pure ()) (fun _ => PIns.up (reqU A) :: (preA a c).map liftH)
      (GoodB a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c)
      (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c 0) := by
    refine SegSim.of_det (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (envs (WOL.glue.ga c)) () (fun _ => PIns.up (reqU A) :: (preA a c).map liftH) _ _
      (fun ω => { ω with r := WOL.stA Pb A c ω.r }) ?_ ?_
    · intro ω _ _ _
      exact runF_env Pb A n M fu Tl Sim κ mU mν mG O (WOL.WLab.ga c) ω
    · intro ω x hG _
      exact Or.inr (Or.inr (goodA a Pb b O A n M fu Tl Sim κ mU mν mG c nbB H hcT ω x hG))
  have h := SegSim.or_doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
    (envs (WOL.glue.ga c)) (restL b.P0 b.KL WOL.glue b.T c 0) (PMF.pure ())
    (fun _ => PIns.up (reqU A) :: (preA a c).map liftH)
    (GoodB a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c)
    (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c 0) hg
    (fun ω x hd => Or.inl hd)
  refine SegSim.mono (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k []) h
    (fun ω x hR _ => ?_) (fun _ _ h _ => h)
  rcases hR with hd | hgd
  · left
    have e := restA_of_lt (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T hcT
    unfold Doom at hd ⊢
    rw [e] at hd; exact hd
  · exact Or.inr hgd
end obA
section obC
open Headline.Rebuild Headline.WAccF Headline.WPre Headline.WIdealD Headline.WSeg Headline.Ghost Headline.GKey Headline.XLoop Headline.PProc Headline.PCorr
variable {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
structure HypC (c : ℕ) : Prop where
  ah : AHyp a c
  pI : a.pI c = insertP b.lv (b.cDf c)
  cD : b.cDf c + 1 < 2 ^ b.lv
  bB : lA (b.lv + 1) ≤ b.bB
  NPb : b.bB + 3 * max (b.nEf c) 1 ≤ a.NP
  cDs : b.cDf (c + 1) = b.cDf c + 1
  nEs : b.nEf (c + 1) = b.nEf c
  due : a.due (c + 1) = false
  Pdue : Pb.due (c + 1) = false
  div : (c + 1) / b.P0 = c / b.P0
  full : a.full (c + 1) = a.full c
  baseP : Pb.baseP = a.baseP
  sbP : Pb.sbP = a.sbP
  nI : Pb.nI c = Dict.cnt (a.pI c)
  ipS : b.ipF (c + 1) = b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c)
  gk : gokT a.SpP (a.CP c) (sumLen b.L (b.ipF c + Dict.cnt (a.pL c)))
    ((List.range (Dict.cnt (a.pI c))).map fun k => b.L.getD (b.ipF c + Dict.cnt (a.pL c) + k) []) = true
theorem gcnt_riU (r : Regs w 1021) : gcnt (riU r) = pgcnt r := by
  simp only [riU, setPh]
  rw [gcnt_setPc, gcnt_setMd, gcnt_upd _ _ _ (by decide) (by decide), gcnt_setDS]
  simp (config := {decide := true}) only [gcnt, pgcnt, restoreG, Function.update_apply, if_true, if_false]
theorem pgcnt_ld (sb : ℕ) (r : Regs w 1021) (m : Mem w) : pgcnt (setLx (ldW sb r m 990) 990) = pgcnt r := by
  simp (config := {decide := true}) only [pgcnt, setLx, ldW, Function.update_apply, if_false]
theorem pgcnt_lvU (r : Regs w 1021) : pgcnt (lvU a r) = pgcnt r := by
  unfold lvU
  split_ifs <;> simp (config := {decide := true}) only [pgcnt, setLx, setPh, setLv, Function.update_apply, if_false]
theorem gcnt_end (r : Regs w 1021) : gcnt (ansU (dueU a (finU r))) = gcnt r := by
  have e1 : gcnt (dueU a (finU r)) = gcnt (finU r) := by
    unfold dueU; split_ifs <;> simp (config := {decide := true}) only [gcnt, setPh, Function.update_apply, if_false]
  have e2 : gcnt (finU r) = gcnt r := by
    simp (config := {decide := true}) only [gcnt, finU, setPh, setCtr, Function.update_apply, if_false]
  rw [← e2, ← e1]
  simp (config := {decide := true}) only [gcnt, ansU, setPh, Function.update_apply, if_false]
theorem riU_an (r : Regs w 1021) : riU r anR = r anR := by
  simp only [riU, setPc, setMd, setPh]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    setDS_out _ _ _ (by right; decide)]
  simp (config := {decide := true}) only [restoreG, Function.update_apply, if_false]
theorem end_an (r : Regs w 1021) : ansU (dueU a (finU r)) 0 = r anR := by
  have e1 : dueU a (finU r) anR = r anR := by
    unfold dueU
    split_ifs <;> simp (config := {decide := true}) only [finU, setPh, setCtr, Function.update_apply, if_false]
  rw [← e1]
  simp (config := {decide := true}) only [ansU, setPh, Function.update_apply, if_false, if_true]
theorem goodC (c : ℕ) (H : HypC a Pb b c)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c a.L ω x) :
    GoodB a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O (c + 1)
      { ω with r := WOL.stB Pb c ω.r }
      (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postB a c).map liftH ++ [PIns.up (endU c)]) x) := by
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hipF, hLL, hpg, ht, hfd, han, hop, had, hda, hD, hS, hlg, hwt,
    hVL⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hD
  subst hx
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, -⟩ := hD
  have hw := H.ah.hw
  have hw1 : 1 ≤ w := one_le_w hw
  set S : ℕ → Trace := fun k => b.L.getD k [] with hSdef
  have hlvU : lvU a rh = setLx (setPh rh 7) 0 := by
    simp only [lvU]; rw [if_neg (by rw [hI3.2.2.1]; omega)]
  set rld := setLx (ldW a.sbP (lvU a rh) mh 990) 990 with hrld
  have hokL : Ok c rld := by
    rw [hrld, hlvU]
    exact ok_of_disp (disp_trans (disp_setLx _ 990) (disp_ldW _ _ _ le_rfl))
      (ok_of_disp (disp_setLx _ 0) (ok_setPh _ _ hI3.2.2.2))
  have hKL : KD rh rld := kd_trans (kd_trans (kd_lvU a rh) (kd_ldW _ _ _)) (kd_setLx _ _)
  obtain ⟨hR8, hpcR, -⟩ := riU_props hw c rld hokL
  set rR := riU rld with hrR
  have hgsR : getDS rR = { getDS rld with ne := neOf rld } := riU_ne hw1 rld
  have hAR : AddrRun a.NP (a.pI c) (getDS rR) mL := by
    rw [H.pI]
    exact addrRun_of (insertP_addr _ _) (le_trans H.bB (le_trans (Nat.le_add_right _ _) H.NPb)) _ mL
  set sg := seg S (a.pI c) (getDS rR) mL i with hsg
  have hgR : gcnt rR = pgcnt rh := by rw [hrR, gcnt_riU, hrld, pgcnt_ld, pgcnt_lvU]
  have hgk : gok a.SpP (a.CP c) (gcnt rR) sg = true := by
    rw [gok_eq_gokT, hsg, seg_traces]
    refine gokT_mono _ _ _ (gcnt rR) (sumLen b.L i) (by rw [hgR]; exact hpg) ?_
    rw [hi, hipF]; exact H.gk
  obtain ⟨e1, e2, e3⟩ := ievl_postB a c S rh mh t ds bh D mL i hDm hAR hgk
  have ecs : cstep a.NP a.hNP S ((postB a c).map liftH ++ [PIns.up (endU c)])
      ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      (endU c (hh0, (ievl a.NP a.hNP (postB a c) (some (rh, mh, t), ds, bh) D S i).1),
        (ievl a.NP a.hNP (postB a c) (some (rh, mh, t), ds, bh) D S i).2.1, i + Dict.cnt (a.pI c)) := by
    rw [cstep_append, cstep_up, cstep_nil]
    simp only [cstep, ievl_liftH, cntQ_liftH, e3]
  rw [ecs, e1]
  set r3 := dctl (a.pI c) rR sg with hr3
  have hst3 : Stab r3 rR := (dctl_props (a.pI c) rR sg (by rw [hpcR]; simpa using H.ah.hlI)).1
  have hok3 : Ok c r3 := ok_of_disp (disp_of_stab hst3) hR8.2
  have hP9 := finU_props hw c H.ah.hc r3 hok3
  have hdu : dueU a (finU r3) = setPh (finU r3) 11 := by
    simp only [dueU]; rw [hP9.2.2, H.due]; rfl
  have hHalt : Halted (c + 1) (ansU (dueU a (finU r3))) := by
    rw [hdu]; exact ansU_props hw (c + 1) _ (ok_setPh _ _ hP9.2)
  have hend : endU c (hh0, (some (ansU (dueU a (finU r3)), mh,
      t ++ (ldTr a.sbP 990 ++ relT a.baseP (trs sg))), (lexec (a.pI c) (getDS rR) mL).1, sg)) =
      (hh0 ++ [(ansU (dueU a (finU r3)) 0, t ++ (ldTr a.sbP 990 ++ relT a.baseP (trs sg)))],
        (some (ansU (dueU a (finU r3)), mh, t ++ (ldTr a.sbP 990 ++ relT a.baseP (trs sg))),
          (lexec (a.pI c) (getDS rR) mL).1, sg)) := by
    simp only [endU, if_pos hHalt]
  rw [hend]
  have hstB : WOL.stB Pb c ω.r = { ω.r with
      V := WOL.neW ω.r :: ω.r.V, ip := ω.r.ip + Pb.nI c, c := c + 1,
      h := ω.r.h ++ [(ω.r.an, ω.r.tr ++ ldTr Pb.sbP 990 ++ relT Pb.baseP (WOL.simSeg ω.r.L ω.r.ip (Pb.nI c)))],
      tr := [] } := by
    simp only [WOL.stB, H.Pdue]; rfl
  have han0 : ansU (dueU a (finU r3)) 0 = ω.r.an := by
    rw [end_an, hst3 anR (by decide) (by decide) (by decide) (by decide) (by decide), hrR, riU_an,
      (kd_lvOf hKL).2.2.1]
    exact han
  have hlk := insert_spec b.lv (b.cDf c) b.bB (b.nEf c) (getDS rR) mL H.cD H.bB hRep.1
  have hRep' := rep_insert b.lv (b.cDf c) b.bB (b.nEf c) (getDS rR) mL _ H.cD H.bB hRep
  rw [← H.pI] at hlk hRep'
  have hne : (getDS rR).ne = WOL.neW ω.r := by
    rw [hgsR]
    obtain ⟨k1, -, k3, -, -, -⟩ := kd_lvOf hKL
    have k4 : rld opR = rh opR := hKL opR (by unfold HD; decide)
    have k5 : rld daR = rh daR := hKL daR (by unfold HD; decide)
    simp only [neOf, WOL.neW, k1, k3, k4, k5, hop, had, hda, han]
  refine ⟨ansU (dueU a (finU r3)), mh, t ++ (ldTr a.sbP 990 ++ relT a.baseP (trs sg)), _, _, rfl,
    ?_, ?_, hHalt.1, hHalt.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show hh0 ++ _ = (WOL.stB Pb c ω.r).h
    rw [hstB, han0, ht, hh, H.sbP, H.baseP, H.nI, hLL, ← hi, hsg, trs_seg, List.append_assoc]; rfl
  · show (WOL.stB Pb c ω.r).c = c + 1
    rw [hstB]
  · show i + Dict.cnt (a.pI c) = (WOL.stB Pb c ω.r).ip
    rw [hstB, hi, H.nI]
  · show (WOL.stB Pb c ω.r).ip = b.ipF (c + 1)
    rw [hstB, hipF, H.nI, H.ipS]
  · show (WOL.stB Pb c ω.r).L = b.L
    rw [hstB]; exact hLL
  · rw [gcnt_end, sumLen_add]
    refine le_trans (gcnt_dctl_le _ _ _) ?_
    have e : (sg.map fun x => x.2.length).sum =
        (((List.range (Dict.cnt (a.pI c))).map fun k => b.L.getD (i + k) []).map List.length).sum := by
      rw [← seg_traces S (a.pI c) (getDS rR) mL i, List.map_map]; rfl
    rw [e, hgR]; omega
  · refine ⟨(lexec (a.pI c) (getDS rR) mL).2.1, σ, St, fun j => e2 j, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · show Rep _ b.lv (b.cDf (c + 1)) b.bB (b.nEf (c + 1))
        ((WOL.stB Pb c ω.r).V ++ arr (lexec (a.pI c) (getDS rR) mL).2.1 b.bB (b.nEf (c + 1)))
      rw [hstB, H.cDs, H.nEs, hlk.2.2]
      rw [hne] at hRep'
      exact hRep'
    · show ∀ e ∈ (WOL.stB Pb c ω.r).V, tagSt (e 1) = 0
      rw [hstB]
      intro e he
      rcases List.mem_cons.1 he with rfl | he'
      · simp [WOL.neW, tagSt, Word.zero]
      · exact hVf e he'
    · show BOk a.L (a.full (c + 1)) St σ (arr (lexec (a.pI c) (getDS rR) mL).2.1 b.bB (b.nEf (c + 1)))
      rw [H.full, H.nEs, hlk.2.2]; exact hBok
    · intro j hj hf y hy
      exact hSt j hj (by rw [← H.full]; exact hf) y (by rw [← H.div]; exact hy)
    · intro j hj hf
      show MarkInv Pb (bt b.KL ((c + 1) / b.P0) j) (WOL.stB Pb c ω.r).lg ((c + 1) / b.P0 * b.P0) (σ j)
      rw [hstB, H.div]
      exact hMk j hj (by rw [← H.full]; exact hf)
  · intro j hj hf hcT
    obtain ⟨y, h1, h2, h3, h4, h5⟩ := hS j hj (by rw [← H.full]; exact hf) (Or.inr hcT)
    refine ⟨y, ?_, h2, h3, ?_, ?_⟩
    · show ω.sl (bt b.KL ((c + 1) / b.P0) j) = _
      rw [H.div]; exact h1
    · rw [H.div]; exact h4
    · show badX (ω.gl (bt b.KL ((c + 1) / b.P0) j)) y.S₁ y.S₂ = false
      rw [H.div]; exact h5
  · refine ⟨fun q hq => ?_, ?_, ?_⟩
    rotate_left
    · show (WOL.stB Pb c ω.r).wt = []
      rw [hstB]; exact hwt
    · show VL b.P0 (c + 1) (c + 1) (WOL.stB Pb c ω.r)
      have h1 := vl_of_vlA (r' := WOL.stB Pb c ω.r) hVL (WOL.neW ω.r)
        (by rw [had]; rfl) (by rw [hstB]) (by rw [hstB])
      intro k hk
      rw [h1 k hk, H.div]
    have e : (WOL.stB Pb c ω.r).lg = ω.r.lg := by rw [hstB]
    rw [e] at hq
    rcases hlg q hq with h' | h'
    · omega
    · rw [h']; simp
theorem segC (c : ℕ) (H : HypC a Pb b c) (hKL : a.L = b.KL)
    (hrbd : rbd (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 WOL.glue b.T c = []) :
    SegSim (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (envs (WOL.glue.gb c)) (PMF.pure ()) (fun _ => (postB a c).map liftH ++ [PIns.up (endU c)])
      (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c a.L)
      (RelA a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue (c + 1)) := by
  have hg : SegSim (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (envs (WOL.glue.gb c)) (PMF.pure ()) (fun _ => (postB a c).map liftH ++ [PIns.up (endU c)])
      (GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c a.L)
      (RelA a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue (c + 1)) := by
    refine SegSim.of_det (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (envs (WOL.glue.gb c)) () (fun _ => (postB a c).map liftH ++ [PIns.up (endU c)]) _ _
      (fun ω => { ω with r := WOL.stB Pb c ω.r }) ?_ ?_
    · intro ω _ _ _
      exact runF_env Pb A n M fu Tl Sim κ mU mν mG O (WOL.WLab.gb c) ω
    · intro ω x hG _
      exact Or.inr (Or.inr (goodC a Pb b O A n M fu Tl Sim κ mU mν mG c H ω x hG))
  have h := SegSim.or_doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
    (envs (WOL.glue.gb c)) (restA b.P0 b.KL WOL.glue b.T (c + 1)) (PMF.pure ())
    (fun _ => (postB a c).map liftH ++ [PIns.up (endU c)])
    (GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c a.L)
    (RelA a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue (c + 1)) hg
    (fun ω x hd => Or.inl hd)
  refine SegSim.mono (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k []) h
    (fun ω x hR _ => ?_) (fun _ _ h _ => h)
  rcases hR with hd | hgd
  · left
    have e := restL_K (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T c
    rw [hrbd, List.nil_append] at e
    unfold Doom at hd ⊢
    rw [hKL, e] at hd; exact hd
  · exact Or.inr hgd
end obC
section obB
open Headline.Rebuild Headline.WAccF Headline.WPre Headline.WIdealD Headline.WSeg Headline.Ghost Headline.GKey Headline.XLoop Headline.PProc Headline.PCorr Headline.Seg
variable {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
noncomputable def skipD (a : APar w) : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace :=
  fun r m => (lvU a r, m, [])
theorem pgcnt_setLv (r : Regs w 1021) (k : ℕ) : pgcnt (setLv r k) = pgcnt r := by
  simp (config := {decide := true}) only [pgcnt, setLv, Function.update_apply, if_false]
theorem setLv_op (r : Regs w 1021) (k : ℕ) : setLv r k opR = r opR ∧ setLv r k daR = r daR := by
  constructor <;> simp (config := {decide := true}) only [setLv, Function.update_apply, if_false]
theorem goodE (c j : ℕ) (hj : j < a.L) (hf : a.full c j = false) (hL8 : 8 * a.L ≤ 2 ^ w)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j ω x) :
    GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) ω
      (cstep a.NP a.hNP (fun k => b.L.getD k []) ([PIns.up (detU (skipD a))].map liftH) x) := by
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hip, hLL, hpg, ht, hfd, han, hop, had, hda, hD, hS, hlg⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hD
  subst hx
  have hj' : j + 1 < 2 ^ w := by omega
  have hlv : lvU a rh = setLv rh (j + 1) := lvU_empty a c j rh hI3 hj hf
  have ecs : cstep a.NP a.hNP (fun k => b.L.getD k []) ([PIns.up (detU (skipD a))].map liftH)
      ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0, (some (setLv rh (j + 1), mh, t ++ []), ds, bh)), D, i) := by
    rw [List.map_cons, List.map_nil]
    simp only [liftH]
    rw [cstep_up]
    simp only [cstep, ievl, cntQ, detU, skipD, Option.map, hlv, Nat.add_zero]
  rw [ecs]
  have hK := kd_setLv rh (j + 1)
  obtain ⟨a1, a2, a3, -, -, -⟩ := kd_lvOf hK
  obtain ⟨o1, o2⟩ := setLv_op rh (j + 1)
  have hI3' : I3 c (j + 1) (setLv rh (j + 1)) :=
    ⟨by rw [ph_setLv, hI3.1], by rw [lx_setLv, hI3.2.1], lv_set _ hj', ok_setLv _ _ hI3.2.2.2⟩
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, hLI⟩ := hD
  have hDV : DVInv a.L (a.full c) St (ω.r.V ++ arr mL b.bB (b.nEf c)) :=
    ⟨ω.r.V, _, σ, rfl, hVf, hBok⟩
  have hLI' : LInv (ω.r.V ++ arr mL b.bB (b.nEf c)) (setLv rh (j + 1)) := by
    have e := linv_skip hL8 hDV hLI (by rw [hI3.2.2.1]; exact hf) (by rw [hI3.2.2.1]; exact hj')
    rwa [hI3.2.2.1] at e
  refine ⟨setLv rh (j + 1), mh, t ++ [], ds, bh, rfl, hh, hcc, hI3', hi, hip, hLL,
    by rw [pgcnt_setLv]; exact hpg, by rw [List.append_nil]; exact ht, by rw [a2]; exact hfd,
    by rw [a3]; exact han, by rw [o1]; exact hop, by rw [a1]; exact had, by rw [o2]; exact hda,
    ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, hLI'⟩,
    fun j' hj'L hf' hor => hS j' hj'L hf' (by omega), by rw [a1]; exact hlg⟩
theorem segSim_heq {P : WPar w 990 m₁ m₂} {O : Oracle w} {NP : ℕ} {hNP : 0 < NP} {S : ℕ → Trace}
    {lw : List (Ev P.Lab)} {V V' : Type} {ν : PMF V} {ν' : PMF V'}
    {prog : V → List (PIns (CS w) w)} {prog' : V' → List (PIns (CS w) w)}
    {R R' : P.St → CSt w NP → Prop} (hV : V = V') (hν : HEq ν ν') (hp : HEq prog prog')
    (h : SegSim P O NP hNP S lw ν' (fun u => (prog' u).map liftH) R R') :
    SegSim P O NP hNP S lw ν (fun u => (prog u).map liftH) R R' := by
  subst hV; cases hν; cases hp; exact h
theorem dite_neg_parts {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
    {N : Machine w 1021} {O : Oracle w} {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {k : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo k)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo k) (h : ¬c) :
    (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).V = (d2 h).V ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).ν (d2 h).ν ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).prog (d2 h).prog := by
  rw [PFormD.dite_neg _ _ h]; exact PFormD.ofEq_prog _ _
theorem dite_neg_goal {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
    {N : Machine w 1021} {O : Oracle w} {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {k : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo k)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo k) (h : ¬c) {V' : Type} {ν' : PMF V'}
    {prog' : V' → List (PIns (CS w) w)}
    (hV : (d2 h).V = V') (hν : HEq (d2 h).ν ν') (hp : HEq (d2 h).prog prog') :
    (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).V = V' ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).ν ν' ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).prog prog' := by
  obtain ⟨e1, e2, e3⟩ := dite_neg_parts (dec := dec) d1 d2 h
  exact ⟨e1.trans hV, e2.trans hν, e3.trans hp⟩
variable (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem sLev_emp (c j : ℕ) (hj : j < a.L) (hf : ¬ a.full c j = true) :
    (pfD_sLev a O hw fP fC hLw hcC c hlay j).V = Unit ∧
    HEq (pfD_sLev a O hw fP fC hLw hcC c hlay j).ν (PMF.pure ()) ∧
    HEq (pfD_sLev a O hw fP fC hLw hcC c hlay j).prog
      (fun _ : Unit => ([PIns.up (detU (skipD a))] : List (PIns (CS w) w))) := by
  unfold pfD_sLev
  rw [PFormD.dite_pos _ _ hj]
  simp only [id]
  dsimp only [PFormD.ofEq]
  exact dite_neg_goal _ _ hf rfl HEq.rfl HEq.rfl
theorem sLev_full (c j : ℕ) (hj : j < a.L) (hf : a.full c j = true) :
    (pfD_sLev a O hw fP fC hLw hcC c hlay j).V = (Unit × (Fin (fC j) → Tape.Coin (cLev a c j).M)) ∧
    HEq (pfD_sLev a O hw fP fC hLw hcC c hlay j).ν
      ((PMF.pure ()).bind fun u => (PMF.uniformOfFintype (Fin (fC j) → Tape.Coin (cLev a c j).M)).map
        fun v => (u, v)) ∧
    HEq (pfD_sLev a O hw fP fC hLw hcC c hlay j).prog
      (fun v : Unit × (Fin (fC j) → Tape.Coin (cLev a c j).M) =>
        ([PIns.up (detU (skipD a))] ++ [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU v.2)] :
          List (PIns (CS w) w))) := by
  unfold pfD_sLev
  rw [PFormD.dite_pos _ _ hj]
  simp only [id]
  dsimp only [PFormD.ofEq]
  exact dite_pos_goal _ _ hf rfl HEq.rfl HEq.rfl
theorem segE (c j : ℕ) (hj : j < a.L) (hjK : j < b.KL) (hf : a.full c j = false)
    (hfR : fullR b.KL (c / b.P0) j = false) (hL8 : 8 * a.L ≤ 2 ^ w) :
    SegSim (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (lvl b.P0 b.KL WOL.glue b.T c j) (pfD_sLev a O hw fP fC hLw hcC c hlay j).ν
      (fun u => ((pfD_sLev a O hw fP fC hLw hcC c hlay j).prog u).map liftH)
      (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c j)
      (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c (j + 1)) := by
  obtain ⟨e1, e2, e3⟩ := sLev_emp a O hw fP fC hLw hcC hlay c j hj (by simp [hf])
  refine segSim_heq e1 e2 e3 ?_
  have hlvl : lvl (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T c j =
      envs (WOL.glue.gl c j) := by
    simp only [lvl, hfR, Bool.false_eq_true, if_false, List.append_nil]; rfl
  rw [hlvl]
  have hg : SegSim (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (envs (WOL.glue.gl c j)) (PMF.pure ()) (fun _ => [PIns.up (detU (skipD a))].map liftH)
      (GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j)
      (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c (j + 1)) := by
    refine SegSim.of_det (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (envs (WOL.glue.gl c j)) () (fun _ => [PIns.up (detU (skipD a))].map liftH) _ _
      (fun ω => ω) ?_ ?_
    · intro ω _ _ _
      exact runF_env Pb A n M fu Tl Sim κ mU mν mG O (WOL.WLab.gl c j) ω
    · intro ω x hG _
      exact Or.inr (Or.inr (goodE a Pb b O A n M fu Tl Sim κ mU mν mG c j hj hf hL8 ω x hG))
  have h := SegSim.or_doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
    (envs (WOL.glue.gl c j)) (restL b.P0 b.KL WOL.glue b.T c (j + 1)) (PMF.pure ())
    (fun _ => [PIns.up (detU (skipD a))].map liftH)
    (GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j)
    (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c (j + 1)) hg
    (fun ω x hd => Or.inl hd)
  refine SegSim.mono (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k []) h
    (fun ω x hR _ => ?_) (fun _ _ h _ => h)
  rcases hR with hd | hgd
  · left
    have e := restL_of_lt (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T c hjK
    rw [hlvl] at e
    unfold Doom at hd ⊢
    rw [e] at hd; exact hd
  · exact Or.inr hgd
end obB
end rel
end Headline.WRel
end
section
set_option autoImplicit false
namespace Headline.WRelF
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg Headline.Frame CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
theorem sp_of_outC (a : APar w) (h : ∀ i < 990, OutC a (a.sbP + i)) :
    ∀ j < a.L, ∀ y, a.sbP ≤ y → y < a.sbP + 990 →
      ¬ (a.csb j ≤ y ∧ y < a.csb j + 990) ∧ ¬ (a.cbase j ≤ y ∧ y < a.cbase j + a.cSp j) := by
  intro j hj y h1 h2
  have h3 := h (y - a.sbP) (by omega) j hj
  rw [Nat.add_sub_cancel' h1] at h3
  omega
theorem inst_sp (I : Inst.IPar w) :
    ∀ j < I.toA.L, ∀ y, I.toA.sbP ≤ y → y < I.toA.sbP + 990 →
      ¬ (I.toA.csb j ≤ y ∧ y < I.toA.csb j + 990) ∧
        ¬ (I.toA.cbase j ≤ y ∧ y < I.toA.cbase j + I.toA.cSp j) :=
  sp_of_outC _ I.hdS
theorem inst_sp' (I : Inst.IPar w) (p : RPar w) :
    ∀ j < (Rebuild.withR I.toA p).L, ∀ y, (Rebuild.withR I.toA p).sbP ≤ y →
      y < (Rebuild.withR I.toA p).sbP + 990 →
      ¬ ((Rebuild.withR I.toA p).csb j ≤ y ∧ y < (Rebuild.withR I.toA p).csb j + 990) ∧
        ¬ ((Rebuild.withR I.toA p).cbase j ≤ y ∧
          y < (Rebuild.withR I.toA p).cbase j + (Rebuild.withR I.toA p).cSp j) :=
  inst_sp I
theorem inst_layL (I : Inst.IPar w) : LayL I.toA := by
  refine ⟨fun j => le_refl (I.cOff j + 990), fun i j hij y h1 h2 => ?_⟩
  have := I.lev_disj hij y ⟨h1, by show y < I.cOff i + 990 + I.cSp i; exact h2⟩
  show y < I.cOff j ∨ I.cOff j + 990 + I.cSp j ≤ y
  exact this
theorem inst_layL' (I : Inst.IPar w) (p : RPar w) : LayL (Rebuild.withR I.toA p) := inst_layL I
section tape
variable {K : ℕ}
theorem detRun_tc (O : Oracle w) {M M' : Machine w K} {f f' : ℕ} (hM : M = M') (hf : f = f')
    (u : Fin f → Tape.Coin M) : Tape.detRun M O f u = Tape.detRun M' O f' (tc hM hf u) := by
  subst hM; subst hf; rfl
theorem map_tc {M M' : Machine w K} {f f' : ℕ} (hM : M = M') (hf : f = f') :
    (PMF.uniformOfFintype (Fin f → Tape.Coin M)).map (tc hM hf) =
      PMF.uniformOfFintype (Fin f' → Tape.Coin M') := by
  subst hM; subst hf; exact PMF.map_id _
theorem detRun_mem (M : Machine w K) (O : Oracle w) : ∀ (f : ℕ) (t : Fin f → Tape.Coin M)
    (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (tr : Trace),
    Tape.detRun M O f t r m = some (r', m', tr) → ∀ y, (∀ e ∈ tr, e.2 ≠ y) → m' y = m y
  | 0, _, _, _, _, _, _, h => by simp [Tape.detRun] at h
  | f + 1, t, r, m, r', m', tr, h => by
    intro y hy
    rw [Tape.detRun] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]
    · obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      subst e1 e2 e3
      exact detRun_mem M O f _ _ m _ _ _ hz y fun e he => hy e (List.mem_cons_of_mem _ he)
    · rename_i a v nx _
      obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      subst e1 e2 e3
      have hya : a ≠ y := hy (true, a) (List.mem_cons_self ..)
      rw [detRun_mem M O f _ _ _ _ _ _ hz y fun e he => hy e (List.mem_cons_of_mem _ he),
        Function.update_of_ne (Ne.symm hya)]
    · exact detRun_mem M O f _ _ m _ _ _ h y hy
    · exact detRun_mem M O f _ _ m _ _ _ h y hy
end tape
section regs
variable (a : APar w) (c j : ℕ)
theorem answer_callOut (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ) :
    OblivHT.answer (callOut a c j r m ri k) = OblivHT.answer ri := by
  have e : ∀ i : Fin (1021 + 3), (hi : i.val < 2) → callOut a c j r m ri k i = ri ⟨i.val, by omega⟩ := by
    intro i hi
    have e1 : callOut a c j r m ri k = setLx (setLx (setPh (setG (ext (callIn a c j r m) ri)
        (gcnt (callIn a c j r m) + k)) 6) 0) 990 := rfl
    rw [e1]
    simp only [setLx, setPh, setG]
    rw [Function.update_of_ne (fun h => by rw [h] at hi; simp [lxR, cR] at hi),
      Function.update_of_ne (fun h => by rw [h] at hi; simp [lxR, cR] at hi),
      Function.update_of_ne (fun h => by rw [h] at hi; simp [phR, cR] at hi),
      Function.update_of_ne (fun h => by rw [h] at hi; simp [gHi, cR] at hi),
      Function.update_of_ne (fun h => by rw [h] at hi; simp [gLo, cR] at hi)]
    simp only [ext]; rw [dif_pos (by omega)]
  unfold OblivHT.answer
  rw [e 0 (by decide), e 1 (by decide)]
  rfl
theorem lvU_hi (r : Regs w 1021) (i : Fin (1021 + 3)) (h : 998 ≤ i.val) : lvU a r i = r i := by
  have p : i ≠ phR := fun e => by rw [e] at h; simp [phR, cR] at h
  have l : i ≠ lxR := fun e => by rw [e] at h; simp [lxR, cR] at h
  have v : i ≠ lvR := fun e => by rw [e] at h; simp [lvR, cR] at h
  unfold lvU
  split_ifs <;> simp only [setPh, setLv, setLx] <;>
    simp only [Function.update_of_ne p, Function.update_of_ne l, Function.update_of_ne v]
theorem callIn_hi (r : Regs w 1021) (m : Mem w) (i : Fin (1021 + 3)) (h : 998 ≤ i.val)
    (h2 : i ≠ gLo) (h3 : i ≠ gHi) : callIn a c j r m i = r i := by
  have p : i ≠ phR := fun e => by rw [e] at h; simp [phR, cR] at h
  have l : i ≠ lxR := fun e => by rw [e] at h; simp [lxR, cR] at h
  simp only [callIn, ldU, setG, setPh, setLx]
  rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne p]
  simp only [setIn]
  rw [dif_neg (by omega), Function.update_of_ne l]
  simp only [ldW]
  rw [if_neg (by omega), lvU_hi a r i h]
theorem callOut_hi (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ) (i : Fin (1021 + 3))
    (h : 998 ≤ i.val) (h2 : i ≠ gLo) (h3 : i ≠ gHi) : callOut a c j r m ri k i = r i := by
  have p : i ≠ phR := fun e => by rw [e] at h; simp [phR, cR] at h
  have l : i ≠ lxR := fun e => by rw [e] at h; simp [lxR, cR] at h
  have e1 : callOut a c j r m ri k = setLx (setLx (setPh (setG (ext (callIn a c j r m) ri)
      (gcnt (callIn a c j r m) + k)) 6) 0) 990 := rfl
  rw [e1]
  simp only [setLx, setPh, setG]
  rw [Function.update_of_ne l, Function.update_of_ne l, Function.update_of_ne p,
    Function.update_of_ne h3, Function.update_of_ne h2]
  simp only [ext]; rw [dif_neg (by omega)]
  exact callIn_hi a c j r m i h h2 h3
theorem svU_callOut_hi (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ) (hw : 1 < 2 ^ w)
    (i : Fin (1021 + 3)) (h : 998 ≤ i.val) (h2 : i ≠ gLo) (h3 : i ≠ gHi) (h4 : i ≠ fdR) (h5 : i ≠ anR) :
    svU (callOut a c j r m ri k) i = r i := by
  have p : i ≠ phR := fun e => by rw [e] at h; simp [phR, cR] at h
  have l : i ≠ lxR := fun e => by rw [e] at h; simp [lxR, cR] at h
  have v : i ≠ lvR := fun e => by rw [e] at h; simp [lvR, cR] at h
  simp only [svU, setPh, setLx, setLv]
  rw [Function.update_of_ne p, Function.update_of_ne l, Function.update_of_ne v,
    (ansL_cases _ hw).1 i h4 h5]
  exact callOut_hi a c j r m ri k i h h2 h3
theorem rd_setPh' (r : Regs w 1021) (k : ℕ) : rd hC9 (setPh r k) = rd hC9 r := by
  funext i
  simp only [rd, setPh]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; have := i.isLt; simp [phR, cR] at *; omega
theorem rd_setIn' (r : Regs w 1021) (x : Fin 3 → Word w) : rd hC9 (setIn r x) = setIn (rd hC9 r) x := by
  funext i
  simp only [rd, setIn, Fin.val_castLE]
theorem rd_callIn (r : Regs w 1021) (m : Mem w) (xr : Regs w 990)
    (hxr : ∀ k : Fin (990 + 3), 3 ≤ k.val → xr k = m (a.csb j + (k.val - 3))) :
    rd hC9 (callIn a c j r m) = setIn xr (cmdOf (setLx (ldW (a.csb j) (lvU a r) m 990) 990)) := by
  simp only [callIn, ldU]
  rw [rd_setG hC9 (le_refl 990), rd_setPh', rd_setIn']
  funext i
  simp only [setIn]
  split_ifs with hi
  · rfl
  rw [rd_setLx]
  simp only [rd, ldW, Fin.val_castLE]
  rw [if_pos ⟨by omega, by have := i.isLt; omega⟩, hxr i (by omega)]
end regs
section tail
variable {K m₁ m₂ : ℕ} (P : WPar w K m₁ m₂) (O : Oracle w) (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
theorem SegSim.append_supp {V : Type} {l₁ l₂ : List (Ev P.Lab)} {ν : PMF V}
    {p : V → List (PIns (MS w) w)} {R R₁ R₂ : P.St → CSt w NP → Prop}
    (h₁ : SegSim P O NP hNP S l₁ ν p R R₁)
    (h₂ : ∀ ω x, R₁ ω x → ¬ Bad P ω → ∀ ω' ∈ (runF P 0 O l₂ ω).support, Bad P ω' ∨ R₂ ω' x) :
    SegSim P O NP hNP S (l₁ ++ l₂) ν p R R₂ := by
  intro ω x hR hb β γ f g b c hfg hbad
  rw [runF_append, PMF.bind_bind]
  refine h₁ ω x hR hb (fun ω₁ => (runF P 0 O l₂ ω₁).bind f) g b c (fun ω₁ x₁ hR₁ hb₁ => ?_)
    (fun ω₁ hb₁ => bind_zero_of_bad P O l₂ f b hbad ω₁ hb₁)
  rw [PMF.bind_apply]
  calc ∑' ω', (runF P 0 O l₂ ω₁) ω' * f ω' b ≤ ∑' ω', (runF P 0 O l₂ ω₁) ω' * g x₁ c := by
        refine ENNReal.tsum_le_tsum fun ω' => ?_
        by_cases hs : ω' ∈ (runF P 0 O l₂ ω₁).support
        · rcases h₂ ω₁ x₁ hR₁ hb₁ ω' hs with h | h
          · rw [hbad ω' h]; simp
          · by_cases hb' : Bad P ω'
            · rw [hbad ω' hb']; simp
            · exact mul_le_mul_right (hfg ω' x₁ h hb') _
        · rw [PMF.apply_eq_zero_iff _ _ |>.2 hs, zero_mul, zero_mul]
    _ = g x₁ c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end tail
section guardl
theorem rep_snoc_mem (L : List (Option (Word w))) (k : Word w) (h : some k ∈ L) :
    rep (L ++ [some k]) = true := by
  have hm : some k ∈ L.filter Option.isSome := List.mem_filter.2 ⟨h, rfl⟩
  have hn : ¬ (L.filter Option.isSome ++ [some k]).Nodup := by
    intro hn
    have h2 := List.nodup_append_comm.1 hn
    rw [List.singleton_append, List.nodup_cons] at h2
    exact h2.1 hm
  simp [rep, List.filter_append, hn]
theorem guardQ_of_norep (L : List (Option (Word w))) (q : Option (Word w)) (h : rep (L ++ [q]) = false) :
    Headline.Lazy.guardQ q L = q := by
  cases q with
  | none => rfl
  | some k =>
    show (if some k ∈ L then none else some k) = some k
    split_ifs with hk
    · rw [rep_snoc_mem L k hk] at h; cases h
    · rfl
theorem badX_false {m₁ m₂ : ℕ} {L : List (Option (Word w))} {S₁ : Fin m₁ → OblivHT.Elem w}
    {S₂ : Fin m₂ → OblivHT.Elem w} (h : badX L S₁ S₂ = false) : rep L = false ∧ KF S₁ ∧ KF S₂ := by
  unfold badX at h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem bt_inj {K r i j : ℕ} (hi : fullR K r i = true) (hj : fullR K r j = true) (h : bt K r i = bt K r j) :
    i = j := by
  rw [← (fullR_bt K r i hi).2.1, ← (fullR_bt K r j hj).2.1, h]
end guardl
section full
open Headline.WAccF Headline.WPre Headline.WIdealD Headline.Ghost Headline.GKey Headline.XLoop Headline.PCorr Headline.Seg OblivHT OblivHT2 Headline.DispC
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
structure HypF (c j : ℕ) : Prop extends HypF0 a Pb b c j where
  div : (c + 1) / b.P0 = c / b.P0
  nsrc : Pb.srcs c = []
theorem ext_suppX (c j : ℕ) (H : HypF0 a Pb b c j) (hn : bt b.KL (c / b.P0) j ∉ Pb.srcs c)
    (hT : c + 1 = b.T)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) ω x) :
    ∀ ω' ∈ (runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O [Ev.ext (bt b.KL (c / b.P0) j)] ω).support,
      Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) ω' ∨
        GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) ω' x := by
  intro ω' hω'
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have hX1 : 0 < bt b.KL (c / b.P0) j := (fullR_bt _ _ _ hfR).1
  simp only [runF, PMF.bind_pure] at hω'
  rw [stepF_tape (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) hX1 ω] at hω'
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω'
  simp only [evg]
  split
  · rename_i xs hsl
    split
    · left; left; rfl
    · rename_i mem3 te _ _ _
      by_cases hfl : (ω.flag || badX (ω.gl (bt b.KL (c / b.P0) j)) xs.S₁ xs.S₂) = true
      · left; right; exact hfl
      right
      obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hip, hLL, hpg, ht, hfd, han, hop, had, hda, hD, hS, hlg⟩ := hG
      obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, hLI⟩ := hD
      refine ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hip, hLL, hpg, ht, hfd, han, hop, had, hda,
        ⟨mL, σ, St, hDm, hRep, hVf, hBok, ?_, hMk, hLI⟩, ?_, hlg.1, ?_, hlg.2.2⟩
      · intro j' hj' hf' y hy
        by_cases hjj : bt b.KL (c / b.P0) j' = bt b.KL (c / b.P0) j
        · simp only [finW, hjj, Function.update_self] at hy; cases hy
        · simp only [finW, Function.update_of_ne hjj] at hy
          exact hSt j' hj' hf' y hy
      · intro j' hj' hf' hor
        have hj1 : j + 1 ≤ j' := by omega
        have hne : bt b.KL (c / b.P0) j' ≠ bt b.KL (c / b.P0) j := fun e => by
          have := bt_inj (by rw [← H.full]; exact hf') hfR e; omega
        obtain ⟨y, h1, h2, h3, h4, h5⟩ := hS j' hj' hf' hor
        exact ⟨y, by simp only [finW, Function.update_of_ne hne]; exact h1, h2, h3, h4, h5⟩
      · show (WOL.absorb Pb (bt b.KL (c / b.P0) j) ω.r _).wt = []
        have hn : bt b.KL (c / b.P0) j ∉ Pb.srcs ω.r.c := by
          rw [show ω.r.c = c from hcc]; exact hn
        exact (WOL.absorb_wt_nsrc (P := Pb) _ _ _ hn).trans hlg.2.1
  · right; exact hG
theorem ext_supp (c j : ℕ) (H : HypF a Pb b c j) (hT : c + 1 = b.T)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) ω x) :
    ∀ ω' ∈ (runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O [Ev.ext (bt b.KL (c / b.P0) j)] ω).support,
      Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) ω' ∨
        GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) ω' x :=
  ext_suppX a Pb b O A n M fu Tl Sim κ mU mν mG c j H.toHypF0 (by rw [H.nsrc]; simp) hT ω x hG
theorem lk_relX (c j X : ℕ) (H : HypF0 a Pb b c j) (hXd : bt b.KL (c / b.P0) j = X) (fC : ℕ → ℕ)
    (hM : M (X) = a.Mc c j) (hfu : fu (X) = fC j)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j ω x)
    (u : Fin (fu (X)) → Tape.Coin (M (X))) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) ∨
      BadXI (WPW Pb A n M fu Tl Sim κ mU mν mG) X (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) ∨
      WReach.OverXI (WPW Pb A n M fu Tl Sim κ mU mν mG) O X (a.cC j : ℝ) (a.cSp j) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) ∨
      (GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u)
          (cstep a.NP a.hNP (fun k => b.L.getD k [])
            (([PIns.up (detU (skipD a))] ++
              [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x) ∧
        (∀ rh' mh' t' ds' bh', ((cstep a.NP a.hNP (fun k => b.L.getD k [])
            (([PIns.up (detU (skipD a))] ++
              [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x)).1.2 = (some (rh', mh', t'), ds', bh') →
          SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) mh') ∧
        ∀ rh0 mh0 t0 ds0 bh0, x.1.2 = (some (rh0, mh0, t0), ds0, bh0) →
          ∀ j' < a.L, a.full c j' = true → j' ≠ j → SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' ω mh0 →
          ∀ rh' mh' t' ds' bh', ((cstep a.NP a.hNP (fun k => b.L.getD k [])
            (([PIns.up (detU (skipD a))] ++
              [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x)).1.2 = (some (rh', mh', t'), ds', bh') →
            SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) mh') := by
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have hX1 : 0 < X := hXd ▸ (fullR_bt _ _ _ hfR).1
  have hX0 : ¬ X ≤ 0 := by omega
  have hw1 : 1 < 2 ^ w := by have := H.hw; omega
  have hjw : j + 1 < 2 ^ w := by have := H.hj; have := H.hL8; omega
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hip, hLL, hpg, ht, hfd, han, hop, had, hda, hD, hS, hlg⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hD
  subst hx
  obtain ⟨xs, hsl, hxr, hxm, hre, hbx⟩ := hS j H.hj H.hf (Or.inl le_rfl)
  rw [hXd] at hsl hre hbx
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, hLI⟩ := hD
  rcases hd : Tape.detRun ((WPW Pb A n M fu Tl Sim κ mU mν mG).M X) O ((WPW Pb A n M fu Tl Sim κ mU mν mG).fu X) u
      (setIn xs.r (lookupCmdX xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω))) xs.mem with _ | ⟨r', mem', tr⟩
  · left
    have ew : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk X) ω u = kill (WPW Pb A n M fu Tl Sim κ mU mν mG) ω := by
      simp only [evg, if_neg hX0, hsl, hd]
    rw [ew]; left; rfl
  have ew : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk X) ω u = lkR (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω xs r' mem' tr := by
    simp only [evg, if_neg hX0, hsl, hd]
  rw [ew]
  by_cases hrp : badX (ω.gl X ++ [WOL.qry X ω.r]) xs.S₁ xs.S₂ = true
  · right; left
    refine (Or.inr ⟨(⟨xs.tb, xs.S₁, xs.S₂, r', mem', xs.h ++ [(combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (answer r'), tr)]⟩ : WSys.XSt w 990 m₁ m₂), by simp only [lkR, Function.update_self], ?_⟩)
    simp only [lkR, Function.update_self]; exact hrp
  have hrp' : badX (ω.gl X ++ [WOL.qry X ω.r]) xs.S₁ xs.S₂ = false := by simpa using hrp
  obtain ⟨hrep, hK1, hK2⟩ := badX_false hrp'
  have hgq : gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω = WOL.qry X ω.r := guardQ_of_norep _ _ hrep
  have hDV : DVInv a.L (a.full c) St (ω.r.V ++ arr mL b.bB (b.nEf c)) := ⟨ω.r.V, _, σ, rfl, hVf, hBok⟩
  have hStj := hSt j H.hj H.hf xs (by rw [hXd]; exact hsl)
  have hcmd := cmd_level a c H.hL8 hDV j rh mh hI3 hLI H.hj H.hf
  rw [hStj] at hcmd
  have hq : qOf rh = WOL.qry X ω.r := by
    show qOf rh = WOL.qry X ω.r
    unfold qOf WOL.qry
    by_cases hf' : ω.r.fnd = true
    · rw [if_pos (hfd.2 hf'), if_pos hf']
    · rw [if_neg (fun h => hf' (hfd.1 h)), if_neg hf', had]
  have hstart : setIn xs.r (lookupCmdX xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω)) = rd hC9 (callIn a c j rh mh) := by
    rw [rd_callIn a c j rh mh xs.r hxr, hcmd, hq, hgq]
  have hdc : Tape.detRun (a.Mc c j) O (fC j) (tc hM hfu u) (rd hC9 (callIn a c j rh mh))
      (view (a.cbase j) (a.cSp j) mh) = some (r', mem', tr) := by
    rw [← hstart, ← hxm, ← detRun_tc O hM hfu u]; exact hd
  have hsup : some (r', mem', tr) ∈
      (((M X)).run O ((fu X)) (setIn xs.r (lookupCmdX xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω))) xs.mem).support := by
    rw [Tape.run_tape]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨u, PMF.mem_support_uniformOfFintype u, hd⟩
  have hre' := WReach.reach_lk (WPW Pb A n M fu Tl Sim κ mU mν mG) O X xs hre (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) r' mem' tr hsup
  by_cases hgd : (∀ e ∈ tr, e.2 < a.cSp j) ∧ tr.length ≤ a.cC j
  swap
  · right; right; left
    refine (Or.inr ⟨(⟨xs.tb, xs.S₁, xs.S₂, r', mem', xs.h ++ [(combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (answer r'), tr)]⟩ : WSys.XSt w 990 m₁ m₂), by simp only [lkR, Function.update_self], hre', ?_⟩)
    by_cases h1 : tr.length ≤ a.cC j
    · have h2 : ¬ ∀ e ∈ tr, e.2 < a.cSp j := fun h => hgd ⟨h, h1⟩
      push Not at h2
      obtain ⟨e, he, he2⟩ := h2
      exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), e, he, he2⟩
    · refine Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      push Not at h1
      exact_mod_cast h1
  right; right; right
  have g0 : gcnt (callIn a c j rh mh) = 0 := by
    simp only [callIn, ldU]; exact gcnt_setG _ 0 (by positivity)
  have ecc : ccD O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u) (lvU a rh) mh =
      some (svU (callOut a c j rh mh r' tr.length),
        svMem (a.csb j) (gpost (cLev a c j) (callIn a c j rh mh) r' tr.length)
          (merge (a.cbase j) (a.cSp j) mh mem') 990,
        ldTr (a.csb j) 990 ++ (relT (a.cbase j) tr ++ svTr (a.csb j) 990)) := by
    have e1 : ldU (setLx (ldW (a.csb j) (lvU a rh) mh 990) 990) = callIn a c j rh mh := rfl
    have hdc' : Tape.detRun (cLev a c j).M O (fC j) (tc hM hfu u) (rd hC9 (callIn a c j rh mh))
        (view (cLev a c j).base (cLev a c j).Sp mh) = some (r', mem', tr) := hdc
    simp only [ccD, e1, hdc']
    rw [if_pos ⟨hgd.1, by rw [g0, Nat.zero_add]; exact hgd.2⟩]
    rfl
  have ecs : cstep a.NP a.hNP (fun k => b.L.getD k [])
      (([PIns.up (detU (skipD a))] ++
        [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH)
      ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0, (some (svU (callOut a c j rh mh r' tr.length),
        svMem (a.csb j) (gpost (cLev a c j) (callIn a c j rh mh) r' tr.length)
          (merge (a.cbase j) (a.cSp j) mh mem') 990,
        (t ++ []) ++ (ldTr (a.csb j) 990 ++ (relT (a.cbase j) tr ++ svTr (a.csb j) 990))), ds, bh)), D, i) := by
    simp only [List.singleton_append, List.map_cons, List.map_nil, liftH, cstep_up, cstep_nil]
    simp only [detU, skipD, ccU, Option.map_some, Option.bind_some, ecc]
  rw [ecs]
  set mN := svMem (a.csb j) (gpost (cLev a c j) (callIn a c j rh mh) r' tr.length)
    (merge (a.cbase j) (a.cSp j) mh mem') 990 with hmNd
  obtain ⟨hKs, hls⟩ := callOut_kd a c j rh mh r' tr.length hI3 H.hj H.hf
  obtain ⟨k1, k2, k3, -, -, -⟩ := kd_lvOf hKs
  set s := callOut a c j rh mh r' tr.length with hs
  have fr : ∀ i : Fin (1021 + 3), 998 ≤ i.val → i ≠ gLo → i ≠ gHi → i ≠ fdR → i ≠ anR → svU s i = rh i :=
    svU_callOut_hi a c j rh mh r' tr.length hw1
  have hLs : LInv (ω.r.V ++ arr mL b.bB (b.nEf c)) s := linv_congr hKs hls hLI
  obtain ⟨hLI', hlv'⟩ := linv_svU H.hL8 hw1 hDV hLs (by rw [hls, hI3.2.2.1]; exact hjw)
  have efd : svU s fdR = ansL s fdR := by
    simp only [svU, setPh, setLx, setLv]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have ean : svU s anR = ansL s anR := by
    simp only [svU, setPh, setLx, setLv]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have hok : Ok c (svU s) := by
    obtain ⟨hd0, hc0⟩ := hI3.2.2.2
    refine ⟨?_, ?_⟩
    · unfold IsDead; rw [fr deadR (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hd0
    · unfold ctrOf
      rw [fr ctHi (by decide) (by decide) (by decide) (by decide) (by decide),
        fr ctLo (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hc0
  have hI3' : I3 c (j + 1) (svU s) := by
    refine ⟨ph_setPh _ (by have := H.hw; omega), ?_, by rw [hlv', hls, hI3.2.2.1], hok⟩
    show lxOf (setPh (setLx (setLv (ansL s) (lvOf s + 1)) 0) 3) = 0
    rw [lx_setPh, lx_setLx']
  have hlay1 := H.lay.1 j
  have hfr : ∀ y, (y < a.csb j ∨ a.cbase j + a.cSp j ≤ y) → mN y = mh y := by
    intro y hy
    rw [hmNd, svMem_out _ _ _ _ (by omega)]
    simp only [merge]; rw [if_neg (by omega)]
  have hneX : ∀ j', j' < a.L → a.full c j' = true → j' ≠ j → bt b.KL (c / b.P0) j' ≠ X := by
    intro j' _ hf' hne e
    rw [← hXd] at e
    exact hne (bt_inj (by rw [← H.full]; exact hf') hfR e)
  have hans : ¬ (rh fdR).val = 1 →
      ansOf (ansL s) = combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (OblivHT.answer r') := by
    intro hnf
    have e := ans_level a c H.hL8 hw1 hDV j rh mh r' tr.length hI3 hLI H.hj H.hf hnf
      (by rw [hStj]; exact hK1) (by rw [hStj]; exact hK2)
    rw [hStj, answer_callOut] at e
    rw [e, hgq, ← hq]
    unfold qOf; rw [if_neg hnf]
  have hSj : SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j (lkR (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω xs r' mem' tr) mN := by
    refine ⟨⟨xs.tb, xs.S₁, xs.S₂, r', mem', xs.h ++ [(combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (OblivHT.answer r'), tr)]⟩, by rw [hXd]; simp only [lkR, Function.update_self], ?_, ?_, by rw [hXd]; exact hre',
      by rw [hXd]; simp only [lkR, Function.update_self]; exact hrp'⟩
    · intro k hk
      have hk2 := k.isLt
      show r' k = mN (a.csb j + (k.val - 3))
      rw [hmNd]
      simp only [svMem]
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
      have hw' : (wI (k.val - 3)).val = k.val := by rw [wI_val (by omega)]; omega
      simp only [gpost, cLev, setLx, setPh, setG]
      rw [Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [lxR, cR] at e; omega),
        Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [phR, cR] at e; omega),
        Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [gHi, cR] at e; omega),
        Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [gLo, cR] at e; omega)]
      simp only [ext]
      rw [dif_pos (by rw [hw']; omega)]
      congr 1; exact Fin.ext hw'.symm
    · show mem' = view (a.cbase j) (a.cSp j) mN
      funext y
      simp only [view]
      split_ifs with hy
      · rw [hmNd, svMem_out _ _ _ _ (by omega)]
        simp only [merge]
        rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
      · rw [detRun_mem (a.Mc c j) O (fC j) (tc hM hfu u) _ _ r' mem' tr hdc y
          (fun e he => by have := hgd.1 e he; omega)]
        simp only [view]; rw [if_neg hy]
  have hSo : ∀ j' < a.L, a.full c j' = true → j' ≠ j → SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' ω mh →
      SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' (lkR (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω xs r' mem' tr) mN := by
    intro j' hj' hf' hjj hSj'
    have hne := hneX j' hj' hf' hjj
    obtain ⟨y, h1, h2, h3, h4, h5⟩ := hSj'
    refine ⟨y, by simp only [lkR, Function.update_of_ne hne]; exact h1, fun k hk => ?_, ?_, h4,
      by simp only [lkR, Function.update_of_ne hne]; exact h5⟩
    · rw [h2 k hk]
      exact (hfr _ (H.lay.2 j' j hjj _ (by omega) (by have := H.lay.1 j'; have := k.isLt; omega))).symm
    · rw [h3]; funext z; simp only [view]; split_ifs with hz
      · exact (hfr _ (H.lay.2 j' j hjj _ (by have := H.lay.1 j'; omega) (by omega))).symm
      · rfl
  refine ⟨?_, fun rh' mh' t' ds' bh' e => ?_,
    fun rh0 mh0 t0 ds0 bh0 e0 j' hj' hf' hjj hS' rh' mh' t' ds' bh' e => ?_⟩
  rotate_left
  · simp only [Prod.mk.injEq, Option.some.injEq] at e
    rw [← e.1.2.1]; exact hSj
  · simp only [Prod.mk.injEq, Option.some.injEq] at e e0
    rw [← e.1.2.1]; rw [← e0.1.2.1] at hS'; exact hSo j' hj' hf' hjj hS'
  refine ⟨svU s, mN, (t ++ []) ++ (ldTr (a.csb j) 990 ++ (relT (a.cbase j) tr ++ svTr (a.csb j) 990)), ds, bh,
    rfl, hh, hcc, hI3', hi, hip, hLL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pgcnt
    rw [fr pgHi (by decide) (by decide) (by decide) (by decide) (by decide),
      fr pgLo (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hpg
  · show _ = ω.r.tr ++ (ldTr (Pb.csb (Pb.lvl X)) 990 ++ (relT (Pb.cbase (Pb.lvl X)) tr ++
      svTr (Pb.csb (Pb.lvl X)) 990))
    rw [← hXd, H.lvl, H.csb, H.cbase, ht, List.append_nil]
  · show (svU s fdR).val = 1 ↔
      (ω.r.fnd || (combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (OblivHT.answer r')).isSome) = true
    rw [efd]
    by_cases hf' : ω.r.fnd = true
    · have h1 : (rh fdR).val = 1 := hfd.2 hf'
      have hA : ansL s = s := by unfold ansL; rw [if_pos (by rw [k2]; exact h1)]
      rw [hA, k2, hf']; simp [h1]
    · have hnf : ¬ (rh fdR).val = 1 := fun h => hf' (hfd.1 h)
      rw [← hans hnf]
      simp only [Bool.not_eq_true] at hf'
      rw [hf', Bool.false_or]
      unfold ansOf
      split_ifs with h <;> simp [h]
  · show svU s anR = (if ω.r.fnd then ω.r.an else
      (combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (OblivHT.answer r')).getD ω.r.an)
    rw [ean]
    by_cases hf' : ω.r.fnd = true
    · have h1 : (rh fdR).val = 1 := hfd.2 hf'
      have hA : ansL s = s := by unfold ansL; rw [if_pos (by rw [k2]; exact h1)]
      rw [hA, k3, if_pos hf', han]
    · have hnf : ¬ (rh fdR).val = 1 := fun h => hf' (hfd.1 h)
      rw [if_neg hf', ← hans hnf]
      rcases (ansL_cases s hw1).2 with h | ⟨he, hn, -, -⟩
      · unfold ansOf; rw [if_pos h]; rfl
      · unfold ansOf; rw [if_neg (by rw [he]; exact hn), he, k3, han]; rfl
  · exact (fr opR (by decide) (by decide) (by decide) (by decide) (by decide)).trans hop
  · exact (fr adR (by decide) (by decide) (by decide) (by decide) (by decide)).trans had
  · exact (fr daR (by decide) (by decide) (by decide) (by decide) (by decide)).trans hda
  · refine ⟨mL, σ, St, hDm, hRep, hVf, hBok, ?_, hMk, hLI'⟩
    intro j' hj' hf' y hy
    by_cases hjj : j' = j
    · rw [hjj, hXd] at hy
      simp only [lkR, Function.update_self, Slot.real.injEq] at hy
      rw [hjj, ← hy]; exact hStj
    · have hy' : ω.sl (bt b.KL (c / b.P0) j') = .real y := by
        simpa only [lkR, Function.update_of_ne (hneX j' hj' hf' hjj)] using hy
      exact hSt j' hj' hf' y hy'
  · intro j' hj' hf' hor
    by_cases hjj : j' = j
    · rw [hjj]; exact hSj
    · exact hSo j' hj' hf' hjj (hS j' hj' hf' (by omega))
  · refine ⟨fun q hq => ?_, hlg.2.1, ?_⟩
    · rw [fr adR (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hlg.1 q hq
    · rw [fr adR (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hlg.2.2
theorem lk_rel (c j X : ℕ) (H : HypF a Pb b c j) (hXd : bt b.KL (c / b.P0) j = X) (fC : ℕ → ℕ)
    (hM : M (X) = a.Mc c j) (hfu : fu (X) = fC j)
    (hcost : ∃ Cb Ce : ℝ, HTCostX (n (X)) m₁ m₂ (M (X))
      (fu (X)) Cb (a.cC j) Ce (a.cSp j))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j ω x)
    (u : Fin (fu (X)) → Tape.Coin (M (X))) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG)
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) ∨
      (Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O
          (extIf b.P0 b.KL b.T c (X) ++ restL b.P0 b.KL WOL.glue b.T c (j + 1))
          (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) ∨
        GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1)
          (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u)
          (cstep a.NP a.hNP (fun k => b.L.getD k [])
            (([PIns.up (detU (skipD a))] ++
              [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x)) := by
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have hX1 : 0 < X := hXd ▸ (fullR_bt _ _ _ hfR).1
  obtain ⟨l₁, l₂, hsplit, hnbe⟩ := sched_fact (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) WOL.glue b.T H.hP H.hK H.hcT hfR
  rw [hXd] at hsplit hnbe
  rcases lk_relX a Pb b O A n M fu Tl Sim κ mU mν mG c j X H.toHypF0 hXd fC hM hfu ω x hG u with h | h | h | h
  · exact Or.inl h
  · right; left
    have e := doom_badX (WPW Pb A n M fu Tl Sim κ mU mν mG) O hX1 l₁ l₂ hnbe _ h
    rw [← hsplit] at e; exact e
  · right; left
    obtain ⟨Cb, Ce, hc⟩ := hcost
    have e := WReach.doom_cost (WPW Pb A n M fu Tl Sim κ mU mν mG) O X (a.cC j : ℝ) (a.cSp j) hX1 hc l₁ l₂ hnbe _ h
    rw [← hsplit] at e; exact e
  · exact Or.inr (Or.inr h.1)
theorem segF (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
    (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
    (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
      (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
    (c j : ℕ) (H : HypF a Pb b c j)
    (hM : M (bt b.KL (c / b.P0) j) = a.Mc c j) (hfu : fu (bt b.KL (c / b.P0) j) = fC j)
    (hcost : ∃ Cb Ce : ℝ, HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j))
      (fu (bt b.KL (c / b.P0) j)) Cb (a.cC j) Ce (a.cSp j)) :
    SegSim (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (lvl b.P0 b.KL WOL.glue b.T c j) (pfD_sLev a O hw fP fC hLw hcC c hlay j).ν
      (fun u => ((pfD_sLev a O hw fP fC hLw hcC c hlay j).prog u).map liftH)
      (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c j)
      (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c (j + 1)) := by
  obtain ⟨e1, e2, e3⟩ := sLev_full a O hw fP fC hLw hcC hlay c j H.hj H.hf
  refine segSim_heq e1 e2 e3 ?_
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have hX1 : 0 < bt b.KL (c / b.P0) j := (fullR_bt _ _ _ hfR).1
  have hlvl : lvl (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T c j =
      (envs (WOL.glue.gl c j) ++ [Ev.lk (bt b.KL (c / b.P0) j)]) ++
        extIf b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) := by
    simp only [lvl, hfR, if_true]
    rfl
  rw [hlvl]
  have hg : SegSim (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      ((envs (WOL.glue.gl c j) ++ [Ev.lk (bt b.KL (c / b.P0) j)]) ++
        extIf b.P0 b.KL b.T c (bt b.KL (c / b.P0) j))
      ((PMF.pure ()).bind fun u => (PMF.uniformOfFintype (Fin (fC j) → Tape.Coin (cLev a c j).M)).map
        fun v => (u, v))
      (fun v : Unit × (Fin (fC j) → Tape.Coin (cLev a c j).M) =>
        ([PIns.up (detU (skipD a))] ++ [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU v.2)] :
          List (PIns (CS w) w)).map liftH)
      (GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j)
      (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c (j + 1)) := by
    refine SegSim.append_supp (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
      (R₁ := fun ω x => Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (extIf b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) ++
        restL b.P0 b.KL WOL.glue b.T c (j + 1)) ω ∨ GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) ω x) ?_ ?_
    · refine SegSim.of_map (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k []) _ _ _ _ _
        (PMF.uniformOfFintype (Fin (fu (bt b.KL (c / b.P0) j)) → Tape.Coin (M (bt b.KL (c / b.P0) j))))
        (fun ω u => evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) (fun _ _ u => ((), tc hM hfu u)) ?_ ?_ ?_
      · intro ω _ _ _
        erw [runF_append, runF_env, PMF.pure_bind]
        simp only [runF, PMF.bind_pure]
        erw [stepF_tape (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) trivial]
        rfl
      · intro _ _ _ _
        have hmt := map_tc (M := M (bt b.KL (c / b.P0) j)) (M' := (cLev a c j).M) hM hfu
        rw [PMF.pure_bind, ← hmt, PMF.map_comp]
        rfl
      · intro ω x hG _ u _
        rcases lk_rel a Pb b O A n M fu Tl Sim κ mU mν mG c j _ H rfl fC hM hfu hcost ω x hG u with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · intro ω x hR _ ω' hω'
      rcases hR with hd | hG
      · right; left
        exact (doom_append (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ _ ω).1 hd ω' hω'
      · by_cases hT : c + 1 = b.T
        · have he : extIf (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) =
              [Ev.ext (bt b.KL (c / b.P0) j)] := by
            rw [extIf, if_pos (Or.inl hT)]
          erw [he] at hω'
          rcases ext_supp a Pb b O A n M fu Tl Sim κ mU mν mG c j H hT ω x hG ω' hω' with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · have hal : aliveB b.KL (bt b.KL (c / b.P0) j) ((c + 1) / b.P0) = true := by
            rw [H.div, alive_iff, (fullR_bt _ _ _ hfR).2.1]; exact ⟨hfR, rfl⟩
          have he : extIf (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [] := by
            rw [extIf, if_neg]; push Not; exact ⟨hT, by rw [hal]; decide⟩
          erw [he] at hω'
          simp only [runF, PMF.support_pure, Set.mem_singleton_iff] at hω'
          subst hω'
          exact Or.inr (Or.inr hG)
  have h := SegSim.or_doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
    ((envs (WOL.glue.gl c j) ++ [Ev.lk (bt b.KL (c / b.P0) j)]) ++
        extIf b.P0 b.KL b.T c (bt b.KL (c / b.P0) j))
    (restL b.P0 b.KL WOL.glue b.T c (j + 1)) _ _
    (GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j)
    (RelL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c (j + 1)) hg (fun ω x hd => Or.inl hd)
  refine SegSim.mono (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k []) h (fun ω x hR _ => ?_) (fun _ _ h _ => h)
  rcases hR with hd | hgd
  · left
    have e := restL_of_lt (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T c H.hjK
    rw [hlvl] at e
    unfold Doom at hd ⊢
    rw [e] at hd; exact hd
  · exact Or.inr hgd
end full
section assembly
open Headline.WAccF Headline.WPre OblivHT OblivHT2
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (fP : ℕ) (fB fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HL : ∀ c, a.due c = true → RLay a p c)
def HypLev (c j : ℕ) : Prop :=
  (a.full c j = true → HypF (withR a p) Pb b c j ∧ M (bt b.KL (c / b.P0) j) = a.Mc c j ∧
      fu (bt b.KL (c / b.P0) j) = fC j ∧
      ∃ Cb Ce : ℝ, HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j))
        (fu (bt b.KL (c / b.P0) j)) Cb (a.cC j) Ce (a.cSp j)) ∧
  (a.full c j = false → fullR b.KL (c / b.P0) j = false)
theorem stepRel_noRebW (c nbB : ℕ) (h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)))
    (hd : ¬ a.due (c + 1) = true) (hKL : b.KL = a.L)
    (hrbd : rbd (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 WOL.glue b.T c = []) (hcT : c < b.T)
    (HA : HypA (withR a p) Pb b (NL := NL) c nbB) (HC : HypC (withR a p) Pb b c)
    (hL8 : 8 * a.L ≤ 2 ^ w)
    (HB : ∀ j < a.L, HypLev (m₁ := m₁) (m₂ := m₂) a p Pb b n M fu fC c j) :
    StepRel (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (νAcc a p fP fB fE fC hdis hlay HL O) (progAcc a p fP fB fE fC hdis hlay HL O) A
      (fun k => b.L.getD k []) (acc b.P0 b.KL WOL.glue b.T)
      (RelA (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue) c := by
  refine stepRel_noRebL a p fP fB fE fC hdis hlay HL O (WPW Pb A n M fu Tl Sim κ mU mν mG) A (fun k => b.L.getD k []) WOL.glue b.P0 b.T b.KL
    (RelA (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue)
    (RelL (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c) c h hd hKL hrbd ?_ ?_ ?_
  · exact segA (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG c nbB HA hcT
  · intro j hj
    have hjK : j < b.KL := by omega
    rcases hfj : a.full c j with _ | _
    · exact segE (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG h.1.hw fP fC h.1.hLw h.1.hcC hlay c j hj hjK hfj
        ((HB j hj).2 hfj) hL8
    · obtain ⟨HF, hM, hfu, hcost⟩ := (HB j hj).1 hfj
      exact segF (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG h.1.hw fP fC h.1.hLw h.1.hcC hlay c j HF hM hfu hcost
  · exact segC (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG c HC (by rw [hKL]; rfl) hrbd
end assembly
end Headline.WRelF
end
section
set_option autoImplicit false
namespace Headline.WRelI
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section small
variable {w : ℕ}
theorem htcost_sp {n m₁ m₂ K : ℕ} {M : Machine w K} {f : ℕ} {Cb Cl Ce : ℝ} {S S' : ℕ}
    (h : OblivHT2.HTCostX n m₁ m₂ M f Cb Cl Ce S) (hS : S ≤ S') :
    OblivHT2.HTCostX n m₁ m₂ M f Cb Cl Ce S' := fun O a T π x hx => by
  obtain ⟨h1, h2, h3, h4⟩ := h O a T π x hx
  exact ⟨h1, h2, h3, fun e he => lt_of_lt_of_le (h4 e he) hS⟩
theorem ahyp_withR {a : APar w} (p : RPar w) {c : ℕ} (H : AHyp a c) : AHyp (withR a p) c :=
  ⟨H.hw, H.hLw, H.hcC, H.hc, H.hCP, H.hlL, H.hlI, H.hIL, H.hII⟩
theorem nEs_le (d : ℕ → Bool) (E : ℕ) : ∀ c, nEs d (fun _ => E) c ≤ E
  | 0 => Nat.zero_le _
  | c + 1 => by
    simp only [nEs]; split_ifs
    · exact le_rfl
    · exact nEs_le d E c
end small
section gen
variable {w : ℕ} (I : Inst.IPar w)
def GkA (a : APar w) (b : BP) (c : ℕ) : Prop :=
  gokT a.SpP (a.CP c) (sumLen b.L (b.ipF c))
    ((List.range (Dict.cnt (a.pL c))).map fun k => b.L.getD (b.ipF c + k) []) = true
def GkC (a : APar w) (b : BP) (c : ℕ) : Prop :=
  gokT a.SpP (a.CP c) (sumLen b.L (b.ipF c + Dict.cnt (a.pL c)))
    ((List.range (Dict.cnt (a.pI c))).map fun k => b.L.getD (b.ipF c + Dict.cnt (a.pL c) + k) []) = true
def GkL (a : APar w) (b : BP) (T : ℕ) : Prop := ∀ c < T, GkA a b c ∧ GkC a b c
variable (p : RPar w) (Q : WOL.Pub w) (srcs : ℕ → List ℕ) (T : ℕ) (L : List Trace) (ip : ℕ → ℕ)
theorem hypA_gen (c : ℕ) {NL : ℕ} (hA : AHyp I.toA c) (hK8 : 8 * I.K ≤ 2 ^ w) (hNL : NL < 2 ^ w)
    (hnb : nEs (due I.P0) I.nE c < 2 ^ I.nbB) (hNP : I.bB + 3 * max (nEs (due I.P0) I.nE c) 1 ≤ I.NP)
    (hg : GkA I.toA (bpG I T L ip) c) :
    HypA (withR I.toA p) (PbG I Q srcs) (bpG I T L ip) (NL := NL) c I.nbB where
  ah := ahyp_withR p hA
  hL8 := hK8
  hNL := hNL
  pL := rfl
  nb := hnb
  lv := lA_mono (Nat.le_succ _)
  NPb := hNP
  baseP := rfl
  sbP := rfl
  nL := rfl
  gk := hg
  sp := inst_sp' I p
theorem hypC_gen (c : ℕ) (hA : AHyp I.toA c) (hP : 0 < I.P0) (hlv : I.P0 < 2 ^ I.lv)
    (hNP : I.bB + 3 * max (nEs (due I.P0) I.nE c) 1 ≤ I.NP) (hd : due I.P0 (c + 1) = false)
    (hip : ip (c + 1) = ip c + Dict.cnt (I.toA.pL c) + Dict.cnt (I.toA.pI c))
    (hg : GkC I.toA (bpG I T L ip) c) :
    HypC (withR I.toA p) (PbG I Q srcs) (bpG I T L ip) c where
  ah := ahyp_withR p hA
  pI := rfl
  cD := by
    show cDs (due I.P0) c + 1 < 2 ^ I.lv
    rw [cDs_eq hP]
    have := Nat.mod_lt c hP; omega
  bB := le_rfl
  NPb := hNP
  cDs := by
    show cDs (due I.P0) (c + 1) = cDs (due I.P0) c + 1
    rw [cDs, if_neg (by rw [hd]; exact Bool.false_ne_true)]
  nEs := by
    show nEs (due I.P0) I.nE (c + 1) = nEs (due I.P0) I.nE c
    rw [nEs, if_neg (by rw [hd]; exact Bool.false_ne_true)]
  due := hd
  Pdue := hd
  div := div_acc hP hd
  full := by
    funext j
    show fullR I.K ((c + 1) / I.P0) j = fullR I.K (c / I.P0) j
    rw [div_acc hP hd]
  baseP := rfl
  sbP := rfl
  nI := rfl
  ipS := hip
  gk := hg
theorem hypF_gen (c j : ℕ) (hj : j < I.K) (hf : I.toA.full c j = true) (hK8 : 8 * I.K ≤ 2 ^ w)
    (hw : 990 < 2 ^ w) (hP : 0 < I.P0) (hK : 0 < I.K) (hcT : c < T) (hd : due I.P0 (c + 1) = false)
    (hs : srcs c = []) :
    HypF (withR I.toA p) (PbG I Q srcs) (bpG I T L ip) c j where
  hj := hj
  hjK := hj
  hf := hf
  full := fun _ => rfl
  hL8 := hK8
  hw := hw
  hP := hP
  hK := hK
  hcT := hcT
  div := div_acc hP hd
  lay := inst_layL' I p
  lvl := (fullR_bt I.K _ j hf).2.1
  csb := rfl
  cbase := rfl
  nsrc := hs
end gen
section data
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem P0_eq : (hJ hX hC h).P0 = 2 ^ l0 lam := rfl
theorem nE_eq : (hJ hX hC h).nE = fun _ => EE N lam := rfl
theorem lv_eq : (hJ hX hC h).lv = l0 lam + 1 := rfl
theorem NP_eq : (hJ hX hC h).NP = (hJ hX hC h).bB + 3 * EE N lam := rfl
theorem nbB_eq : (hJ hX hC h).nbB = Nat.log 2 (EE N lam) + 1 := rfl
theorem srcsI_ndue (c : ℕ) (hd : due (2 ^ l0 lam) (c + 1) = false) : srcsI hX hC h c = [] := by
  rw [srcsI, if_neg (by rw [hd]; exact Bool.false_ne_true)]
end data
section lay
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem hdisJ : (aJ hX hC h).baseP + (aJ hX hC h).SpP ≤ (aJ hX hC h).sbP ∨
    (aJ hX hC h).sbP + 990 ≤ (aJ hX hC h).baseP := (hJ hX hC h).hdis
theorem hlayJ : ∀ j < (aJ hX hC h).L, ∀ x, (((aJ hX hC h).csb j ≤ x ∧ x < (aJ hX hC h).csb j + 990) ∨
    ((aJ hX hC h).cbase j ≤ x ∧ x < (aJ hX hC h).cbase j + (aJ hX hC h).cSp j)) →
    (x < (aJ hX hC h).baseP ∨ (aJ hX hC h).baseP + (aJ hX hC h).SpP ≤ x) ∧
      (x < (aJ hX hC h).sbP ∨ (aJ hX hC h).sbP + 960 ≤ x) := (hJ hX hC h).hlay
theorem gates_mkI {I : Inst.IPar w} {nT : ℕ → ℕ} {n2 m₁ m₂ : ℕ} (hR : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ cc ∈ [(mkI I nT n2 m₁ m₂ hC).cA c, (mkI I nT n2 m₁ m₂ hC).cB c, (mkI I nT n2 m₁ m₂ hC).cC c],
      ∀ g ∈ cc, ∀ i, (mkI I nT n2 m₁ m₂ hC).zb ≤ g.addr i := by
  intro cc hcc g hg i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcc
  rcases hcc with rfl | rfl | rfl
  · exact cA_addr hC c g hg i
  · have := cB_addr hC hR c g hg i; unfold aD1 aW1 aD2 at this
    show I.zb ≤ _; omega
  · exact cC_addr hC c g hg i
theorem HLJ : ∀ c, (aJ hX hC h).due c = true → RLay (aJ hX hC h) (pJ hX hC h) c := fun c _ =>
  (hJ hX hC h).rlay c (K_pos h)
    (gates_mkI hC (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)) c)
end lay
section hyp
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h in
theorem c_lt (T c : ℕ) (hT : T ≤ 2 ^ w) (hcT : c < T) : c + 1 < 2 ^ w * 2 ^ w := by
  have : 2 ≤ 2 ^ w := le_trans (by norm_num) (w990 h).le
  nlinarith
theorem nEf_le (c : ℕ) : nEs (due (hJ hX hC h).P0) (hJ hX hC h).nE c ≤ EE N lam := by
  rw [nE_eq]; exact nEs_le _ _ c
theorem NPb (c : ℕ) :
    (hJ hX hC h).bB + 3 * max (nEs (due (hJ hX hC h).P0) (hJ hX hC h).nE c) 1 ≤ (hJ hX hC h).NP := by
  have hE1 := E_pos (N := N) (lam := lam)
  have h1 := nEf_le hX hC h c
  rw [NP_eq]
  have : max (nEs (due (hJ hX hC h).P0) (hJ hX hC h).nE c) 1 ≤ EE N lam := max_le h1 hE1
  omega
theorem due_eq : (hJ hX hC h).toA.due = due (2 ^ l0 lam) := rfl
theorem ipI_succ (c : ℕ) (hA : AHyp (aJ hX hC h) c) (hd : due (2 ^ l0 lam) (c + 1) = false) :
    ipI hX hC h (c + 1) = ipI hX hC h c + Dict.cnt ((aJ hX hC h).pL c) + Dict.cnt ((aJ hX hC h).pI c) := by
  have hnd : ¬ (aJ hX hC h).due (c + 1) = true := by
    rw [due_eq, hd]; exact Bool.false_ne_true
  rw [ipI, Finset.sum_range_succ, ← ipI, nR, if_pos ⟨hA, fun hd' => absurd hd' hnd⟩, if_neg hnd,
    Nat.add_zero, Nat.add_assoc]
theorem hypLev (Q : WOL.Pub w) (T : ℕ) (L : List Trace) (hT : T ≤ 2 ^ w) (c : ℕ) (hcT : c < T)
    (hd : due (2 ^ l0 lam) (c + 1) = false) (j : ℕ) (hj : j < (aJ hX hC h).L) :
    HypLev (m₁ := mS lam) (m₂ := mS lam) (aJ hX hC h) (pJ hX hC h) (PbI hX hC h Q) (bpI hX hC h T L)
      (WInst.nW N lam) (WInst.MW hX h) (WInst.fW hX h) (fCv hX h) c j := by
  refine ⟨fun hf => ?_, fun hf => hf⟩
  have hd' : due (hJ hX hC h).P0 (c + 1) = false := by rw [P0_eq]; exact hd
  have HF := hypF_gen (hJ hX hC h) (pJ hX hC h) Q (srcsI hX hC h) T L (ipI hX hC h) c j hj hf (K_le_N h)
    (w990 h) (by rw [P0_eq]; exact P0_pos) (K_pos h) hcT hd' (srcsI_ndue hX hC h c hd)
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  obtain ⟨hb1, hbt, hbr⟩ := fullR_bt (KK N lam) _ j hfR
  have hXw : bt (KK N lam) (c / 2 ^ l0 lam) j < 2 ^ w :=
    lt_of_le_of_lt hbr (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hcT hT))
  refine ⟨HF, ?_, ?_, ?_⟩
  · show (if bt (KK N lam) (c / 2 ^ l0 lam) j < 2 ^ w then
        Mlv hX h (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) (bt (KK N lam) (c / 2 ^ l0 lam) j)
        else Headline.WHyb.haltM) = Mlv hX h j (bt (KK N lam) (c / 2 ^ l0 lam) j)
    rw [if_pos hXw, hbt]
  · show fCv hX h (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) = fCv hX h j
    rw [hbt]
  · have hspec := ((Classical.choose_spec (Classical.choose_spec
      (hX w (nTv N lam j) lam h.hlam (nT_ge h j) (nT_le h j) h.hw))) _ hXw).2.1
    refine ⟨2 ^ 1140 * (nTv N lam j : ℝ) * (1 + (Nat.clog 2 (nTv N lam j) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2),
      2 ^ 1140 * (nTv N lam j : ℝ) * (1 + (Nat.clog 2 (nTv N lam j) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2), ?_⟩
    show OblivHT2.HTCostX (nTv N lam (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j))) (mS lam) (mS lam)
      (if bt (KK N lam) (c / 2 ^ l0 lam) j < 2 ^ w then
        Mlv hX h (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) (bt (KK N lam) (c / 2 ^ l0 lam) j)
        else Headline.WHyb.haltM)
      (fCv hX h (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)))
      (2 ^ 1140 * (nTv N lam j : ℝ) * (1 + (Nat.clog 2 (nTv N lam j) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
      ((cCLv j : ℕ) : ℝ)
      (2 ^ 1140 * (nTv N lam j : ℝ) * (1 + (Nat.clog 2 (nTv N lam j) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2)) (cSpv N lam j)
    rw [if_pos hXw, hbt]
    have e : ((cCLv j : ℕ) : ℝ) = (2 : ℝ) ^ 1140 := by rw [cCLv, Nat.cast_pow, Nat.cast_ofNat]
    rw [e]
    exact htcost_sp hspec (sp_le j)
end hyp
section guardI
open Headline.Dict
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem idealRun_snd {N' : ℕ} (B : Adversary w N') (S : ℕ → Trace) :
    ∀ (T : ℕ) (D : Fin N' → Word w) (hs : Hist w),
      (idealRun B S T D hs).map Prod.snd = hs.map Prod.snd ++ (List.range' hs.length T).map S
  | 0, _, hs => by simp [idealRun]
  | T + 1, D, hs => by
    simp only [idealRun]
    rw [idealRun_snd B S T]
    simp [List.range'_succ]
theorem cntA (c : ℕ) : cnt ((aJ hX hC h).pL c) + cnt ((aJ hX hC h).pI c) =
    lkc (l0 lam + 1) 0 + (nbBv N lam + 3) + (3 + icnt (l0 lam + 1) 0 (cDs (due (2 ^ l0 lam)) c)) := by
  rw [show (aJ hX hC h).pL c = lookupP (l0 lam + 1) (cDs (due (2 ^ l0 lam)) c) (hJ hX hC h).bB
      (nEs (due (2 ^ l0 lam)) (hJ hX hC h).nE c) (nbBv N lam) from rfl,
    show (aJ hX hC h).pI c = insertP (l0 lam + 1) (cDs (due (2 ^ l0 lam)) c) from rfl,
    cnt_lookupP, cnt_insertP]
theorem cnt_qB (b j : ℕ) : cnt (XLoop.qB (w := w) b j) ≤ 1 := by
  cases j <;> simp [XLoop.qB, cnt]
theorem nRb_le (c : ℕ) : nRb (pJ hX hC h) c ≤ rqR N lam := by
  unfold nRb
  have e1 : ∀ j, cnt (XLoop.qX (w := w) (pJ hX hC h).xa0 j) = 1 := fun _ => rfl
  have e2 : (pJ hX hC h).nX = NPv N lam := rfl
  have e3 : (pJ hX hC h).nB c = 3 * EE N lam := rfl
  simp only [e1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, e2, e3]
  have : ∑ j ∈ Finset.range (3 * EE N lam + 1), cnt (XLoop.qB (w := w) (pJ hX hC h).bB j) ≤
      ∑ _j ∈ Finset.range (3 * EE N lam + 1), 1 := Finset.sum_le_sum fun j _ => cnt_qB _ _
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
  unfold rqR; omega
theorem nR_le_gen (a : APar w) (p : RPar w) (i : ℕ) : nR a p i ≤ cnt (a.pL i) + cnt (a.pI i) +
    (if a.due (i + 1) = true then nRb p (i + 1) else 0) := by
  unfold nR
  split_ifs <;> omega
theorem nR_le (i : ℕ) : nR (aJ hX hC h) (pJ hX hC h) i ≤ cnt ((aJ hX hC h).pL i) + cnt ((aJ hX hC h).pI i) +
    (if due (2 ^ l0 lam) (i + 1) = true then rqR N lam else 0) := by
  have h1 := nR_le_gen (aJ hX hC h) (pJ hX hC h) i
  rw [due_eq] at h1
  have h2 := nRb_le hX hC h (i + 1)
  split_ifs at h1 ⊢ <;> omega
theorem ip_le_RqP : ∀ c, ipI hX hC h c + cnt ((aJ hX hC h).pL c) + cnt ((aJ hX hC h).pI c) ≤ RqP N lam c
  | 0 => by
    have h0 := cntA hX hC h 0
    have e0 : ipI hX hC h 0 = 0 := by simp [ipI]
    have e1 : RqP N lam 0 = rqC N lam 0 := by simp [RqP]
    rw [e0, e1, rqC]
    omega
  | c + 1 => by
    have ih := ip_le_RqP c
    have h1 := nR_le hX hC h c
    have h2 := cntA hX hC h c
    have h3 := cntA hX hC h (c + 1)
    rw [ipI, Finset.sum_range_succ, ← ipI, RqP, Finset.sum_range_succ, ← RqP]
    have e : rqC N lam (c + 1) = lkc (l0 lam + 1) 0 + (nbBv N lam + 3) +
        (3 + icnt (l0 lam + 1) 0 (cDs (due (2 ^ l0 lam)) (c + 1))) +
        (if due (2 ^ l0 lam) (c + 1) = true then rqR N lam else 0) := by
      unfold rqC; split_ifs <;> simp_all
    omega
theorem ip_le_T (T : ℕ) (hT : T ≤ 2 ^ w) (c : ℕ) (hcT : c < T) :
    ipI hX hC h c + cnt ((aJ hX hC h).pL c) + cnt ((aJ hX hC h).pI c) ≤ ipI hX hC h T := by
  have hA := ahyp_all hX hC h c (c_lt h T c hT hcT)
  have h1 : cnt ((aJ hX hC h).pL c) + cnt ((aJ hX hC h).pI c) ≤ nR (aJ hX hC h) (pJ hX hC h) c := by
    unfold nR
    rw [if_pos ⟨hA, fun hd => rhyp_all hX hC h (c + 1)⟩]
    omega
  have h2 : ipI hX hC h (c + 1) ≤ ipI hX hC h T :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hcT)
  rw [ipI, Finset.sum_range_succ, ← ipI] at h2
  omega
variable (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include ht in
theorem gokT_blk {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T' : ℕ)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B T') (idealExp Sim B T') 0) (L : List Trace)
    (hL : L ∈ (Sim T').support) (i n c : ℕ) (hin : i + n ≤ T') (hc : c ≤ 2 ^ w) (hq : i + n ≤ RqP N lam c) :
    gokT (2 ^ 1100 * (NPv N lam + 1)) (budP w N lam c) (sumLen L i)
      ((List.range n).map fun k => L.getD (i + k) []) = true := by
  set S : ℕ → Trace := fun k => L.getD k [] with hSdef
  set hs := idealRun B S T' (fun _ => Word.zero w) [] with hhs
  have hh : some hs ∈ (idealExp Sim B T').support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨L, hL, rfl⟩
  have hsnd : hs.map Prod.snd = (List.range' 0 T').map S := by
    rw [hhs, idealRun_snd]; simp
  have hlen : hs.length = T' := by
    have := congrArg List.length hsnd; simpa using this
  have hget : ∀ k (hk : k < hs.length), (hs[k]).2 = S k := by
    intro k hk
    have := congrArg (fun l => l[k]?) hsnd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simp; omega)] at this
    simpa using this
  have hp : hs.take i ++ (hs.drop i).take n <+: hs := by
    rw [← List.take_add]; exact List.take_prefix _ _
  have hq' : (hs.take i ++ (hs.drop i).take n).length ≤ RqP N lam c := by
    rw [← List.take_add, List.length_take]; omega
  have hg := Headline.PGuard.P_gok_ideal' hC h ht hS hs hh (hs.take i) ((hs.drop i).take n) hp c hc hq'
  rw [gok_eq_gokT] at hg
  have e1 : ((hs.take i).map fun x => x.2.length).sum = sumLen L i := by
    unfold sumLen
    congr 1
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_take, List.getElem_range]
      rw [hget k (by simp at hk1; omega)]
  have e2 : ((hs.drop i).take n).map Prod.snd = (List.range n).map fun k => L.getD (i + k) [] := by
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
      rw [hget (i + k) (by simp at hk1; omega)]
  rw [e1, e2] at hg
  exact hg
include ht in
theorem gkL_of_supp {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) :
    GkL (aJ hX hC h) (bpI hX hC h T L) T := by
  intro c hcT
  have h1 := ip_le_T hX hC h T hT c hcT
  have h2 := ip_le_RqP hX hC h c
  have hc : c ≤ 2 ^ w := by omega
  refine ⟨?_, ?_⟩
  · exact gokT_blk hC h ht B _ hS L hL (ipI hX hC h c) (cnt ((aJ hX hC h).pL c)) c (by omega) hc (by omega)
  · exact gokT_blk hC h ht B _ hS L hL (ipI hX hC h c + cnt ((aJ hX hC h).pL c)) (cnt ((aJ hX hC h).pI c)) c
      (by omega) hc (by omega)
end guardI
section step
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem stepRel_noRebI (Q : WOL.Pub w) (O : Oracle w) {NL : ℕ} (A : Adversary w NL) (hNL : NL ≤ 2 ^ w - 1)
    (Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
    (κ : (i : ℕ) → OblivHT2.StashKernel w (WInst.nW N lam i) (mS lam) (mS lam)) (mU : ℕ → Type)
    (mν : (i : ℕ) → PMF (mU i))
    (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (WInst.nW N lam i) → OblivHT.Elem w)
    (T : ℕ) (L : List Trace) (hT : T ≤ 2 ^ w) (hgk : GkL (aJ hX hC h) (bpI hX hC h T L) T)
    (c : ℕ) (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = false) :
    WSim.StepRel (WPW (PbI hX hC h Q) A (WInst.nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ mU mν mG) O
      (aJ hX hC h).NP (aJ hX hC h).hNP
      (νAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h) (hlayJ hX hC h)
        (HLJ hX hC h) O)
      (progAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h) (hlayJ hX hC h)
        (HLJ hX hC h) O) A
      (fun k => L.getD k []) (acc (2 ^ l0 lam) (KK N lam) WOL.glue T)
      (RelA (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L)
        (WPW (PbI hX hC h Q) A (WInst.nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ mU mν mG) (fun r => r) O
        WOL.glue) c := by
  have hd' : due (hJ hX hC h).P0 (c + 1) = false := by rw [P0_eq]; exact hd
  have hnd : ¬ (aJ hX hC h).due (c + 1) = true := by rw [due_eq, hd]; exact Bool.false_ne_true
  have hA := ahyp_all hX hC h c (c_lt h T c hT hcT)
  have HA := hypA_gen (hJ hX hC h) (pJ hX hC h) Q (srcsI hX hC h) T L (ipI hX hC h) c (NL := NL) hA (K_le_N h)
    (by have := Nat.two_pow_pos w; omega)
    (by rw [nbB_eq]; exact lt_of_le_of_lt (nEf_le hX hC h c) (Nat.lt_pow_succ_log_self (by norm_num) _))
    (NPb hX hC h c) (hgk c hcT).1
  have HC := hypC_gen (hJ hX hC h) (pJ hX hC h) Q (srcsI hX hC h) T L (ipI hX hC h) c hA
    (by rw [P0_eq]; exact P0_pos) (by rw [P0_eq, lv_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    (NPb hX hC h c) hd' (ipI_succ hX hC h c hA hd) (hgk c hcT).2
  have hrbd : rbd (Lab := WOL.WLab) (bpI hX hC h T L).P0 WOL.glue (bpI hX hC h T L).T c = [] := by
    rw [rbd, if_neg (by rw [show (bpI hX hC h T L).P0 = 2 ^ l0 lam from rfl, hd]; exact Bool.false_ne_true)]
  exact stepRel_noRebW (aJ hX hC h) (pJ hX hC h) (PbI hX hC h Q) (bpI hX hC h T L) O A (WInst.nW N lam)
    (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ mU mν mG (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h)
    (hdisJ hX hC h) (hlayJ hX hC h) (HLJ hX hC h) c (hJ hX hC h).nbB
    ⟨hA, fun hd' => absurd hd' hnd⟩ hnd rfl hrbd hcT HA HC
    (K_le_N h) (fun j hj => hypLev hX hC h Q T L hT c hcT hd j hj)
theorem stepRel_noRebI_wpar (Q : WOL.Pub w) (O : Oracle w) (A : Adversary w N) (hNL : N ≤ 2 ^ w - 1)
    (T : ℕ) (L : List Trace) (hT : T ≤ 2 ^ w) (hgk : GkL (aJ hX hC h) (bpI hX hC h T L) T)
    (c : ℕ) (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = false) :
    WSim.StepRel (WInst.wpar hX hC h T (WOL.wol (PbI hX hC h Q) A (WInst.n1W hX hC h))) O
      (aJ hX hC h).NP (aJ hX hC h).hNP
      (νAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h) (hlayJ hX hC h)
        (HLJ hX hC h) O)
      (progAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h) (hlayJ hX hC h)
        (HLJ hX hC h) O) A
      (fun k => L.getD k []) (acc (2 ^ l0 lam) (KK N lam) WOL.glue T)
      (RelA (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L)
        (WInst.wpar hX hC h T (WOL.wol (PbI hX hC h Q) A (WInst.n1W hX hC h))) (fun r => r) O
        WOL.glue) c := by
  exact stepRel_noRebI hX hC h Q O A hNL _ _ _ _ _ _ T L hT hgk c hcT hd
theorem stepRel_noRebS (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (Q : WOL.Pub w) (O : Oracle w)
    (A : Adversary w N) (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam))
    (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support)
    (c : ℕ) (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = false) :
    WSim.StepRel (WInst.wpar hX hC h T (WOL.wol (PbI hX hC h Q) A (WInst.n1W hX hC h))) O
      (aJ hX hC h).NP (aJ hX hC h).hNP
      (νAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h) (hlayJ hX hC h)
        (HLJ hX hC h) O)
      (progAcc (aJ hX hC h) (pJ hX hC h) (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h) (hlayJ hX hC h)
        (HLJ hX hC h) O) A
      (fun k => L.getD k []) (acc (2 ^ l0 lam) (KK N lam) WOL.glue T)
      (RelA (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L)
        (WInst.wpar hX hC h T (WOL.wol (PbI hX hC h Q) A (WInst.n1W hX hC h))) (fun r => r) O
        WOL.glue) c :=
  stepRel_noRebI_wpar hX hC h Q O A hNL T L hT (gkL_of_supp hX hC h ht B T hT hS L hL) c hcT hd
end step
end Headline.WRelI
end
section
set_option autoImplicit false
namespace Headline.PData
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access Headline.BCall Headline.RSeg Headline.Rebuild Headline.PProc Headline.PForm Headline.PRun
variable {w : ℕ}
section bridge
variable {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP} {N : Machine w 1021}
  {O : Oracle w}
noncomputable def toDD {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d : PFormD bP SpP sbP MP fP NP hNP S mi mo n) : DD w := ⟨d.V, d.ν, d.prog⟩
theorem toDD_dite {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) :
    toDD (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo n d1 d2) =
      @dite _ c dec (fun h => toDD (d1 h)) (fun h => toDD (d2 h)) := by
  by_cases h : c
  · rw [PFormD.dite_pos _ _ h]; show toDD (d1 h) = _; rw [dif_pos h]
  · rw [PFormD.dite_neg _ _ h]; show toDD (d2 h) = _; rw [dif_neg h]
theorem toDD_chain (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md 0) :
    ∀ n, toDD (PFormD.chain bP SpP sbP MP fP NP hNP I s md hI h n) = ddChain (fun j => toDD (h j)) n
  | 0 => rfl
  | n + 1 => by
    show ddComp (toDD (PFormD.chain bP SpP sbP MP fP NP hNP I s md hI h n)) (toDD (h n)) = _
    rw [toDD_chain I s md hI h n]; rfl
theorem toDD_chainN (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j)) :
    ∀ k, toDD (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k) = ddChain (fun j => toDD (h j)) k
  | 0 => rfl
  | k + 1 => by
    show ddComp (toDD (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k)) (toDD (h k)) = _
    rw [toDD_chainN I s md hI n h k]; rfl
theorem toDD_chainN' (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j))
    (k : ℕ) : (⟨(PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).V,
      (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).ν,
      (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).prog⟩ : DD w) = ddChain (fun j => toDD (h j)) k :=
  toDD_chainN I s md hI n h k
end bridge
section loopB
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
theorem toDD_loop (hPhi : ∀ r r', PForm.HiEq r r' → InP r → InP r') (hG : ∀ j < n, GAv bP SpP sbP (g j)) :
    toDD (PFormD.loop bP SpP sbP MP fP NP hNP hdis N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI hPhi hG) =
      ddLoop bP SpP C q g n := by
  dsimp only [PFormD.loop, toDD, PFormD.congr, PFormD.cnt_eq]
  rw [toDD_chainN']
  unfold ddLoop
  congr 1; funext j
  refine (toDD_dite _ _).trans ?_
  split_ifs <;> rfl
end loopB
section instA
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem toDD_sLev (j : ℕ) : toDD (pfD_sLev a O hw fP fC hLw hcC c hlay j) = ddLev a O fC c j := by
  refine (toDD_dite _ _).trans ?_
  unfold ddLev
  by_cases hj : j < a.L
  · rw [dif_pos hj, if_pos hj]
    refine (toDD_dite _ _).trans ?_
    by_cases hf : a.full c j = true
    · rw [dif_pos hf, if_pos hf]; rfl
    · rw [dif_neg hf, if_neg hf]; rfl
  · rw [dif_neg hj, if_neg hj]; rfl
theorem toDD_sLoop : toDD (pfD_sLoop a O hw fP fC hLw hcC c hlay) = ddLoopL a O fC c := by
  calc toDD (pfD_sLoop a O hw fP fC hLw hcC c hlay)
      = ddComp (toDD (PFormD.chain _ _ _ _ _ _ _ (I3 c) (sLev a O hw fC hLw hcC c) .spl (qi_I3 a c _)
          (pfD_sLev a O hw fP fC hLw hcC c hlay) a.L)) (ddSkip (lvU a)) := rfl
    _ = _ := by
      rw [toDD_chain]
      unfold ddLoopL
      congr 2
      funext j
      exact toDD_sLev a O hw fP fC hLw hcC c hlay j
theorem toDD_accS (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    toDD (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII) = ddAccS a O fC c := by
  calc toDD (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII)
      = ddAccSL a c (toDD (pfD_sLoop a O hw fP fC hLw hcC c hlay)) := rfl
    _ = _ := by rw [toDD_sLoop]; rfl
theorem toDD_accF (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
    (hdue : a.due (c + 1) = false) :
    toDD (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue) = ddAccF a O fC c := by
  calc toDD (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue)
      = ddComp (toDD (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII))
          (ddComp (ddSkip (dueU a)) (ddSkip ansU)) := rfl
    _ = _ := by rw [toDD_accS]; rfl
end instA
section instR
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem toDD_sLevX (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c j : ℕ) :
    toDD (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j) = ddLevX a p O fE c j := by
  refine (toDD_dite _ _).trans ?_
  unfold ddLevX
  by_cases hj : j < a.L
  · rw [dif_pos hj, if_pos hj]
    refine (toDD_dite _ _).trans ?_
    by_cases hx : p.xl c j = true
    · rw [dif_pos hx, if_pos hx]; rfl
    · rw [dif_neg hx, if_neg hx]; rfl
  · rw [dif_neg hj, if_neg hj]; rfl
theorem toDD_sXl (c : ℕ) (hnX : p.nX < 2 ^ w) (hCX : p.CX c < 2 ^ w * 2 ^ w)
    (hxo : ∀ j < p.nX, Av a (p.xout + j)) :
    toDD (pfD_sXl a p O hw fP hdis c hnX hCX hxo) = ddLoop a.baseP a.SpP (p.CX c) (qX p.xa0) (gX p.xout) p.nX :=
  by refine toDD_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
     all_goals first | exact inL_hi 12 c | exact fun j hj => hxo j hj
theorem toDD_sBl (c : ℕ) (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w)
    (hsr : ∀ j < p.nB c + 1, Av a (p.src + j)) :
    toDD (pfD_sBl a p O hw fP hdis c hnB hCB hsr) =
      ddLoop a.baseP a.SpP (p.CB c) (qB p.bB) (gB p.src) (p.nB c + 1) :=
  by refine toDD_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
     all_goals first | exact inL_hi 27 c | exact fun j hj => hsr j hj
end instR
section instW
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem toDD_rbS (c : ℕ) (H : RHyp a p c) (HL : RLay a p c) :
    toDD (pfD_rbS a p O fP fB fE hdis hlay c H HL) = ddRb a p O fB fE c := by
  calc toDD (pfD_rbS a p O fP fB fE hdis hlay c H HL)
      = ddRbL a p O fB c (toDD (pfD_sXl a p O H.hw fP hdis c H.hnX H.hCX HL.xo))
          (toDD (PFormD.chain _ _ _ _ _ _ _ (I16 c) (sLevX a p O H.hw fE H.hLw H.hcCE c) .spl
            (fun j => qi_I16 a _ c j) (pfD_sLevX a p O H.hw fP hlay fE H.hLw H.hcCE c) a.L))
          (toDD (pfD_sBl a p O H.hw fP hdis c H.hnB H.hCB HL.sr)) := rfl
    _ = _ := by
      rw [toDD_sXl, toDD_sBl, toDD_chain]
      unfold ddRb
      congr 2
      funext j
      exact toDD_sLevX a p O H.hw fP hlay fE H.hLw H.hcCE c j
theorem toDD_accR (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true)
    (HL : RLay a p (c + 1)) :
    toDD (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hdue HL) = ddAccR a p O fB fE fC c := by
  calc toDD (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hdue HL)
      = ddComp (toDD (pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII))
          (ddComp (ddSkip (dueU (withR a p))) (ddComp (toDD (pfD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL))
            (ddSkip ansU))) := rfl
    _ = _ := congrArg₂ (fun X Y => ddComp X (ddComp (ddSkip (dueU (withR a p))) (ddComp Y (ddSkip ansU))))
        (toDD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII)
        (toDD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL)
variable (HL : ∀ c, a.due c = true → RLay a p c)
theorem toDD_accFam (c : ℕ) : toDD (pfD_accFam a p fP fB fE fC hdis hlay HL O c) = ddAcc a p O fB fE fC c := by
  refine (toDD_dite _ _).trans ?_
  unfold ddAcc
  by_cases h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1))
  · rw [dif_pos h, if_pos h]
    refine (toDD_dite _ _).trans ?_
    by_cases hd : a.due (c + 1) = true
    · rw [dif_pos hd, if_pos hd]
      exact toDD_accR a p O fP fB fE fC hdis hlay c h.1 (h.2 hd) hd (HL (c + 1) hd)
    · rw [dif_neg hd, if_neg hd]
      exact toDD_accF (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hdis hlay h.1.hc h.1.hCP h.1.hlL h.1.hlI
        h.1.hIL h.1.hII _
  · rw [dif_neg h, if_neg h]; rfl
theorem accM_eq (c : ℕ) :
    (⟨VAcc a p fP fB fE fC hdis hlay HL O c, νAcc a p fP fB fE fC hdis hlay HL O c,
      progAcc a p fP fB fE fC hdis hlay HL O c⟩ : DD w) = ddAcc a p O fB fE fC c :=
  toDD_accFam a p O fP fB fE fC hdis hlay HL c
theorem accM_transfer
    (Φ : (V : ℕ → Type) → (∀ c, PMF (V c)) → (∀ c, V c → List (PIns (CS w) w)) → Prop)
    (h : Φ (VAcc a p fP fB fE fC hdis hlay HL O) (νAcc a p fP fB fE fC hdis hlay HL O)
      (progAcc a p fP fB fE fC hdis hlay HL O)) :
    Φ (VAccM a p O fB fE fC) (νAccM a p O fB fE fC) (progAccM a p O fB fE fC) := by
  have key : ∀ F : ℕ → DD w, F = ddAcc a p O fB fE fC →
      Φ (fun c => (F c).1) (fun c => (F c).2.1) (fun c => (F c).2.2) →
        Φ (VAccM a p O fB fE fC) (νAccM a p O fB fE fC) (progAccM a p O fB fE fC) := by
    rintro F rfl hF; exact hF
  exact key _ (funext (accM_eq a p O fP fB fE fC hdis hlay HL)) h
end instW
end Headline.PData
end
section
set_option autoImplicit false
namespace Headline.Pub
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal Headline.PData
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem step_noreb (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w) (A : Adversary w N)
    (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) (c : ℕ) (hcT : c < T)
    (hd : due (2 ^ l0 lam) (c + 1) = false) : StepI hX hC h A T L O c :=
  accM_transfer (aJ hX hC h) (pJ hX hC h) O (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h) (hdisJ hX hC h)
    (hlayJ hX hC h) (HLJ hX hC h)
    (fun V ν prog => WSim.StepRel (V := V) (WI hX hC h A T) O (aJ hX hC h).NP (aJ hX hC h).hNP ν prog A
      (fun k => L.getD k []) (acc (2 ^ l0 lam) (KK N lam) WOL.glue T) (RelI hX hC h A T L O) c)
    (stepRel_noRebS hX hC h ht (WRelQ.QI hX hC h) O A hNL B T hT hS L hL c hcT hd)
end inst
end Headline.Pub
end

-- ===== solution =====
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

theorem solution (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w) (A : Adversary w N)
    (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) (c : ℕ) (hcT : c < T)
    (hd : due (2 ^ l0 lam) (c + 1) = false) : StepI hX hC h A T L O c :=
  @Headline.Pub.step_noreb w N lam hX hC h ht O A hNL Sim B T hT hS L hL c hcT hd
