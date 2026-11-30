-- Prove2me | Definitions.hex_28.hex_91.Def_CutRankSched_Impl_PolyT
-- name    : CutRankSched_Impl_PolyT
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:36:09.749676+00:00
-- url     : https://prove2.me/theorems/2891444c-c102-50aa-812e-81298be29cfe
-- title:
--   Polynomial-time certificates for the list-level cut-rank DP primitives
-- statement:
--   Polynomial-time certificates, in the Groundwork `PolyT` sense (computable by a four-stack Turing program within a polynomial in the encoded input length, frame-preserving), for the list-level functions of the cut-rank DP machine:
--
--   1. the parser `datOf` and the trivial guards `trivYes`, `trivNo`;
--   2. the initial state `initR`, the successor list `succR`, the predecessor test `stepsTo`;
--   3. the radix key bit `keyBit`, the key length, and equality of state lists;
--   4. the output encodings `encSchedL` and the identity schedule.
--
--   These are the polynomial-time primitives from which the DP of Algorithm 1 (proof of Theorem 5.2) is assembled; the time bound of the DP is the number of primitive executions times a polynomial in the size of the largest state.
--
--   **Formalization Note** Recursive helpers (`unframe`, `canon` via insertion sort) are rewritten as folds with linearly growing state and proved equal to the specification functions. Namespace `CutRankSched.Impl.PolyTAux` for helpers.
-- source:
--   Zhao–Chen–Li–Kong–Peng–Yu–Yue, Cut-Rank Dynamic Programming for Fixed-Event Hardware-Constrained Pauli-Rotation Scheduling, Algorithm 1 (p.10), Theorem 5.2 and its proof (pp.10–11), Lemma 5.3

import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_15.hex_f7.Def_ToTuring_Lib_Bool
import Definitions.hex_b1.hex_a5.Def_ToTuring_Lib_List2
import Definitions.hex_5d.hex_5c.Def_ToTuring_Lib_Nat1
import Definitions.hex_87.hex_77.Def_ToTuring_Closure_Fold
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_36.hex_ba.Thm_Groundwork_PolyT_mod
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_19.hex_1d.Thm_Groundwork_PolyT_takeWhile
import Theorems.hex_fd.hex_6b.Thm_Groundwork_PolyT_dropWhile
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
import Theorems.hex_dd.hex_be.Thm_Groundwork_Unary_of_le
import Theorems.hex_dc.hex_f5.Thm_Groundwork_Unary_of_length
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_d7.hex_15.Thm_Groundwork_len_list
import Theorems.hex_9f.hex_4a.Thm_Groundwork_len_le_of_mem
import Theorems.hex_67.hex_7d.Thm_Groundwork_len_drop_le
import Theorems.hex_9a.hex_49.Thm_Groundwork_length_le_len
import Theorems.hex_74.hex_84.Thm_Groundwork_PolyT_len_bound_mem
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_09.hex_81.Thm_Groundwork_PB_pow
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Definitions.hex_2b.hex_80.Def_CutRankSched_Impl_Spec
section
namespace CutRankSched.Impl.PolyTAux
open Groundwork Groundwork.PolyT
attribute [local fun_prop] Groundwork.PolyT.comp Groundwork.PolyT.const Groundwork.PolyT.fst
  Groundwork.PolyT.snd Groundwork.PolyT.prodMk Groundwork.PolyT.optionElim Groundwork.PolyT.sumElim
  Groundwork.PolyT.map Groundwork.PolyT.filter Groundwork.PolyT.filterMap Groundwork.PolyT.flatMap
  Groundwork.PolyT.all Groundwork.PolyT.any Groundwork.PolyT.length Groundwork.PolyT.mul
  Groundwork.PolyT.mod Groundwork.PolyT.dedup Groundwork.PolyT.takeWhile Groundwork.PolyT.dropWhile
  Groundwork.PolyT.count
  P2M_Groundwork_PolyT_cond__4c673073da15 P2M_Groundwork_PolyT_cons__3a60f43a3b86
  P2M_Groundwork_PolyT_id__1c5d0f44cc8f P2M_Groundwork_PolyT_ite__226169acf219
  P2M_Groundwork_PolyT_some__e6a32bd6af45
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]
@[fun_prop] theorem dat_m {f : α → Dat} (hf : PolyT f) : PolyT fun x => (f x).m := by
  unfold Dat.m; fun_prop
@[fun_prop] theorem dat_L {f : α → Dat} (hf : PolyT f) : PolyT fun x => (f x).L := by
  unfold Dat.L; fun_prop
@[fun_prop] theorem dat_hi {f : α → Dat} (hf : PolyT f) : PolyT fun x => (f x).hi := by
  unfold Dat.hi; fun_prop
@[fun_prop] theorem dat_Amat {f : α → Dat} (hf : PolyT f) : PolyT fun x => (f x).Amat := by
  unfold Dat.Amat; fun_prop
@[fun_prop] theorem dat_Rmat {f : α → Dat} (hf : PolyT f) : PolyT fun x => (f x).Rmat := by
  unfold Dat.Rmat; fun_prop
@[fun_prop] theorem dat_n {f : α → Dat} (hf : PolyT f) : PolyT fun x => (f x).n := by
  unfold Dat.n; fun_prop
@[fun_prop] theorem dat_Lc {f : α → Dat} (hf : PolyT f) : PolyT fun x => (f x).Lc := by
  unfold Dat.Lc; fun_prop
theorem unary_n {f : α → Dat} (hf : PolyT f) : Unary fun x => (f x).n := by
  unfold Dat.n; exact Unary.of_length (by fun_prop)
theorem unary_Lc {f : α → Dat} (hf : PolyT f) : Unary fun x => (f x).Lc := by
  refine Unary.of_le (g := fun x => (f x).n + 1) ?_ (by fun_prop) (fun x => min_le_right _ _)
  exact (Unary.add (unary_n hf) (Unary.const 1))
@[fun_prop] theorem rng_len {l : α → List β} (hl : PolyT l) : PolyT fun x => List.range (l x).length :=
  PolyT.range (Unary.of_length hl)
@[fun_prop] theorem rng_n {f : α → Dat} (hf : PolyT f) : PolyT fun x => List.range (f x).n :=
  PolyT.range (unary_n hf)
@[fun_prop] theorem rng_Lc {f : α → Dat} (hf : PolyT f) : PolyT fun x => List.range (f x).Lc :=
  PolyT.range (unary_Lc hf)
@[fun_prop] theorem rng_min_n {f : α → Dat} {g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT fun x => List.range (min (g x) (f x).n) :=
  PolyT.range (Unary.of_le (unary_n hf) (by fun_prop) (fun x => min_le_right _ _))
theorem rep {n : α → ℕ} (hn : Unary n) {v : α → β} (hv : PolyT v) :
    PolyT fun x => List.replicate (n x) (v x) := by
  have h : PolyT fun x => (List.replicate (n x) ()).map (fun _ => v x) := by
    have hn' : PolyT fun x => List.replicate (n x) () := hn
    fun_prop
  exact h.congr fun x => by simp [List.map_replicate]
theorem zipWith_eq {a b c : Type} (f : a → b → c) :
    ∀ (l : List a) (l' : List b), List.zipWith f l l' = (l.zip l').map (fun p => f p.1 p.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: l, y :: l' => by simp [zipWith_eq f l l']
@[fun_prop] theorem zipWith_bool (f : Bool → Bool → Bool) {l l' : α → List Bool} (hl : PolyT l)
    (hl' : PolyT l') (hf : PolyT fun p : Bool × Bool => f p.1 p.2) :
    PolyT fun x => List.zipWith f (l x) (l' x) := by
  have h : PolyT fun x => ((l x).zip (l' x)).map (fun p => f p.1 p.2) := by fun_prop
  exact h.congr fun x => (zipWith_eq f _ _).symm
@[fun_prop] theorem serL' {f : β → List Bool} (hf : PolyT f) {l : α → List β} (hl : PolyT l) :
    PolyT fun x => serL f (l x) := by
  unfold serL; fun_prop
theorem serO_eq {a : Type} (f : a → List Bool) (o : Option a) :
    serO f o = o.elim [false, false] (fun x => [false, true] ++ f x) := by
  cases o <;> rfl
@[fun_prop] theorem serO' {f : β → List Bool} (hf : PolyT f) {o : α → Option β} (ho : PolyT o) :
    PolyT fun x => serO f (o x) := by
  have h : PolyT fun x => (o x).elim [false, false] (fun y => [false, true] ++ f y) := by fun_prop
  exact h.congr fun x => (serO_eq f (o x)).symm
theorem pt_serB : PolyT serB := by unfold serB; fun_prop
theorem pt_serN : PolyT serN := by
  unfold serN
  have := pt_serB
  fun_prop
theorem pt_ser : PolyT ser := by
  unfold ser
  have := pt_serB
  have := pt_serN
  have h1 : PolyT (serL serB) := serL' pt_serB (by fun_prop)
  have h2 : PolyT (serL (serL serB)) := serL' h1 (by fun_prop)
  have h3 : PolyT (serO serN) := serO' pt_serN (by fun_prop)
  fun_prop
theorem frame_eq (w : List Bool) :
    OAI.Algorithms.SubexponentialSAT.Encoding.frame w = w.flatMap (fun b => [true, b]) ++ [false] := by
  unfold OAI.Algorithms.SubexponentialSAT.Encoding.frame
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]
theorem encodeList_eq {a : Type} (enc : a → List Bool) (l : List a) :
    OAI.Algorithms.SubexponentialSAT.Encoding.encodeList enc l =
      l.flatMap (fun x => true :: OAI.Algorithms.SubexponentialSAT.Encoding.frame (enc x)) ++ [false] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [OAI.Algorithms.SubexponentialSAT.Encoding.encodeList, ih]
theorem pt_frame : PolyT OAI.Algorithms.SubexponentialSAT.Encoding.frame := by
  have h : PolyT fun w : List Bool => w.flatMap (fun b => [true, b]) ++ [false] := by fun_prop
  exact h.congr fun w => (frame_eq w).symm
theorem pt_countWord : PolyT OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.countWord := by
  unfold OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.countWord; fun_prop
def lexLt : List Bool → List Bool → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => (!a && b) || (a == b && lexLt as bs)
theorem lexLt_eq : ∀ (a b : List Bool), lexLt a b = decide (a < b)
  | a, [] => by simp [lexLt, List.not_lt_nil]
  | [], b :: bs => by simp [lexLt, List.nil_lt_cons]
  | a :: as, b :: bs => by
    rw [lexLt, lexLt_eq as bs]
    have h := @List.cons_lt_cons_iff Bool _ a b as bs
    cases a <;> cases b <;> simp_all
theorem decide_le_eq (a b : List Bool) : decide (a ≤ b) = !lexLt b a := by
  rw [lexLt_eq]
  by_cases h : b < a
  · have : ¬ a ≤ b := fun h' => (Std.not_lt.mpr h') h
    simp [h, this]
  · have : a ≤ b := Std.not_lt.mp h
    simp [h, this]
def lexLt' (a b : List Bool) : Bool :=
  ((a.zip b).dropWhile (fun p => p.1 == p.2)).head?.elim (decide (a.length < b.length))
    (fun p => !p.1 && p.2)
theorem lexLt'_eq : ∀ (a b : List Bool), lexLt' a b = lexLt a b
  | [], [] => rfl
  | _ :: _, [] => by simp [lexLt', lexLt]
  | [], _ :: _ => by simp [lexLt', lexLt]
  | a :: as, b :: bs => by
    have ih := lexLt'_eq as bs
    unfold lexLt' at ih ⊢
    rw [lexLt, ← ih]
    cases a <;> cases b <;> simp
theorem pt_lexLt : PolyT fun p : List Bool × List Bool => lexLt p.1 p.2 := by
  have h : PolyT fun p : List Bool × List Bool => lexLt' p.1 p.2 := by unfold lexLt'; fun_prop
  exact h.congr fun p => lexLt'_eq p.1 p.2
theorem oi_eq (r : List Bool → List Bool → Prop) [DecidableRel r] (a : List Bool) :
    ∀ l : List (List Bool), l.orderedInsert r a =
      l.takeWhile (fun b => !decide (r a b)) ++ a :: l.dropWhile (fun b => !decide (r a b))
  | [] => by simp
  | b :: l => by
    by_cases h : r a b
    · simp [List.orderedInsert, h]
    · simp [List.orderedInsert, h, oi_eq r a l]
def ins (a : List Bool) (l : List (List Bool)) : List (List Bool) :=
  l.takeWhile (fun b => lexLt b a) ++ a :: l.dropWhile (fun b => lexLt b a)
theorem ins_eq (a : List Bool) (l : List (List Bool)) : ins a l = l.orderedInsert (· ≤ ·) a := by
  rw [oi_eq, ins]; simp only [decide_le_eq, Bool.not_not]
theorem isort_eq (l : List (List Bool)) : l.insertionSort (· ≤ ·) = l.foldr ins [] := by
  have h : ins = fun a l => List.orderedInsert (· ≤ ·) a l := by
    funext a l; exact ins_eq a l
  rw [h]
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.insertionSort, List.foldr_cons] at ih ⊢
theorem len_perm {a : Type} [Enc a] {l l' : List a} (h : l.Perm l') : len l = len l' := by
  rw [len_list, len_list, (h.map _).sum_eq]
theorem pt_isort : PolyT fun l : List (List Bool) => l.insertionSort (· ≤ ·) := by
  have hins : PolyT fun p : List (List Bool) × List Bool × List (List Bool) => ins p.2.1 p.2.2 := by
    have := pt_lexLt
    unfold ins; fun_prop
  have h : PolyT fun l : List (List Bool) => l.foldr ins [] := by
    refine PolyT.foldr (l := fun l => l) (a := fun _ => []) (g := fun _ => ins) (by fun_prop)
      (by fun_prop) hins ⟨fun n => n, P2M_Groundwork_PB_id__8af0b594aff4, fun l k => ?_⟩
    rw [← isort_eq, len_perm (List.perm_insertionSort _ _)]
    exact len_drop_le l k
  exact h.congr fun l => (isort_eq l).symm
theorem pt_canon : PolyT canon := by
  unfold canon
  have := pt_isort
  fun_prop
@[fun_prop] theorem canon' {l : α → List (List Bool)} (hl : PolyT l) : PolyT fun x => canon (l x) :=
  PolyT.comp pt_canon hl
@[fun_prop] theorem mget' {M : α → List (List Bool)} {i j : α → ℕ} (hM : PolyT M) (hi : PolyT i)
    (hj : PolyT j) : PolyT fun x => mget (M x) (i x) (j x) := by
  unfold mget; fun_prop
theorem t1 : PolyT fun p : (Dat × ℕ × ℕ) => frontB p.1 p.2.1 p.2.2 := by
  unfold frontB; fun_prop
theorem t2 : PolyT fun p : (Option ℕ × ℕ) => p.1 != some p.2 := by fun_prop
@[fun_prop] theorem frontB' {fd : α → Dat} {k j : α → ℕ} (hd : PolyT fd) (hk : PolyT k) (hj : PolyT j) :
    PolyT fun x => frontB (fd x) (k x) (j x) :=
  PolyT.comp (f := fun p : (Dat × ℕ × ℕ) => frontB p.1 p.2.1 p.2.2)
    (g := fun x => (fd x, k x, j x)) t1 (by fun_prop)
theorem tA : PolyT fun q : (Dat × ℕ × SR) × ℕ => (q.1.2.2.1.getD q.2 []).all (fun v => !(v.getD q.1.2.1 false)) := by
  fun_prop
theorem tB : PolyT fun q : (Dat × ℕ × SR) × ℕ => (List.range (min q.1.2.1 q.1.1.n)).all fun j =>
    !(frontB q.1.1 q.1.2.1 j && mget q.1.1.Rmat j q.1.2.1) || (q.1.2.2.2.getD j none != some q.2) := by
  fun_prop
theorem pt_legalR : PolyT fun q : (Dat × ℕ × SR) × ℕ => legalR q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have h := tA
  have h' := tB
  have : PolyT fun q : (Dat × ℕ × SR) × ℕ =>
      (q.1.2.2.1.getD q.2 []).all (fun v => !(v.getD q.1.2.1 false)) &&
      (List.range (min q.1.2.1 q.1.1.n)).all fun j =>
        !(frontB q.1.1 q.1.2.1 j && mget q.1.1.Rmat j q.1.2.1) || (q.1.2.2.2.getD j none != some q.2) :=
    PolyT.and' h h'
  exact this.congr fun q => rfl
@[fun_prop] theorem legalR' {fd : α → Dat} {k : α → ℕ} {sr : α → SR} {t : α → ℕ} (hd : PolyT fd)
    (hk : PolyT k) (hs : PolyT sr) (ht : PolyT t) :
    PolyT fun x => legalR (fd x) (k x) (sr x) (t x) :=
  by
  have hg : PolyT fun x => ((fd x, k x, sr x), t x) := by fun_prop
  exact PolyT.comp pt_legalR hg
@[fun_prop] theorem projV' {k : α → ℕ} {v : α → Vec} (hk : PolyT k) (hv : PolyT v) :
    PolyT fun x => projV (k x) (v x) := by
  have h : PolyT fun p : ℕ × Vec => projV p.1 p.2 := by unfold projV; fun_prop
  exact PolyT.comp (f := fun p : ℕ × Vec => projV p.1 p.2) (g := fun x => (k x, v x)) h (by fun_prop)
@[fun_prop] theorem addV' {v w : α → Vec} (hv : PolyT v) (hw : PolyT w) :
    PolyT fun x => addV (v x) (w x) := by
  have h : PolyT fun p : Vec × Vec => addV p.1 p.2 := by unfold addV; fun_prop
  exact PolyT.comp (f := fun p : Vec × Vec => addV p.1 p.2) (g := fun x => (v x, w x)) h (by fun_prop)
@[fun_prop] theorem sigV' {fd : α → Dat} {k j : α → ℕ} (hd : PolyT fd) (hk : PolyT k) (hj : PolyT j) :
    PolyT fun x => sigV (fd x) (k x) (j x) := by
  have h : PolyT fun p : Dat × ℕ × ℕ => sigV p.1 p.2.1 p.2.2 := by unfold sigV; fun_prop
  exact PolyT.comp (f := fun p : Dat × ℕ × ℕ => sigV p.1 p.2.1 p.2.2) (g := fun x => (fd x, k x, j x)) h
    (by fun_prop)
def nxU (d : Dat) (k : ℕ) (sr : SR) (t s : ℕ) : List Vec :=
  canon ((sr.1.getD s []).map (projV k) ++
    if s ≤ t then ((sr.1.getD s []).map (projV k)).map (addV (sigV d (k + 1) k)) else [])
def nxL (d : Dat) (k : ℕ) (sr : SR) (t j : ℕ) : Option ℕ :=
  if frontB d (k + 1) j then (if j = k then some t else sr.2.getD j none) else none
theorem pt_nxU : PolyT fun q : ((Dat × ℕ × SR) × ℕ) × ℕ => nxU q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2 := by
  unfold nxU; fun_prop
theorem pt_nxL : PolyT fun q : ((Dat × ℕ × SR) × ℕ) × ℕ => nxL q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2 := by
  unfold nxL; fun_prop
theorem nextR_eq (d : Dat) (k : ℕ) (sr : SR) (t : ℕ) :
    nextR d k sr t = ((List.range sr.1.length).map (nxU d k sr t), (List.range d.n).map (nxL d k sr t)) := by
  unfold nextR nxU nxL; rfl
theorem pU : PolyT fun q : (Dat × ℕ × SR) × ℕ => (List.range q.1.2.2.1.length).map (nxU q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have h1 : PolyT fun q : (Dat × ℕ × SR) × ℕ => List.range q.1.2.2.1.length := by fun_prop
  have h2 := pt_nxU
  exact PolyT.map h2 h1
theorem pL : PolyT fun q : (Dat × ℕ × SR) × ℕ => (List.range q.1.1.n).map (nxL q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have h1 : PolyT fun q : (Dat × ℕ × SR) × ℕ => List.range q.1.1.n := by fun_prop
  have h2 := pt_nxL
  exact PolyT.map h2 h1
theorem pt_nextR : PolyT fun q : (Dat × ℕ × SR) × ℕ => nextR q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have h := PolyT.prodMk pU pL
  exact h.congr fun q => (nextR_eq _ _ _ _).symm
@[fun_prop] theorem nextR' {fd : α → Dat} {k : α → ℕ} {sr : α → SR} {t : α → ℕ} (hd : PolyT fd)
    (hk : PolyT k) (hs : PolyT sr) (ht : PolyT t) :
    PolyT fun x => nextR (fd x) (k x) (sr x) (t x) := by
  have hg : PolyT fun x => ((fd x, k x, sr x), t x) := by fun_prop
  have h := PolyT.comp pt_nextR hg
  exact h
theorem aux_succR : PolyT fun p : Dat × ℕ × SR => succR p.1 p.2.1 p.2.2 := by
  unfold succR; fun_prop
theorem aux_stepsTo : PolyT fun p : Dat × ℕ × SR × SR => stepsTo p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold stepsTo; fun_prop
def ufStep (s : (Bool × Bool) × List Bool × List Bool) (e : Bool) :
    (Bool × Bool) × List Bool × List Bool :=
  if s.1.1 then (s.1, s.2.1, e :: s.2.2)
  else if s.1.2 then ((false, false), e :: s.2.1, s.2.2)
  else if e then ((false, true), s.2.1, s.2.2) else ((true, false), s.2.1, s.2.2)
def ufFin (s : (Bool × Bool) × List Bool × List Bool) : List Bool × List Bool :=
  (s.2.1.reverse, s.2.2.reverse)
theorem ufStep_done (b : Bool) : ∀ (w acc rest : List Bool),
    w.foldl ufStep ((true, b), acc, rest) = ((true, b), acc, w.reverse ++ rest)
  | [], _, _ => rfl
  | e :: w, acc, rest => by
    rw [List.foldl_cons, show ufStep ((true, b), acc, rest) e = ((true, b), acc, e :: rest) from rfl,
      ufStep_done b w acc (e :: rest)]
    simp
theorem ufFold_eq : ∀ (w acc : List Bool),
    ufFin (w.foldl ufStep ((false, false), acc, [])) = (acc.reverse ++ (unframe w).1, (unframe w).2)
  | [], acc => by simp [ufFin, unframe]
  | false :: r, acc => by
    rw [List.foldl_cons, show ufStep ((false, false), acc, []) false = ((true, false), acc, []) from rfl,
      ufStep_done]
    simp [ufFin, unframe]
  | [true], acc => by simp [ufFin, unframe, ufStep]
  | true :: b :: r, acc => by
    rw [List.foldl_cons, List.foldl_cons,
      show ufStep (ufStep ((false, false), acc, []) true) b = ((false, false), b :: acc, []) from rfl,
      ufFold_eq r (b :: acc)]
    simp [unframe]
theorem unframe_eq (w : List Bool) : unframe w = ufFin (w.foldl ufStep ((false, false), [], [])) := by
  rw [ufFold_eq]; simp
theorem unframe_snd_length : ∀ w : List Bool, (unframe w).2.length ≤ w.length
  | [] => by simp [unframe]
  | false :: r => by simp [unframe]
  | [true] => by simp [unframe]
  | true :: b :: r => by
    have := unframe_snd_length r
    simp only [unframe, List.length_cons]; omega
def ulStep (s : (Bool × Bool) × List Bool × List (List Bool)) (e : Bool) :
    (Bool × Bool) × List Bool × List (List Bool) :=
  if s.1.1 then (if s.1.2 then s else ((false, true), e :: s.2.1, s.2.2))
  else if s.1.2 then (if e then ((true, false), s.2.1, s.2.2) else ((false, false), [], s.2.1.reverse :: s.2.2))
  else if e then ((false, true), [], s.2.2) else ((true, true), s.2.1, s.2.2)
def ulFin (s : (Bool × Bool) × List Bool × List (List Bool)) : List (List Bool) :=
  (if s.1.1 != s.1.2 then s.2.1.reverse :: s.2.2 else s.2.2).reverse
theorem ulStep_done : ∀ (w : List Bool) (c : List Bool) (o : List (List Bool)),
    w.foldl ulStep ((true, true), c, o) = ((true, true), c, o)
  | [], _, _ => rfl
  | e :: w, c, o => by rw [List.foldl_cons]; exact ulStep_done w c o
theorem ulFrame : ∀ (r cur : List Bool) (out : List (List Bool)),
    ulFin (r.foldl ulStep ((false, true), cur, out)) =
      ulFin ((unframe r).2.foldl ulStep ((false, false), [], (cur.reverse ++ (unframe r).1) :: out))
  | [], cur, out => by simp [ulFin, unframe]
  | false :: r, cur, out => by
    rw [List.foldl_cons]; simp [ulStep, unframe]
  | [true], cur, out => by simp [ulFin, unframe, ulStep]
  | true :: b :: r, cur, out => by
    rw [List.foldl_cons, List.foldl_cons]
    have h : ulStep (ulStep ((false, true), cur, out) true) b = ((false, true), b :: cur, out) := rfl
    rw [h, ulFrame r (b :: cur) out]
    simp [unframe]
theorem ulFold_eq : ∀ (f : ℕ) (w c : List Bool) (out : List (List Bool)), w.length ≤ f →
    ulFin (w.foldl ulStep ((false, false), c, out)) = out.reverse ++ unframeListF f w
  | 0, w, c, out, h => by
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [ulFin, unframeListF]
  | f + 1, [], c, out, _ => by simp [ulFin, unframeListF]
  | f + 1, false :: r, c, out, _ => by
    rw [List.foldl_cons]
    simp only [ulStep, Bool.false_eq_true, ↓reduceIte, ulStep_done]
    simp [ulFin, unframeListF]
  | f + 1, true :: r, c, out, h => by
    rw [List.foldl_cons]
    simp only [ulStep, Bool.false_eq_true, ↓reduceIte]
    rw [ulFrame r [] out]
    have h2 := unframe_snd_length r
    simp only [List.length_cons] at h
    rw [ulFold_eq f _ [] _ (by omega)]
    simp [unframeListF]
theorem unframeList_eq (w : List Bool) :
    unframeList w = ulFin (w.foldl ulStep ((false, false), [], [])) := by
  rw [ulFold_eq w.length w [] [] le_rfl]; simp [unframeList]
theorem bitsVal_eq : ∀ w : List Bool, bitsVal w = Groundwork.PolyT.bval w
  | [] => rfl
  | b :: w => by
    rw [bitsVal, Groundwork.PolyT.bval_cons, bitsVal_eq w]
    cases b <;> simp <;> omega
theorem len_ufStep (c : (Bool × Bool) × List Bool × List Bool) (e : Bool) :
    len (ufStep c e) ≤ len c + 3 := by
  obtain ⟨⟨a, b⟩, acc, rest⟩ := c
  unfold ufStep
  cases a <;> cases b <;> cases e <;> simp [len_pair, len_cons, len_bool] <;> omega
theorem pt_unframe : PolyT unframe := by
  have hs : PolyT fun p : List Bool × ((Bool × Bool) × List Bool × List Bool) × Bool =>
      ufStep p.2.1 p.2.2 := by unfold ufStep; fun_prop
  have h : PolyT fun w : List Bool => w.foldl ufStep ((false, false), [], []) :=
    PolyT.foldl_add (l := fun w => w) (a := fun _ => ((false, false), [], [])) (g := fun _ => ufStep)
      (by fun_prop) (by fun_prop) hs ⟨fun _ => 3, Groundwork.PB.const 3, fun _ c _ _ => len_ufStep c _⟩
  have h2 : PolyT fun w : List Bool => ufFin (w.foldl ufStep ((false, false), [], [])) := by
    unfold ufFin; fun_prop
  exact h2.congr fun w => (unframe_eq w).symm
theorem len_ulStep (c : (Bool × Bool) × List Bool × List (List Bool)) (e : Bool) :
    len (ulStep c e) ≤ len c + 8 := by
  obtain ⟨⟨a, b⟩, cur, out⟩ := c
  have hr : len cur.reverse = len cur := len_perm (List.reverse_perm cur)
  have h0 : 0 ≤ len cur := Nat.zero_le _
  have h2 : 2 ≤ len cur := by rw [len_bools]; omega
  unfold ulStep
  cases a <;> cases b <;> cases e <;> simp [len_pair, len_cons, len_bool, len_nil, hr] <;> omega
theorem pt_unframeList : PolyT unframeList := by
  have hs : PolyT fun p : List Bool × ((Bool × Bool) × List Bool × List (List Bool)) × Bool =>
      ulStep p.2.1 p.2.2 := by unfold ulStep; fun_prop
  have h : PolyT fun w : List Bool => w.foldl ulStep ((false, false), [], []) :=
    PolyT.foldl_add (l := fun w => w) (a := fun _ => ((false, false), [], [])) (g := fun _ => ulStep)
      (by fun_prop) (by fun_prop) hs ⟨fun _ => 8, Groundwork.PB.const 8, fun _ c _ _ => len_ulStep c _⟩
  have h2 : PolyT fun w : List Bool => ulFin (w.foldl ulStep ((false, false), [], [])) := by
    unfold ulFin; fun_prop
  exact h2.congr fun w => (unframeList_eq w).symm
@[fun_prop] theorem unframe' {w : α → List Bool} (hw : PolyT w) : PolyT fun x => unframe (w x) := by
  have h := PolyT.comp pt_unframe hw; exact h
@[fun_prop] theorem unframeList' {w : α → List Bool} (hw : PolyT w) :
    PolyT fun x => unframeList (w x) := by
  have h := PolyT.comp pt_unframeList hw; exact h
theorem pt_bitsVal : PolyT bitsVal := by
  have h : PolyT fun w : List Bool => bval w := by fun_prop
  exact h.congr fun w => (bitsVal_eq w).symm
def amatF (u : List Bool) (xs zs : List (List Bool)) : List (List Bool) :=
  (List.range u.length).map fun i => (List.range u.length).map fun j =>
    anti (xs.getD i []) (zs.getD i []) (xs.getD j []) (zs.getD j [])
def rmatF (u : List Bool) (ts A : List (List Bool)) : List (List Bool) :=
  (List.range u.length).map fun i => (List.range u.length).map fun j =>
    (i != j) && meets (ts.getD i []) (ts.getD j []) && !(mget A i j)
theorem pt_anti : PolyT fun q : List Bool × List Bool × List Bool × List Bool =>
    anti q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold anti; fun_prop
theorem pt_meets : PolyT fun q : List Bool × List Bool => meets q.1 q.2 := by
  unfold meets; fun_prop
theorem pt_amatRow : PolyT fun q : ((List Bool × List (List Bool) × List (List Bool)) × ℕ) =>
    (List.range q.1.1.length).map fun j =>
      anti (q.1.2.1.getD q.2 []) (q.1.2.2.getD q.2 []) (q.1.2.1.getD j []) (q.1.2.2.getD j []) := by
  have ha := pt_anti
  have h1 : PolyT fun q : ((List Bool × List (List Bool) × List (List Bool)) × ℕ) =>
      List.range q.1.1.length := by fun_prop
  have h2 : PolyT fun p : ((List Bool × List (List Bool) × List (List Bool)) × ℕ) × ℕ =>
      anti (p.1.1.2.1.getD p.1.2 []) (p.1.1.2.2.getD p.1.2 []) (p.1.1.2.1.getD p.2 []) (p.1.1.2.2.getD p.2 []) := by
    fun_prop
  exact PolyT.map h2 h1
theorem pt_amatF : PolyT fun q : List Bool × List (List Bool) × List (List Bool) =>
    amatF q.1 q.2.1 q.2.2 := by
  have h1 : PolyT fun q : List Bool × List (List Bool) × List (List Bool) =>
      List.range q.1.length := by fun_prop
  have h := PolyT.map (f := fun (q : List Bool × List (List Bool) × List (List Bool)) (i : ℕ) =>
    (List.range q.1.length).map fun j =>
      anti (q.2.1.getD i []) (q.2.2.getD i []) (q.2.1.getD j []) (q.2.2.getD j [])) pt_amatRow h1
  exact h
theorem pt_rmatRow : PolyT fun q : ((List Bool × List (List Bool) × List (List Bool)) × ℕ) =>
    (List.range q.1.1.length).map fun j =>
      (q.2 != j) && meets (q.1.2.1.getD q.2 []) (q.1.2.1.getD j []) && !(mget q.1.2.2 q.2 j) := by
  have hm := pt_meets
  have h1 : PolyT fun q : ((List Bool × List (List Bool) × List (List Bool)) × ℕ) =>
      List.range q.1.1.length := by fun_prop
  have h2 : PolyT fun p : ((List Bool × List (List Bool) × List (List Bool)) × ℕ) × ℕ =>
      (p.1.2 != p.2) && meets (p.1.1.2.1.getD p.1.2 []) (p.1.1.2.1.getD p.2 []) &&
        !(mget p.1.1.2.2 p.1.2 p.2) := by
    fun_prop
  exact PolyT.map h2 h1
theorem pt_rmatF : PolyT fun q : List Bool × List (List Bool) × List (List Bool) =>
    rmatF q.1 q.2.1 q.2.2 := by
  have h1 : PolyT fun q : List Bool × List (List Bool) × List (List Bool) =>
      List.range q.1.length := by fun_prop
  have h := PolyT.map (f := fun (q : List Bool × List (List Bool) × List (List Bool)) (i : ℕ) =>
    (List.range q.1.length).map fun j =>
      (i != j) && meets (q.2.1.getD i []) (q.2.1.getD j []) && !(mget q.2.2 i j)) pt_rmatRow h1
  exact h
@[fun_prop] theorem amatF' {u : α → List Bool} {xs zs : α → List (List Bool)} (hu : PolyT u)
    (hx : PolyT xs) (hz : PolyT zs) : PolyT fun x => amatF (u x) (xs x) (zs x) := by
  have hg : PolyT fun x => (u x, xs x, zs x) := by fun_prop
  have h := PolyT.comp pt_amatF hg; exact h
@[fun_prop] theorem rmatF' {u : α → List Bool} {ts A : α → List (List Bool)} (hu : PolyT u)
    (ht : PolyT ts) (hA : PolyT A) : PolyT fun x => rmatF (u x) (ts x) (A x) := by
  have hg : PolyT fun x => (u x, ts x, A x) := by fun_prop
  have h := PolyT.comp pt_rmatF hg; exact h
@[fun_prop] theorem bitsVal' {w : α → List Bool} (hw : PolyT w) : PolyT fun x => bitsVal (w x) := by
  have h := PolyT.comp pt_bitsVal hw; exact h
def datOf' (w : List Bool) : Dat :=
  ((((unframeList (unframe w.tail).2).getD 0 []).takeWhile id).length,
    (if w.headD false then 0 else bitsVal (unframe w.tail).1),
    w.headD false,
    amatF (((unframeList (unframe w.tail).2).getD 1 []).takeWhile id)
      (unframeList ((unframeList (unframe w.tail).2).getD 3 []))
      (unframeList ((unframeList (unframe w.tail).2).getD 4 [])),
    rmatF (((unframeList (unframe w.tail).2).getD 1 []).takeWhile id)
      (unframeList ((unframeList (unframe w.tail).2).getD 6 []))
      (amatF (((unframeList (unframe w.tail).2).getD 1 []).takeWhile id)
        (unframeList ((unframeList (unframe w.tail).2).getD 3 []))
        (unframeList ((unframeList (unframe w.tail).2).getD 4 []))))
theorem datOf_eq (w : List Bool) : datOf w = datOf' w := by
  unfold datOf datOf' amatF rmatF unaryVal; rfl
theorem pt_datOf' : PolyT datOf' := by
  unfold datOf'
  fun_prop
end CutRankSched.Impl.PolyTAux
namespace CutRankSched.Impl
open Groundwork Groundwork.PolyT CutRankSched.Impl.PolyTAux
attribute [local fun_prop] Groundwork.PolyT.comp Groundwork.PolyT.const Groundwork.PolyT.fst
  Groundwork.PolyT.snd Groundwork.PolyT.prodMk Groundwork.PolyT.optionElim Groundwork.PolyT.sumElim
  Groundwork.PolyT.map Groundwork.PolyT.filter Groundwork.PolyT.filterMap Groundwork.PolyT.flatMap
  Groundwork.PolyT.all Groundwork.PolyT.any Groundwork.PolyT.length Groundwork.PolyT.mul
  Groundwork.PolyT.mod Groundwork.PolyT.dedup Groundwork.PolyT.takeWhile Groundwork.PolyT.dropWhile
  Groundwork.PolyT.count
  P2M_Groundwork_PolyT_cond__4c673073da15 P2M_Groundwork_PolyT_cons__3a60f43a3b86
  P2M_Groundwork_PolyT_id__1c5d0f44cc8f P2M_Groundwork_PolyT_ite__226169acf219
  P2M_Groundwork_PolyT_some__e6a32bd6af45
theorem pt_trivYes : PolyT trivYes := by unfold trivYes; fun_prop
theorem pt_trivNo : PolyT trivNo := by unfold trivNo; fun_prop
theorem pt_eqSR : PolyT fun p : SR × SR => decide (p.1 = p.2) := by fun_prop
theorem pt_initR : PolyT initR := by
  unfold initR
  have h1 : PolyT fun d : Dat => List.replicate d.n false := rep (unary_n (by fun_prop)) (by fun_prop)
  have h2 : PolyT fun d : Dat => List.replicate d.Lc [List.replicate d.n false] :=
    rep (unary_Lc (by fun_prop)) (by fun_prop)
  have h3 : PolyT fun d : Dat => List.replicate d.n (none : Option ℕ) :=
    rep (unary_n (by fun_prop)) (by fun_prop)
  fun_prop
theorem pt_keyBit : PolyT fun p : ℕ × SR => keyBit p.1 p.2 := by
  unfold keyBit; have := pt_ser; fun_prop
theorem pt_serLen : PolyT fun x : SR => (ser x).length := by
  have := pt_ser; fun_prop
theorem pt_encSchedL : PolyT encSchedL := by
  have h : PolyT fun l : List ℕ => l.flatMap (fun x => true ::
      OAI.Algorithms.SubexponentialSAT.Encoding.frame
        (OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.countWord x)) ++ [false] := by
    have := pt_frame; have := pt_countWord; fun_prop
  exact h.congr fun l => (encodeList_eq _ l).symm
theorem pt_idSched : PolyT fun d : Dat => encSchedL (List.range d.n) := by
  have := pt_encSchedL; fun_prop
theorem pt_succR : PolyT fun p : Dat × ℕ × SR => succR p.1 p.2.1 p.2.2 := PolyTAux.aux_succR
theorem pt_stepsTo : PolyT fun p : Dat × ℕ × SR × SR => stepsTo p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  PolyTAux.aux_stepsTo
theorem pt_datOf : PolyT datOf := PolyTAux.pt_datOf'.congr fun w => (PolyTAux.datOf_eq w).symm
end CutRankSched.Impl
end


