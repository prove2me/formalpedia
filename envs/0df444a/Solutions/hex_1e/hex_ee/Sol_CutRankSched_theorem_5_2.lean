-- Prove2me | solution 1 for CutRankSched.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:37.632235+00:00
-- url     : https://prove2.me/submissions/9b9f213f-d5f8-4c2e-8c38-252db5a4a160

import Mathlib
import Definitions.hex_6d.hex_2b.Def_CutRankSched_dpSet
import Definitions.hex_09.hex_06.Def_CutRankSched_Feasible
import Definitions.hex_16.hex_a8.Def_CutRankSched_encSchedule
import Definitions.hex_23.hex_15.Def_CutRankSched_encInstance
import Definitions.hex_a0.hex_1f.Def_CutRankSched_cutRank
import Definitions.hex_d6.hex_2a.Def_CutRankSched_width
import Definitions.hex_e7.hex_ef.Def_CutRankSched_Instance_Valid
import Definitions.hex_2c.hex_30.Def_CutRankSched_stateOf
import Definitions.hex_71.hex_f5.Def_CutRankSched_LegalPrefix
import Definitions.hex_1c.hex_9a.Def_CutRankSched_Algorithm1Accepts
import Definitions.hex_a2.hex_4c.Def_CutRankSched_IsSchedule
import Definitions.hex_31.hex_55.Def_CutRankSched_Instance
import Definitions.hex_f1.hex_e9.Def_CutRankSched_A
import Definitions.hex_8d.hex_2c.Def_CutRankSched_Overlap
import Definitions.hex_7b.hex_e3.Def_CutRankSched_Residual
import Definitions.hex_75.hex_4d.Def_CutRankSched_frontier
import Definitions.hex_8b.hex_5a.Def_CutRankSched_signature
import Definitions.hex_1d.hex_42.Def_CutRankSched_proj
import Definitions.hex_78.hex_80.Def_CutRankSched_flagOf
import Definitions.hex_8d.hex_87.Def_CutRankSched_State
import Definitions.hex_9a.hex_38.Def_CutRankSched_splice
import Theorems.hex_2e.hex_7d.Thm_CutRankSched_theorem_6_4_eq_15
import Definitions.hex_54.hex_e4.Def_CutRankSched_timeBound
import Definitions.hex_e6.hex_85.Def_CutRankSched_spaceBound
import Definitions.hex_d7.hex_18.Def_CutRankSched_DecidesWithin
import Definitions.hex_7e.hex_ec.Def_CutRankSched_FindsWithin
import Definitions.hex_f7.hex_84.Def_CutRankSched_encInput
import Definitions.hex_a3.hex_df.Def_CutRankSched_Impl_Base
import Theorems.hex_33.hex_f5.Thm_CutRankSched_Impl_top_machine
import Theorems.hex_44.hex_e2.Thm_CutRankSched_Impl_dp_fr
section
set_option autoImplicit false
namespace CutRankSched.Impl
open CutRankSched OAI.Algorithms.SubexponentialSAT
def unframe : List Bool → List Bool × List Bool
  | true :: b :: r => ((b :: (unframe r).1), (unframe r).2)
  | false :: r => ([], r)
  | _ => ([], [])
def unframeListF : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | f + 1, true :: r => (unframe r).1 :: unframeListF f (unframe r).2
  | _ + 1, _ => []
def unframeList (w : List Bool) : List (List Bool) := unframeListF w.length w
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: r => (if b then 1 else 0) + 2 * bitsVal r
def unaryVal (w : List Bool) : ℕ := (w.takeWhile id).length
def mget (M : List (List Bool)) (i j : ℕ) : Bool := (M.getD i []).getD j false
abbrev Dat := ℕ × ℕ × Bool × List (List Bool) × List (List Bool)
def Dat.m (d : Dat) : ℕ := d.1
def Dat.L (d : Dat) : ℕ := d.2.1
def Dat.hi (d : Dat) : Bool := d.2.2.1
def Dat.Amat (d : Dat) : List (List Bool) := d.2.2.2.1
def Dat.Rmat (d : Dat) : List (List Bool) := d.2.2.2.2
def Dat.n (d : Dat) : ℕ := d.Amat.length
def Dat.Lc (d : Dat) : ℕ := min d.L (d.n + 1)
def anti (xi zi xj zj : List Bool) : Bool :=
  ((List.zipWith (· && ·) xi zj ++ List.zipWith (· && ·) zi xj).count true) % 2 == 1
def meets (ti tj : List Bool) : Bool := (List.zipWith (· && ·) ti tj).any id
def datOf (w : List Bool) : Dat :=
  let hi := w.headD false
  let p := unframe w.tail
  let ws := unframeList p.2
  let m := unaryVal (ws.getD 0 [])
  let n := unaryVal (ws.getD 1 [])
  let xs := unframeList (ws.getD 3 [])
  let zs := unframeList (ws.getD 4 [])
  let ts := unframeList (ws.getD 6 [])
  let Amat := (List.range n).map fun i => (List.range n).map fun j =>
    anti (xs.getD i []) (zs.getD i []) (xs.getD j []) (zs.getD j [])
  let Rmat := (List.range n).map fun i => (List.range n).map fun j =>
    (i != j) && meets (ts.getD i []) (ts.getD j []) && !(mget Amat i j)
  (m, if hi then 0 else bitsVal p.1, hi, Amat, Rmat)
def trivYes (d : Dat) : Bool := d.hi || d.n == 0 || decide (d.n ≤ d.Lc)
def trivNo (d : Dat) : Bool := decide (d.m * d.L < d.n)
abbrev Vec := List Bool
def frontB (d : Dat) (k j : ℕ) : Bool :=
  decide (j < k) && (List.range d.n).any fun h => decide (k ≤ h) && mget d.Rmat j h
def sigV (d : Dat) (k j : ℕ) : Vec := (List.range d.n).map fun c => decide (k ≤ c) && mget d.Amat j c
def projV (k : ℕ) (v : Vec) : Vec := (List.range v.length).map fun c => decide (c ≠ k) && v.getD c false
def addV (v w : Vec) : Vec := List.zipWith xor v w
def canon (l : List Vec) : List Vec := l.dedup.insertionSort (· ≤ ·)
abbrev SR := List (List Vec) × List (Option ℕ)
def legalR (d : Dat) (k : ℕ) (sr : SR) (t : ℕ) : Bool :=
  (sr.1.getD t []).all (fun v => !(v.getD k false)) &&
    (List.range (min k d.n)).all fun j => !(frontB d k j && mget d.Rmat j k) || (sr.2.getD j none != some t)
def nextR (d : Dat) (k : ℕ) (sr : SR) (t : ℕ) : SR :=
  ((List.range sr.1.length).map fun s =>
      let U := (sr.1.getD s []).map (projV k)
      canon (U ++ if s ≤ t then U.map (addV (sigV d (k + 1) k)) else []),
    (List.range d.n).map fun j =>
      if frontB d (k + 1) j then (if j = k then some t else sr.2.getD j none) else none)
def initR (d : Dat) : SR := (List.replicate d.Lc [List.replicate d.n false], List.replicate d.n none)
def succR (d : Dat) (k : ℕ) (sr : SR) : List SR :=
  (List.range d.Lc).filterMap fun t => if legalR d k sr t then some (nextR d k sr t) else none
def stepsTo (d : Dat) (k : ℕ) (x y : SR) : List ℕ :=
  (List.range d.Lc).filter fun t => legalR d k x t && decide (nextR d k x t = y)
def serB (b : Bool) : List Bool := [true, b]
def serL {α : Type} (f : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => [false, true] ++ f a) ++ [false, false]
def serO {α : Type} (f : α → List Bool) : Option α → List Bool
  | none => [false, false]
  | some a => [false, true] ++ f a
def serN (k : ℕ) : List Bool := serL serB k.bits
def ser (sr : SR) : List Bool := serL (serL (serL serB)) sr.1 ++ serL (serO serN) sr.2
def keyBit (j : ℕ) (sr : SR) : Bool := (ser sr).getD j false
def encSchedL (l : List ℕ) : List Bool := Encoding.encodeList SqrtLogSpace.countWord l
def vecOf {n : ℕ} (v : Fin n → ZMod 2) : Vec := (List.finRange n).map fun c => decide (v c = 1)
noncomputable def subOf {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) : List Vec := by
  classical
  exact canon ((Finset.univ.filter (· ∈ U)).toList.map vecOf)
noncomputable def srOf {I : Instance} {L : ℕ} (st : State I L) : SR :=
  ((List.finRange L).map fun s => subOf (st.1 s), (List.finRange I.n).map fun j => (st.2 j).map Fin.val)
def RepD (I : Instance) (L : ℕ) (d : Dat) : Prop :=
  d.n = I.n ∧ d.m = I.m ∧ d.L = L ∧ d.hi = false ∧ L ≤ I.n ∧
    (∀ i j : Fin I.n, (mget d.Amat i j = true ↔ A I i j = 1)) ∧
    (∀ i j : Fin I.n, (mget d.Rmat i j = true ↔ Residual I i j)) ∧
    d.Rmat.length = I.n
end CutRankSched.Impl
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.ParseAux
open CutRankSched OAI.Algorithms.SubexponentialSAT CutRankSched.Impl
theorem unframe_frame (u r : List Bool) : unframe (Encoding.frame u ++ r) = (u, r) := by
  induction u with
  | nil => simp [Encoding.frame, unframe]
  | cons b u ih =>
    have : Encoding.frame (b :: u) ++ r = true :: b :: (Encoding.frame u ++ r) := by
      simp [Encoding.frame]
    rw [this, unframe, ih]
theorem frame_length (u : List Bool) : (Encoding.frame u).length = 2 * u.length + 1 := by
  induction u with
  | nil => simp [Encoding.frame]
  | cons b u ih =>
    have : Encoding.frame (b :: u) = true :: b :: Encoding.frame u := by simp [Encoding.frame]
    rw [this]; simp [ih]; ring
theorem encodeList_length {α : Type} (enc : α → List Bool) (l : List α) :
    (Encoding.encodeList enc l).length = (l.map fun a => 2 * (enc a).length + 2).sum + 1 := by
  induction l with
  | nil => simp [Encoding.encodeList]
  | cons a l ih => simp [Encoding.encodeList, ih, frame_length]; ring
theorem length_le_encodeList (l : List (List Bool)) : l.length ≤ (Encoding.encodeList id l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Encoding.encodeList, frame_length]; omega
theorem unframeListF_encodeList (l : List (List Bool)) (r : List Bool) (f : ℕ) (hf : l.length ≤ f) :
    unframeListF f (Encoding.encodeList id l ++ r) = l := by
  induction l generalizing f with
  | nil => cases f <;> simp [Encoding.encodeList, unframeListF]
  | cons a l ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [Encoding.encodeList, List.cons_append, unframeListF, List.append_assoc]
    rw [unframe_frame]; simp only [id]
    rw [ih f (by simp at hf; omega)]
theorem unframeList_encodeList (l : List (List Bool)) : unframeList (Encoding.encodeList id l) = l := by
  have := unframeListF_encodeList l [] _ (length_le_encodeList l)
  simpa [unframeList] using this
theorem unaryVal_encodeNat (m : ℕ) : unaryVal (Encoding.encodeNat m) = m := by
  unfold unaryVal Encoding.encodeNat
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ]
theorem bitsVal_bits (n : ℕ) : bitsVal n.bits = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [bitsVal]
      · rw [Nat.bit0_bits k (by omega)]; simp [bitsVal, ih k (by omega)]
    · rw [Nat.bit1_bits k]; simp [bitsVal, ih k (by omega)]; ring
theorem bits_drop_any (n : ℕ) (k : ℕ) (hk : k < n.bits.length) : (n.bits.drop k).any id = true := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at hk
      · rw [Nat.bit0_bits j (by omega)] at hk ⊢
        cases k with
        | zero =>
          have := ih j (by omega) 0 (by simp at hk; rw [Nat.size_eq_bits_len] at *; exact Nat.size_pos.mpr hj)
          simp at this ⊢; exact this
        | succ k => simp at hk ⊢; simpa using ih j (by omega) k (by omega)
    · rw [Nat.bit1_bits j] at hk ⊢
      cases k with
      | zero => simp
      | succ k => simp at hk ⊢; simpa using ih j (by omega) k (by omega)
def φ (b : Bool) : ZMod 2 := if b then 1 else 0
theorem count_cast (l : List Bool) : ((l.count true : ℕ) : ZMod 2) = (l.map φ).sum := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [List.count_cons, ih, φ] <;> ring
theorem zipWith_ofFn {m : ℕ} (a b : Fin m → Bool) :
    List.zipWith (· && ·) (List.ofFn a) (List.ofFn b) = List.ofFn fun q => a q && b q := by
  apply List.ext_getElem <;> simp
theorem mod_two_iff (x : ℕ) : (x % 2 == 1) = true ↔ ((x : ZMod 2) = 1) := by
  rw [← ZMod.natCast_mod]
  have : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases h : x % 2 <;> simp
theorem anti_ofFn {m : ℕ} (f g f' g' : Fin m → ZMod 2) :
    anti (List.ofFn fun q => decide (f q = 1)) (List.ofFn fun q => decide (g q = 1))
      (List.ofFn fun q => decide (f' q = 1)) (List.ofFn fun q => decide (g' q = 1)) = true ↔
    dotProduct f g' + dotProduct g f' = 1 := by
  unfold anti
  rw [mod_two_iff, count_cast, zipWith_ofFn, zipWith_ofFn, List.map_append, List.sum_append,
    List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  have key : ∀ a b : ZMod 2, φ (decide (a = 1) && decide (b = 1)) = a * b := by decide
  simp only [Function.comp_def, key, dotProduct]
theorem meets_ofFn {m : ℕ} (a b : Fin m → Bool) :
    meets (List.ofFn a) (List.ofFn b) = true ↔ ∃ q, a q = true ∧ b q = true := by
  unfold meets; rw [zipWith_ofFn]; simp [List.any_eq_true, List.mem_ofFn]
open Classical in
theorem fields (I : Instance) : ∃ f2 f5 f7 : List Bool,
    unframeList (encInstance I) = [Encoding.encodeNat I.m, Encoding.encodeNat I.n, f2,
      Encoding.encodeList id (List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m =>
        decide ((I.p i).1 q = 1)),
      Encoding.encodeList id (List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m =>
        decide ((I.p i).2 q = 1)), f5,
      Encoding.encodeList id (List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m =>
        decide (q ∈ (I.T i).verts)), f7] := by
  unfold encInstance
  rw [unframeList_encodeList]
  exact ⟨_, _, _, rfl⟩
theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) (hi : i < n) (x : α) :
    (List.ofFn f).getD i x = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem mget_tab {n : ℕ} (F : ℕ → ℕ → Bool) (i j : ℕ) (hi : i < n) (hj : j < n) :
    mget ((List.range n).map fun i => (List.range n).map fun j => F i j) i j = F i j := by
  simp [mget, List.getD_eq_getElem?_getD, hi, hj]
open Classical in
theorem datOf_compact_eq (I : Instance) (Lw : List Bool) :
    datOf (compact (encInstance I) Lw) =
      (I.m, if (Lw.drop (encInstance I).length).any id then 0 else bitsVal (Lw.take (encInstance I).length),
       (Lw.drop (encInstance I).length).any id,
       (List.range I.n).map (fun i => (List.range I.n).map fun j =>
          anti ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).1 q = 1)).getD i [])
            ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).2 q = 1)).getD i [])
            ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).1 q = 1)).getD j [])
            ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).2 q = 1)).getD j [])),
       (List.range I.n).map (fun i => (List.range I.n).map fun j =>
          (i != j) && meets ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide (q ∈ (I.T i).verts)).getD i [])
            ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide (q ∈ (I.T i).verts)).getD j []) &&
          !(mget ((List.range I.n).map (fun i => (List.range I.n).map fun j =>
          anti ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).1 q = 1)).getD i [])
            ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).2 q = 1)).getD i [])
            ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).1 q = 1)).getD j [])
            ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).2 q = 1)).getD j []))) i j))) := by
  obtain ⟨f2, f5, f7, hf⟩ := fields I
  simp only [datOf, compact, List.headD_cons, List.tail_cons, unframe_frame, hf, List.getD_cons_zero,
    List.getD_cons_succ, unframeList_encodeList, unaryVal_encodeNat]
theorem countWord_eq (L : ℕ) (hL : 1 ≤ L) : SqrtLogSpace.countWord L = L.bits := by
  simp [SqrtLogSpace.countWord, show L ≠ 0 by omega]
theorem hi_iff (L : ℕ) (hL : 1 ≤ L) (e : ℕ) :
    ((SqrtLogSpace.countWord L).drop e).any id = true ↔ e < (SqrtLogSpace.countWord L).length := by
  rw [countWord_eq L hL]
  constructor
  · intro h
    by_contra h'
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp at h
  · exact bits_drop_any L e
theorem anti_A (I : Instance) (i j : Fin I.n) :
    anti ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).1 q = 1)).getD i [])
      ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).2 q = 1)).getD i [])
      ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).1 q = 1)).getD j [])
      ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide ((I.p i).2 q = 1)).getD j []) = true
    ↔ A I i j = 1 := by
  rw [getD_ofFn _ _ i.2, getD_ofFn _ _ i.2, getD_ofFn _ _ j.2, getD_ofFn _ _ j.2, anti_ofFn]
  simp [A, symp]
open Classical in
theorem meets_T (I : Instance) (i j : Fin I.n) :
    meets ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide (q ∈ (I.T i).verts)).getD i [])
            ((List.ofFn fun i : Fin I.n => List.ofFn fun q : Fin I.m => decide (q ∈ (I.T i).verts)).getD j [])
      = true ↔ ((I.T i).verts ∩ (I.T j).verts).Nonempty := by
  rw [getD_ofFn _ _ i.2, getD_ofFn _ _ j.2, meets_ofFn]
  simp [Set.Nonempty]
end CutRankSched.Impl.ParseAux
namespace CutRankSched.Impl
open CutRankSched OAI.Algorithms.SubexponentialSAT ParseAux
theorem datOf_compact (I : Instance) (L : ℕ) (hL : 1 ≤ L) :
    (datOf (compact (encInstance I) (SqrtLogSpace.countWord L))).n = I.n ∧
    (datOf (compact (encInstance I) (SqrtLogSpace.countWord L))).m = I.m ∧
    ((datOf (compact (encInstance I) (SqrtLogSpace.countWord L))).hi = true ↔
      (encInstance I).length < (SqrtLogSpace.countWord L).length) ∧
    ((datOf (compact (encInstance I) (SqrtLogSpace.countWord L))).hi = false →
      (datOf (compact (encInstance I) (SqrtLogSpace.countWord L))).L = L) ∧
    (∀ i j : Fin I.n, (mget (datOf (compact (encInstance I) (SqrtLogSpace.countWord L))).Amat i j = true
      ↔ A I i j = 1)) ∧
    (∀ i j : Fin I.n, (mget (datOf (compact (encInstance I) (SqrtLogSpace.countWord L))).Rmat i j = true
      ↔ Residual I i j)) ∧
    (datOf (compact (encInstance I) (SqrtLogSpace.countWord L))).Rmat.length = I.n := by
  rw [datOf_compact_eq]
  refine ⟨by simp [Dat.n, Dat.Amat], by simp [Dat.m], ?_, ?_, ?_, ?_, by simp [Dat.Rmat]⟩
  · simp only [Dat.hi]; exact hi_iff L hL _
  · simp only [Dat.hi, Dat.L]
    intro h
    rw [h]
    have hle : (SqrtLogSpace.countWord L).length ≤ (encInstance I).length := by
      by_contra h'; have := (hi_iff L hL (encInstance I).length).2 (by omega); rw [this] at h; simp at h
    simp only [Bool.false_eq_true, if_false]
    rw [List.take_of_length_le hle, countWord_eq L hL, bitsVal_bits]
  · intro i j
    simp only [Dat.Amat]
    rw [mget_tab _ _ _ i.2 j.2]
    exact anti_A I i j
  · intro i j
    simp only [Dat.Rmat]
    rw [mget_tab _ _ _ i.2 j.2, mget_tab _ _ _ i.2 j.2]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
    rw [meets_T, Residual, Overlap]
    have h1 := anti_A I i j
    have h2 : A I i j = 0 ↔ ¬ A I i j = 1 := by
      generalize A I i j = a; revert a; decide
    constructor
    · rintro ⟨⟨hij, hm⟩, ha⟩
      refine ⟨⟨fun h => hij (by rw [h]), hm⟩, h2.2 ?_⟩
      rw [← h1, ha]; simp
    · rintro ⟨⟨hij, hm⟩, ha⟩
      refine ⟨⟨fun h => hij (Fin.ext h), hm⟩, ?_⟩
      cases h : anti _ _ _ _
      · rfl
      · exact absurd (h1.1 h) (h2.1 ha)
theorem ParseAux.encInstance_length_eq (I : Instance) :
    (encInstance I).length = 8*I.n*I.m^2 + 4*I.m^2 + 20*I.n*I.m + 6*I.m + 24*I.n + 31 := by
  unfold encInstance
  simp [encodeList_length, Encoding.encodeNat, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  ring
theorem n_le_encInstance_length (I : Instance) : I.n + I.m ≤ (encInstance I).length := by
  rw [encInstance_length_eq]; nlinarith
theorem encInstance_length_le (I : Instance) : (encInstance I).length ≤ 64 * (I.n + I.m + 1) ^ 3 := by
  rw [encInstance_length_eq]
  have h3 : I.n * I.m ^ 2 ≤ (I.n + I.m + 1) ^ 3 := by
    calc I.n * I.m ^ 2 ≤ (I.n + I.m + 1) * (I.n + I.m + 1) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  have h2 : I.m ^ 2 ≤ (I.n + I.m + 1) ^ 3 := by
    calc I.m ^ 2 ≤ 1 * (I.n + I.m + 1) ^ 2 := by rw [one_mul]; gcongr; omega
      _ ≤ (I.n + I.m + 1) * (I.n + I.m + 1) ^ 2 := by gcongr; omega
      _ = _ := by ring
  have h2' : I.n * I.m ≤ (I.n + I.m + 1) ^ 3 := by
    calc I.n * I.m ≤ (I.n + I.m + 1) * (I.n + I.m + 1) := by gcongr <;> omega
      _ = 1 * ((I.n + I.m + 1) * (I.n + I.m + 1)) := by ring
      _ ≤ (I.n + I.m + 1) * ((I.n + I.m + 1) * (I.n + I.m + 1)) := by gcongr; omega
      _ = _ := by ring
  have h1 : I.n + I.m + 1 ≤ (I.n + I.m + 1) ^ 3 := by
    calc I.n + I.m + 1 = (I.n + I.m + 1) ^ 1 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith
theorem n_lt_of_hi (I : Instance) (L : ℕ) (hL : 1 ≤ L)
    (h : (encInstance I).length < (SqrtLogSpace.countWord L).length) : I.n < L := by
  rw [countWord_eq L hL, Nat.size_eq_bits_len] at h
  have h1 := n_le_encInstance_length I
  have h2 : L.size ≤ L := Nat.size_le.2 (Nat.lt_two_pow_self)
  omega
end CutRankSched.Impl
end

section
set_option autoImplicit false
namespace CutRankSched
theorem symp_comm {m : ℕ} (p p' : Pauli m) : symp p p' = symp p' p := by
  unfold symp
  rw [dotProduct_comm p.1 p'.2, dotProduct_comm p.2 p'.1, add_comm]
theorem A_symm (I : Instance) (i j : Fin I.n) : A I i j = A I j i := symp_comm _ _
theorem Overlap_symm (I : Instance) {i j : Fin I.n} (h : Overlap I i j) : Overlap I j i :=
  ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩
theorem Residual_symm (I : Instance) {i j : Fin I.n} (h : Residual I i j) : Residual I j i :=
  ⟨Overlap_symm I h.1, by rw [A_symm]; exact h.2⟩
theorem Residual_ne (I : Instance) {i j : Fin I.n} (h : Residual I i j) : i ≠ j := h.1.1
theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl
theorem mem_frontier (I : Instance) (k : ℕ) (j : Fin I.n) :
    j ∈ frontier I k ↔ j.val < k ∧ ∃ h : Fin I.n, k ≤ h.val ∧ Residual I j h := by
  classical
  unfold frontier
  simp
theorem lemma_3_3' (I : Instance) (L : ℕ) (lam : Fin I.n → Fin L) :
    (IsSchedule I L lam ↔
      ((∀ i j : Fin I.n, i < j → A I i j = 1 → lam i < lam j) ∧
        ∀ i j : Fin I.n, Overlap I i j → lam i ≠ lam j)) ∧
    (IsSchedule I L lam → ∀ i j : Fin I.n, i ≠ j → lam i = lam j →
      Disjoint (I.T i).verts (I.T j).verts) := by
  have key : IsSchedule I L lam → ∀ i j : Fin I.n, Overlap I i j → lam i ≠ lam j := by
    intro hS i j hO
    by_cases hA : A I i j = 0
    · exact hS.2 i j ⟨hO, hA⟩
    · have hA1 := zmod2_eq_one_of_ne_zero hA
      rcases lt_or_gt_of_ne hO.1 with hlt | hlt
      · exact (hS.1 i j hlt hA1).ne
      · rw [A_symm] at hA1
        exact (hS.1 j i hlt hA1).ne'
  refine ⟨⟨fun hS => ⟨hS.1, key hS⟩, fun h => ⟨h.1, fun i j hR => h.2 i j hR.1⟩⟩, ?_⟩
  intro hS i j hij heq
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  exact key hS i j ⟨hij, Set.nonempty_iff_ne_empty.mpr hne⟩ heq
theorem lemma_3_4' (I : Instance) (k : ℕ) (hk : k < I.n) (j : Fin I.n) (hj : j.val < k)
    (hR : Residual I ⟨k, hk⟩ j) : j ∈ frontier I k :=
  (mem_frontier I k j).2 ⟨hj, ⟨k, hk⟩, le_refl _, Residual_symm I hR⟩
theorem frontier_rule' (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L) (t : Fin L) :
    ((∀ j ∈ frontier I k, Residual I j ⟨k, hk⟩ → lam j ≠ t) ↔
      (∀ j : Fin I.n, j.val < k → Residual I j ⟨k, hk⟩ → lam j ≠ t)) ∧
    frontier I (k + 1) ⊆ insert ⟨k, hk⟩ (frontier I k) := by
  refine ⟨⟨fun h j hj hR => h j (lemma_3_4' I k hk j hj (Residual_symm I hR)) hR,
    fun h j hj hR => h j ((mem_frontier I k j).1 hj).1 hR⟩, ?_⟩
  intro j hj
  rw [mem_frontier] at hj
  obtain ⟨hjk, h, hh, hR⟩ := hj
  rw [Finset.mem_insert]
  by_cases hjv : j.val = k
  · left; exact Fin.ext hjv
  · right
    exact (mem_frontier I k j).2 ⟨by omega, h, by omega, hR⟩
theorem signature_self (I : Instance) (k : ℕ) (hk : k < I.n) (j : Fin I.n) :
    signature I k j ⟨k, hk⟩ = A I j ⟨k, hk⟩ := by
  simp [signature]
theorem legality_equivalence' (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L)
    (t : Fin L) :
    ((∀ v ∈ flagOf I L k lam t, v ⟨k, hk⟩ = 0) ↔
      (∀ j : Fin I.n, j.val < k → t ≤ lam j → A I j ⟨k, hk⟩ = 0)) ∧
    ((∀ j : Fin I.n, j.val < k → t ≤ lam j → A I j ⟨k, hk⟩ = 0) ↔
      (∀ j : Fin I.n, j < ⟨k, hk⟩ → A I j ⟨k, hk⟩ = 1 → lam j < t)) := by
  constructor
  · constructor
    · intro h j hj htl
      have := h (signature I k j) (Submodule.subset_span ⟨j, hj, htl, rfl⟩)
      rwa [signature_self] at this
    · intro h v hv
      let f : (Fin I.n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj ⟨k, hk⟩
      have hle : flagOf I L k lam t ≤ LinearMap.ker f := by
        unfold flagOf
        rw [Submodule.span_le]
        rintro w ⟨j, hj, htl, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.proj_apply]
        rw [signature_self]; exact h j hj htl
      have := hle hv
      simpa [f] using this
  · constructor
    · intro h j hj hA
      by_contra hlt
      have := h j (by simpa [Fin.lt_def] using hj) (not_lt.mp hlt)
      rw [this] at hA; exact absurd hA (by decide)
    · intro h j hj htl
      by_contra hA
      have := h j (by simpa [Fin.lt_def] using hj) (zmod2_eq_one_of_ne_zero hA)
      exact absurd htl (not_le.mpr this)
theorem proj_signature (I : Instance) (k : ℕ) (j : Fin I.n) :
    proj I.n k (signature I k j) = signature I (k + 1) j := by
  funext c
  by_cases hc : c.val = k
  · simp [proj, signature, hc]
  · have : (k ≤ c.val ↔ k + 1 ≤ c.val) := by omega
    simp [proj, signature, hc, this]
theorem flag_update' (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L)
    (t s : Fin L) :
    flagOf I L (k + 1) (Function.update lam ⟨k, hk⟩ t) s =
      (flagOf I L k lam s).map (proj I.n k) ⊔
        (if s ≤ t then Submodule.span (ZMod 2) {signature I (k + 1) ⟨k, hk⟩} else ⊥) := by
  apply le_antisymm
  · unfold flagOf
    rw [Submodule.span_le]
    rintro v ⟨j, hj, hs, rfl⟩
    by_cases hji : j = ⟨k, hk⟩
    · subst hji
      simp only [Function.update_self] at hs
      apply Submodule.mem_sup_right
      rw [if_pos hs]
      exact Submodule.subset_span rfl
    · have hjk : j.val < k := by
        have : j.val ≠ k := fun h => hji (Fin.ext h)
        omega
      rw [Function.update_of_ne hji] at hs
      apply Submodule.mem_sup_left
      rw [← proj_signature]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, hjk, hs, rfl⟩)
  · apply sup_le
    · rw [Submodule.map_le_iff_le_comap]
      unfold flagOf
      rw [Submodule.span_le]
      rintro v ⟨j, hj, hs, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rw [proj_signature]
      have hji : j ≠ ⟨k, hk⟩ := fun h => by rw [h] at hj; simp at hj
      apply Submodule.subset_span
      exact ⟨j, by omega, by rw [Function.update_of_ne hji]; exact hs, rfl⟩
    · split_ifs with hst
      · rw [Submodule.span_le]
        rintro v rfl
        apply Submodule.subset_span
        exact ⟨⟨k, hk⟩, by simp, by simpa using hst, rfl⟩
      · exact bot_le
theorem flagOf_congr (I : Instance) (L k : ℕ) {lam lam' : Fin I.n → Fin L}
    (h : ∀ j : Fin I.n, j.val < k → lam j = lam' j) : flagOf I L k lam = flagOf I L k lam' := by
  funext s
  unfold flagOf
  congr 1
  ext v
  constructor
  · rintro ⟨j, hj, hs, rfl⟩; exact ⟨j, hj, by rw [← h j hj]; exact hs, rfl⟩
  · rintro ⟨j, hj, hs, rfl⟩; exact ⟨j, hj, by rw [h j hj]; exact hs, rfl⟩
theorem stateOf_congr (I : Instance) (L k : ℕ) {lam lam' : Fin I.n → Fin L}
    (h : ∀ j : Fin I.n, j.val < k → lam j = lam' j) : stateOf I L k lam = stateOf I L k lam' := by
  unfold stateOf
  rw [flagOf_congr I L k h]
  congr 1
  funext j
  split_ifs with hj
  · rw [h j ((mem_frontier I k j).1 hj).1]
  · rfl
theorem LegalPrefix_congr (I : Instance) (L k : ℕ) {lam lam' : Fin I.n → Fin L}
    (h : ∀ j : Fin I.n, j.val < k → lam j = lam' j) :
    LegalPrefix I L k lam ↔ LegalPrefix I L k lam' := by
  unfold LegalPrefix
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj hij hA => ?_, fun i j hi hj hR => ?_⟩
    · rw [← h i hi, ← h j hj]; exact h1 i j hi hj hij hA
    · rw [← h i hi, ← h j hj]; exact h2 i j hi hj hR
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj hij hA => ?_, fun i j hi hj hR => ?_⟩
    · rw [h i hi, h j hj]; exact h1 i j hi hj hij hA
    · rw [h i hi, h j hj]; exact h2 i j hi hj hR
theorem legal_stateOf_iff (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L)
    (t : Fin L) :
    legal I L ⟨k, hk⟩ (stateOf I L k lam) t ↔
      (∀ j : Fin I.n, j.val < k → A I j ⟨k, hk⟩ = 1 → lam j < t) ∧
        (∀ j : Fin I.n, j.val < k → Residual I j ⟨k, hk⟩ → lam j ≠ t) := by
  have hle := legality_equivalence' I L k hk lam t
  have hfr := (frontier_rule' I L k hk lam t).1
  unfold legal stateOf
  simp only
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj hA => (hle.2.1 (hle.1.1 h1)) j (by simpa [Fin.lt_def] using hj) hA, ?_⟩
    apply hfr.1
    intro j hj hR
    have := h2 j hj hR
    rw [if_pos hj] at this
    exact fun e => this (by rw [e])
  · rintro ⟨h1, h2⟩
    refine ⟨hle.1.2 (hle.2.2 fun j hj hA => h1 j (by simpa [Fin.lt_def] using hj) hA), ?_⟩
    intro j hj hR
    rw [if_pos hj]
    intro e
    exact hfr.2 h2 j hj hR (Option.some_injective _ e)
theorem next_stateOf (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L)
    (t : Fin L) :
    next I L ⟨k, hk⟩ (stateOf I L k lam) t =
      stateOf I L (k + 1) (Function.update lam ⟨k, hk⟩ t) := by
  unfold next stateOf
  simp only
  congr 1
  · funext s
    exact (flag_update' I L k hk lam t s).symm
  · funext j
    by_cases hj : j ∈ frontier I (k + 1)
    · rw [if_pos hj, if_pos hj]
      by_cases hji : j = ⟨k, hk⟩
      · subst hji; simp
      · rw [if_neg hji, Function.update_of_ne hji]
        have := (frontier_rule' I L k hk lam t).2 hj
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd h hji
        · rw [if_pos h]
    · rw [if_neg hj, if_neg hj]
theorem stateOf_succ (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L) :
    stateOf I L (k + 1) lam = next I L ⟨k, hk⟩ (stateOf I L k lam) (lam ⟨k, hk⟩) := by
  rw [next_stateOf, Function.update_eq_self]
theorem LegalPrefix_succ_iff (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L) :
    LegalPrefix I L (k + 1) lam ↔
      LegalPrefix I L k lam ∧ legal I L ⟨k, hk⟩ (stateOf I L k lam) (lam ⟨k, hk⟩) := by
  rw [legal_stateOf_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i j hi hj hij hA => h1 i j (by omega) (by omega) hij hA,
      fun i j hi hj hR => h2 i j (by omega) (by omega) hR⟩, ?_, ?_⟩
    · intro j hj hA
      exact h1 j ⟨k, hk⟩ (by omega) (by simp) (by simpa [Fin.lt_def] using hj) hA
    · intro j hj hR
      exact h2 j ⟨k, hk⟩ (by omega) (by simp) hR
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i j hi hj hij hA => ?_, fun i j hi hj hR => ?_⟩
    · have hiv : i.val < j.val := hij
      by_cases hjk : j.val = k
      · have : j = ⟨k, hk⟩ := Fin.ext hjk
        subst this
        exact h3 i (by omega) hA
      · exact h1 i j (by omega) (by omega) hij hA
    · by_cases hjk : j.val = k
      · have : j = ⟨k, hk⟩ := Fin.ext hjk
        subst this
        by_cases hik : i.val = k
        · exact absurd (Fin.ext (by simpa using hik)) (Residual_ne I hR)
        · exact h4 i (by omega) hR
      · by_cases hik : i.val = k
        · have : i = ⟨k, hk⟩ := Fin.ext hik
          subst this
          exact (h4 j (by omega) (Residual_symm I hR)).symm
        · exact h2 i j (by omega) (by omega) hR
theorem dp_invariant' (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) :
    dpSet I L k = {st | ∃ lam : Fin I.n → Fin L, LegalPrefix I L k lam ∧ st = stateOf I L k lam} := by
  induction k with
  | zero =>
    ext st
    simp only [dpSet, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    have h0 : ∀ lam : Fin I.n → Fin L, stateOf I L 0 lam = ((fun _ => ⊥), (fun _ => none)) := by
      intro lam
      unfold stateOf flagOf
      congr 1
      · funext s
        rw [Submodule.span_eq_bot]
        rintro v ⟨j, hj, -⟩
        exact absurd hj (Nat.not_lt_zero _)
      · funext j
        rw [if_neg]
        intro hj
        exact absurd ((mem_frontier I 0 j).1 hj).1 (Nat.not_lt_zero _)
    constructor
    · rintro rfl
      refine ⟨fun _ => ⟨0, hL⟩, ⟨fun i _ hi => absurd hi (Nat.not_lt_zero _),
        fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩, (h0 _).symm⟩
    · rintro ⟨lam, -, rfl⟩
      exact h0 lam
  | succ k ih =>
    have hkn : k < I.n := by omega
    have ih := ih (by omega)
    ext st'
    simp only [dpSet, dif_pos hkn, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨st, hst, t, hleg, rfl⟩
      rw [ih] at hst
      obtain ⟨lam, hlam, rfl⟩ := hst
      set lam' := Function.update lam ⟨k, hkn⟩ t with hlam'
      have hagree : ∀ j : Fin I.n, j.val < k → lam' j = lam j := by
        intro j hj
        rw [hlam', Function.update_of_ne]
        intro e; rw [e] at hj; simp at hj
      have hs : stateOf I L k lam' = stateOf I L k lam := stateOf_congr I L k hagree
      have hlp : LegalPrefix I L k lam' := (LegalPrefix_congr I L k hagree).2 hlam
      have hti : lam' ⟨k, hkn⟩ = t := by rw [hlam']; simp
      refine ⟨lam', (LegalPrefix_succ_iff I L k hkn lam').2 ⟨hlp, by rw [hs, hti]; exact hleg⟩, ?_⟩
      rw [stateOf_succ I L k hkn lam', hs, hti]
    · rintro ⟨lam, hlam, rfl⟩
      obtain ⟨hlp, hleg⟩ := (LegalPrefix_succ_iff I L k hkn lam).1 hlam
      refine ⟨stateOf I L k lam, by rw [ih]; exact ⟨lam, hlp, rfl⟩, lam ⟨k, hkn⟩, hleg, ?_⟩
      exact stateOf_succ I L k hkn lam
theorem IsSchedule_iff_LegalPrefix (I : Instance) (L : ℕ) (lam : Fin I.n → Fin L) :
    IsSchedule I L lam ↔ LegalPrefix I L I.n lam := by
  unfold IsSchedule LegalPrefix
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j _ _ hij hA => h1 i j hij hA, fun i j _ _ hR => h2 i j hR⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij hA => h1 i j i.isLt j.isLt hij hA, fun i j hR => h2 i j i.isLt j.isLt hR⟩
theorem safe_state_merging' (I : Instance) (L k : ℕ) (hk : k ≤ I.n) (lam lam' : Fin I.n → Fin L)
    (h : LegalPrefix I L k lam) (h' : LegalPrefix I L k lam')
    (hs : stateOf I L k lam = stateOf I L k lam') :
    ∀ mu : Fin I.n → Fin L, IsSchedule I L (splice k lam mu) ↔ IsSchedule I L (splice k lam' mu) := by
  intro mu
  set f := splice k lam mu
  set g := splice k lam' mu
  have hf : ∀ j : Fin I.n, j.val < k → f j = lam j := fun j hj => by simp [f, splice, hj]
  have hg : ∀ j : Fin I.n, j.val < k → g j = lam' j := fun j hj => by simp [g, splice, hj]
  have hfg : ∀ j : Fin I.n, k ≤ j.val → f j = g j := fun j hj => by
    simp [f, g, splice, Nat.not_lt.mpr hj]
  have main : ∀ d : ℕ, k + d ≤ I.n →
      (LegalPrefix I L (k + d) f ↔ LegalPrefix I L (k + d) g) ∧
        (LegalPrefix I L (k + d) f → stateOf I L (k + d) f = stateOf I L (k + d) g) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      refine ⟨⟨fun _ => (LegalPrefix_congr I L k hg).2 h', fun _ => (LegalPrefix_congr I L k hf).2 h⟩,
        fun _ => ?_⟩
      rw [stateOf_congr I L k hf, stateOf_congr I L k hg, hs]
    | succ d ih =>
      intro hd
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hm : k + d < I.n := by omega
      rw [show k + (d + 1) = k + d + 1 by omega]
      have he : f ⟨k + d, hm⟩ = g ⟨k + d, hm⟩ := hfg _ (by simp)
      constructor
      · rw [LegalPrefix_succ_iff I L _ hm f, LegalPrefix_succ_iff I L _ hm g]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨ih1.1 h1, by rw [← ih2 h1, ← he]; exact h2⟩
        · rintro ⟨h1, h2⟩
          have h1' := ih1.2 h1
          exact ⟨h1', by rw [ih2 h1', he]; exact h2⟩
      · intro hl
        have h1 := ((LegalPrefix_succ_iff I L _ hm f).1 hl).1
        rw [stateOf_succ I L _ hm f, stateOf_succ I L _ hm g, ih2 h1, he]
  obtain ⟨m1, -⟩ := main (I.n - k) (by omega)
  rw [show k + (I.n - k) = I.n by omega] at m1
  rw [IsSchedule_iff_LegalPrefix, IsSchedule_iff_LegalPrefix]
  exact m1
theorem identity_schedule (I : Instance) (L : ℕ) (h : I.n ≤ L) :
    IsSchedule I L (fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩) := by
  refine ⟨fun i j hij _ => Fin.mk_lt_mk.mpr hij, fun i j hR e => ?_⟩
  exact Residual_ne I hR (Fin.ext (Fin.mk.inj_iff.mp e))
theorem feasible_of_n_zero (I : Instance) (L : ℕ) (h : I.n = 0) : Feasible I L :=
  ⟨fun i => absurd i.isLt (by omega), ⟨fun i => absurd i.isLt (by omega),
    fun i => absurd i.isLt (by omega)⟩⟩
theorem section_5_1_trivial_cases' (I : Instance) (L : ℕ) :
    (I.n = 0 → Feasible I L) ∧
    (∀ h : I.n ≤ L, IsSchedule I L (fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩)) ∧
    (I.Valid → I.m * L < I.n → ¬ Feasible I L) ∧
    (1 ≤ L → I.n ≠ 0 → ¬ I.n ≤ L → 1 ≤ L ∧ L < I.n) :=
  ⟨feasible_of_n_zero I L, identity_schedule I L,
    fun hV hlt hF => absurd (theorem_6_4_eq_15 I L hV hF) (by omega),
    fun hL _ h => ⟨hL, by omega⟩⟩
theorem dpSet_n_nonempty_iff (I : Instance) (L : ℕ) (hL : 1 ≤ L) :
    (dpSet I L I.n).Nonempty ↔ Feasible I L := by
  rw [dp_invariant' I L hL I.n le_rfl]
  constructor
  · rintro ⟨_, lam, hlam, -⟩
    exact ⟨lam, (IsSchedule_iff_LegalPrefix I L lam).2 hlam⟩
  · rintro ⟨lam, hlam⟩
    exact ⟨_, lam, (IsSchedule_iff_LegalPrefix I L lam).1 hlam, rfl⟩
theorem clause_a : ∀ (I : Instance) (L : ℕ), I.Valid → 1 ≤ L →
    (Algorithm1Accepts I L ↔ Feasible I L) := by
  intro I L hV hL
  unfold Algorithm1Accepts
  constructor
  · rintro (h | h | ⟨-, h⟩)
    · exact feasible_of_n_zero I L h
    · exact ⟨_, identity_schedule I L h⟩
    · exact (dpSet_n_nonempty_iff I L hL).1 h
  · intro hF
    by_cases h0 : I.n = 0
    · exact Or.inl h0
    by_cases h1 : I.n ≤ L
    · exact Or.inr (Or.inl h1)
    refine Or.inr (Or.inr ⟨?_, (dpSet_n_nonempty_iff I L hL).2 hF⟩)
    have := theorem_6_4_eq_15 I L hV hF
    omega
end CutRankSched
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.FinalAux
open CutRankSched OAI.Algorithms.SubexponentialSAT OAI.Algorithms.SubexponentialSAT.Computation
theorem frame_length (w : List Bool) : (Encoding.frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [Encoding.frame, List.foldr] at *; omega
theorem encodeList2_length (E Lw : List Bool) :
    (Encoding.encodeList id [E, Lw]).length = 2 * E.length + 2 * Lw.length + 5 := by
  simp [Encoding.encodeList, frame_length]; omega
theorem countWord_length_le (L : ℕ) (hL : 1 ≤ L) : (SqrtLogSpace.countWord L).length ≤ L := by
  unfold SqrtLogSpace.countWord
  rw [if_neg (by omega), Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self
theorem two_pow_le (K κ C : ℕ) (hC : K + 1 ≤ C) :
    2 ^ (K * κ) * 2 ^ (κ * (κ + 1) / 2) ≤ 2 ^ (C * κ ^ 2) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : κ * (κ + 1) / 2 ≤ κ * κ := by
    rcases Nat.eq_zero_or_pos κ with h | h
    · subst h; simp
    · apply Nat.div_le_of_le_mul; nlinarith
  have h2 : K * κ ≤ K * (κ * κ) := by
    rcases Nat.eq_zero_or_pos κ with h | h
    · subst h; simp
    · exact Nat.mul_le_mul_left _ (by nlinarith)
  calc K * κ + κ * (κ + 1) / 2 ≤ K * (κ * κ) + κ * κ := by omega
    _ = (K + 1) * κ ^ 2 := by ring
    _ ≤ C * κ ^ 2 := Nat.mul_le_mul_right _ hC
theorem sb_le_G (I : Instance) (L K C : ℕ) (hC : K + 1 ≤ C) :
    2 ^ (K * cutRank I) * Sb I L ≤
      2 ^ (C * cutRank I ^ 2) * (L + 1) ^ cutRank I * L ^ width I := by
  unfold Sb
  have := two_pow_le K (cutRank I) C hC
  calc 2 ^ (K * cutRank I) * (2 ^ (cutRank I * (cutRank I + 1) / 2) * (L + 1) ^ cutRank I *
        L ^ width I)
      = (2 ^ (K * cutRank I) * 2 ^ (cutRank I * (cutRank I + 1) / 2)) * (L + 1) ^ cutRank I *
        L ^ width I := by ring
    _ ≤ 2 ^ (C * cutRank I ^ 2) * (L + 1) ^ cutRank I * L ^ width I := by gcongr
theorem one_le_G (I : Instance) (L C : ℕ) (hL : 1 ≤ L) :
    1 ≤ 2 ^ (C * cutRank I ^ 2) * (L + 1) ^ cutRank I * L ^ width I := by
  have h1 : 1 ≤ 2 ^ (C * cutRank I ^ 2) := Nat.one_le_two_pow
  have h2 : 1 ≤ (L + 1) ^ cutRank I := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ L ^ width I := Nat.one_le_pow _ _ (by omega)
  calc 1 = 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr
theorem core_bound (a T r Q G : ℕ) (hG : 1 ≤ G) (hT : T ≤ Q * G) (hr : r ≤ Q) :
    a + T + r + 1 ≤ G * (2 * Q + a + 1) := by
  have : a + r + 1 ≤ G * (Q + a + 1) := by nlinarith
  nlinarith
end CutRankSched.Impl.FinalAux
namespace CutRankSched
open CutRankSched.Impl CutRankSched.Impl.FinalAux OAI.Algorithms.SubexponentialSAT OAI.Algorithms.SubexponentialSAT.Computation
theorem clause_c : ∃ (M : PrimitiveMachine) (out : Fin M.tapeCount) (C : ℕ), ∀ (I : Instance) (L : ℕ),
      I.Valid → 1 ≤ L →
        FindsWithin M out (encInput I L) (Feasible I L)
          (fun w => ∃ lam : Fin I.n → Fin L, IsSchedule I L lam ∧ w = encSchedule lam)
          (timeBound C I L) (spaceBound C I L) := by
  obtain ⟨P, K, hP⟩ := dp_fr
  obtain ⟨M, out, c, hM⟩ := top_machine P
  let C := max (K + 1) (max (3 * K + 3) (c * (2 * K * 65 ^ K + 200)))
  refine ⟨M, out, C, fun I L hV hL => ?_⟩
  obtain ⟨res, T, hW, hans, hsched, hres, hT⟩ := hP I L hV hL
  obtain ⟨time, final, htr, hstate, htape, htime, hspace⟩ :=
    hM (encInstance I) (SqrtLogSpace.countWord L) res T hW
  classical
  set N := I.n + I.m + 1 with hN
  set G := 2 ^ (C * cutRank I ^ 2) * (L + 1) ^ cutRank I * L ^ width I with hGdef
  set E := (encInstance I).length with hE
  have hC1 : K + 1 ≤ C := le_max_left _ _
  have hC2 : 3 * K + 3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : c * (2 * K * 65 ^ K + 200) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hG1 : 1 ≤ G := one_le_G I L C hL
  have hN1 : 1 ≤ N := by omega
  have hElen : E ≤ 64 * N ^ 3 := encInstance_length_le I
  have hX : E + 1 ≤ 65 * N ^ 3 := by
    have : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
    omega
  have hQ : K * (E + 1) ^ K ≤ K * 65 ^ K * N ^ (3 * K) := by
    calc K * (E + 1) ^ K ≤ K * (65 * N ^ 3) ^ K := by gcongr
      _ = K * 65 ^ K * N ^ (3 * K) := by rw [mul_pow, ← pow_mul]; ring
  have hTG : T ≤ K * (E + 1) ^ K * G := by
    refine hT.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (sb_le_G I L K C hC1)
  have hlw := countWord_length_le L hL
  have hin := encodeList2_length (encInstance I) (SqrtLogSpace.countWord L)
  have hNpow : ∀ j, j ≤ C → N ^ j ≤ N ^ C := fun j hj => Nat.pow_le_pow_right hN1 hj
  have hN3 : N ^ 3 ≤ N ^ C := hNpow 3 (by omega)
  have hN3K : N ^ (3 * K) ≤ N ^ C := hNpow _ (by omega)
  refine ⟨time, final, htr, ?_, ?_, ?_, ?_⟩
  · rw [hstate]
    congr 1
    by_cases hF : Feasible I L
    · simp [hF, hans.mpr hF]
    · have : res.head?.getD false = false := by
        cases h : res.head?.getD false
        · rfl
        · exact absurd (hans.mp h) hF
      simp [hF, this]
  · intro hF
    obtain ⟨lam, hlam, htl⟩ := hsched hF
    exact ⟨encSchedule lam, ⟨lam, hlam, rfl⟩, htl ▸ htape⟩
  · 
    refine htime.trans ?_
    unfold timeBound
    set inl := (Encoding.encodeList id [encInstance I, SqrtLogSpace.countWord L]).length with hinl
    set Q := K * (E + 1) ^ K with hQdef
    have hcore := core_bound inl T res.length Q G hG1 hTG hres
    have hNC1 : 1 ≤ N ^ C := Nat.one_le_pow _ _ hN1
    have hLN : N ^ C ≤ L * N ^ C := Nat.le_mul_of_pos_left _ (by omega)
    have hLN' : L ≤ L * N ^ C := Nat.le_mul_of_pos_right _ (by omega)
    have hA : 2 * Q + inl + 1 ≤ L * ((2 * K * 65 ^ K + 200) * N ^ C) := by
      have h1 : K * 65 ^ K * N ^ (3 * K) ≤ K * 65 ^ K * N ^ C := Nat.mul_le_mul_left _ hN3K
      have h2 : K * 65 ^ K * N ^ C ≤ L * (K * 65 ^ K * N ^ C) := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : L * ((2 * K * 65 ^ K + 200) * N ^ C) = 2 * (L * (K * 65 ^ K * N ^ C)) + 200 * (L * N ^ C) := by ring
      rw [h3]
      have h4 : inl = 2 * E + 2 * (SqrtLogSpace.countWord L).length + 5 := hin
      linarith
    calc c * (inl + T + res.length + 1) ≤ c * (G * (2 * Q + inl + 1)) := Nat.mul_le_mul_left _ hcore
      _ ≤ c * (G * (L * ((2 * K * 65 ^ K + 200) * N ^ C))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA)
      _ = G * L * ((c * (2 * K * 65 ^ K + 200)) * N ^ C) := by ring
      _ ≤ G * L * (C * N ^ C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC3)
      _ = 2 ^ (C * cutRank I ^ 2) * (L + 1) ^ cutRank I * L ^ (width I + 1) * (C * N ^ C) := by
          rw [hGdef, pow_succ]; ring
  · 
    intro k c' hk hc'
    have hs := hspace k c' hk hc'
    have hinput : encInput I L = Encoding.encodeList id [encInstance I, SqrtLogSpace.countWord L] := rfl
    rw [hinput]
    unfold spaceBound
    set Q := K * (E + 1) ^ K with hQdef
    have hcore := core_bound E T res.length Q G hG1 hTG hres
    have hA : 2 * Q + E + 1 ≤ (2 * K * 65 ^ K + 200) * N ^ C := by
      have h1 : K * 65 ^ K * N ^ (3 * K) ≤ K * 65 ^ K * N ^ C := Nat.mul_le_mul_left _ hN3K
      have h3 : (2 * K * 65 ^ K + 200) * N ^ C = 2 * (K * 65 ^ K * N ^ C) + 200 * N ^ C := by ring
      rw [h3]
      linarith
    have hb : c * (E + T + res.length + 1) ≤ G * (C * N ^ C) :=
      calc c * (E + T + res.length + 1) ≤ c * (G * (2 * Q + E + 1)) := Nat.mul_le_mul_left _ hcore
        _ ≤ c * (G * ((2 * K * 65 ^ K + 200) * N ^ C)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA)
        _ = G * ((c * (2 * K * 65 ^ K + 200)) * N ^ C) := by ring
        _ ≤ G * (C * N ^ C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC3)
    rw [hGdef, hN] at hb
    have hs' : SqrtLogSpace.visitedSpace c' ≤
        (Encoding.encodeList id [encInstance I, SqrtLogSpace.countWord L]).length +
          c * (E + T + res.length + 1) := hs
    calc SqrtLogSpace.visitedSpace c' ≤ _ := hs'
      _ ≤ _ := by rw [Nat.add_comm]; exact Nat.add_le_add_right hb _
theorem theorem_5_2_assembled :
    (∀ (I : Instance) (L : ℕ), I.Valid → 1 ≤ L → (Algorithm1Accepts I L ↔ Feasible I L)) ∧
    (∃ (M : PrimitiveMachine) (C : ℕ), ∀ (I : Instance) (L : ℕ), I.Valid → 1 ≤ L →
      DecidesWithin M (encInput I L) (Feasible I L) (timeBound C I L) (spaceBound C I L)) ∧
    (∃ (M : PrimitiveMachine) (out : Fin M.tapeCount) (C : ℕ), ∀ (I : Instance) (L : ℕ),
      I.Valid → 1 ≤ L →
        FindsWithin M out (encInput I L) (Feasible I L)
          (fun w => ∃ lam : Fin I.n → Fin L, IsSchedule I L lam ∧ w = encSchedule lam)
          (timeBound C I L) (spaceBound C I L)) := by
  refine ⟨clause_a, ?_, clause_c⟩
  obtain ⟨M, out, C, h⟩ := clause_c
  refine ⟨M, C, fun I L hV hL => ?_⟩
  obtain ⟨time, final, htr, hst, -, ht, hs⟩ := h I L hV hL
  exact ⟨time, final, htr, hst, ht, hs⟩
end CutRankSched
end
open OAI.Algorithms.SubexponentialSAT.Computation
open CutRankSched
theorem solution :
    (∀ (I : Instance) (L : ℕ), I.Valid → 1 ≤ L → (Algorithm1Accepts I L ↔ Feasible I L)) ∧
    (∃ (M : PrimitiveMachine) (C : ℕ), ∀ (I : Instance) (L : ℕ), I.Valid → 1 ≤ L →
      DecidesWithin M (encInput I L) (Feasible I L) (timeBound C I L) (spaceBound C I L)) ∧
    (∃ (M : PrimitiveMachine) (out : Fin M.tapeCount) (C : ℕ), ∀ (I : Instance) (L : ℕ),
      I.Valid → 1 ≤ L →
        FindsWithin M out (encInput I L) (Feasible I L)
          (fun w => ∃ lam : Fin I.n → Fin L, IsSchedule I L lam ∧ w = encSchedule lam)
          (timeBound C I L) (spaceBound C I L)) :=
  CutRankSched.theorem_5_2_assembled

