-- Prove2me | Definitions.hex_31.hex_84.Def_CutRankSched_Impl_Lib
-- name    : CutRankSched_Impl_Lib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:36:10.035054+00:00
-- url     : https://prove2.me/theorems/3184fe9c-429b-532b-8de4-90d493bcb7a1
-- title:
--   Verified list-level DP facts for the cut-rank DP machine (parsing, representation, layers, VM compiler)
-- statement:
--   Verified facts about the list-level realization of Algorithm 1 (the cut-rank DP of Theorem 5.2), used to build the stack-machine implementation.
--
--   1. **Parsing.** On the compacted input $\mathrm{compact}(E,w)$ of an instance $I$ and budget $L\ge1$, `datOf` recovers $n$, $m$, the matrices $[A_{ij}=1]$ and $[\{i,j\}\in E(X^\circ)]$, and $L$ itself whenever $L$ has at most $|E|$ bits (otherwise $n<L$). Moreover $|E|\le 64(n+m+1)^3$.
--
--   2. **Representation.** For every state $\sigma$ of the DP set at cut $k$, the list representation $\mathrm{sr}(\sigma)$ commutes with the legality test (10)+(5) and the update (11): $\mathrm{legal}_R(\mathrm{sr}\,\sigma,t)=\mathrm{legal}(\sigma,t)$ and $\mathrm{next}_R(\mathrm{sr}\,\sigma,t)=\mathrm{sr}(\mathrm{next}(\sigma,t))$. The map $\mathrm{sr}$ is injective, its size is at most $64(L+1)(n+1)^2 2^{\kappa_\pi}$ (every subspace in a reachable flag has dimension at most $\kappa_\pi$), and the serialization key is prefix-free.
--
--   3. **Layers.** A duplicate-free list representing the DP set at cut $k$ is mapped, by expanding all successors, radix-sorting by the key and removing adjacent duplicates, to a duplicate-free list representing the DP set at cut $k+1$. Each layer has at most $S_b(I,L)=2^{\kappa_\pi(\kappa_\pi+1)/2}(L+1)^{\kappa_\pi}L^{w^\circ}$ elements (state count). Every element of the next layer has a predecessor (backtracking), and any chain of legal steps from the initial state yields a feasible assignment.
--
--   4. **Decision.** In the nontrivial case ($L<n$, $mL\ge n$) the last layer is nonempty iff the instance is feasible. Algorithm 1 accepts iff the instance is feasible (clause (a)).
--
--   5. **VM compilation.** Every stack-VM program compiles to a four-stack Groundwork program whose running time is the number of executed primitives times $K(R+1)^K$, where $R$ bounds the sizes of contexts and popped values.
--
--   **Formalization Note** This module packages proved lemmas (no `sorry`) in the namespace `CutRankSched.Impl` and the sub-namespaces `ParseAux`, `ReprAux`, `AlgoAux`, `VMAux`, `MathB`; it imports the Proved milestones `flag_update`, `frontier_rule`, `legality_equivalence`, `dp_invariant` and `theorem_6_4_eq_15`.
-- source:
--   Zhao–Chen–Li–Kong–Peng–Yu–Yue, Cut-Rank Dynamic Programming for Fixed-Event Hardware-Constrained Pauli-Rotation Scheduling, Algorithm 1 (p.10), Theorem 5.2 and its proof (pp.10–11), Lemma 5.3

import Mathlib
import Definitions.hex_31.hex_55.Def_CutRankSched_Instance
import Definitions.hex_75.hex_4d.Def_CutRankSched_frontier
import Definitions.hex_d6.hex_2a.Def_CutRankSched_width
import Definitions.hex_a0.hex_1f.Def_CutRankSched_cutRank
import Definitions.hex_14.hex_09.Def_CutRankSched_rowSpace
import Definitions.hex_6d.hex_2b.Def_CutRankSched_dpSet
import Definitions.hex_78.hex_80.Def_CutRankSched_flagOf
import Definitions.hex_2c.hex_30.Def_CutRankSched_stateOf
import Theorems.hex_a9.hex_af.Thm_CutRankSched_dp_invariant
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Definitions.hex_bf.hex_d4.Def_CutRankSched_next
import Definitions.hex_87.hex_72.Def_CutRankSched_legal
import Theorems.hex_53.hex_f9.Thm_CutRankSched_flag_update
import Theorems.hex_cb.hex_bd.Thm_CutRankSched_frontier_rule
import Theorems.hex_a0.hex_8f.Thm_CutRankSched_legality_equivalence
import Definitions.hex_e7.hex_ef.Def_CutRankSched_Instance_Valid
import Definitions.hex_f1.hex_e9.Def_CutRankSched_A
import Definitions.hex_8d.hex_2c.Def_CutRankSched_Overlap
import Definitions.hex_7b.hex_e3.Def_CutRankSched_Residual
import Definitions.hex_a2.hex_4c.Def_CutRankSched_IsSchedule
import Definitions.hex_09.hex_06.Def_CutRankSched_Feasible
import Definitions.hex_8b.hex_5a.Def_CutRankSched_signature
import Definitions.hex_1d.hex_42.Def_CutRankSched_proj
import Definitions.hex_8d.hex_87.Def_CutRankSched_State
import Definitions.hex_71.hex_f5.Def_CutRankSched_LegalPrefix
import Definitions.hex_9a.hex_38.Def_CutRankSched_splice
import Definitions.hex_1c.hex_9a.Def_CutRankSched_Algorithm1Accepts
import Theorems.hex_2e.hex_7d.Thm_CutRankSched_theorem_6_4_eq_15
import Theorems.hex_54.hex_7f.Thm_Groundwork_TM_Frag_Within_seq
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_a8.hex_9b.Thm_Groundwork_TM_Frag_Within_of_runs
import Theorems.hex_f3.hex_65.Thm_Groundwork_TM_Frag_seq_runs
import Theorems.hex_a9.hex_20.Thm_Groundwork_TM_Frag_branch_runs_true
import Theorems.hex_bb.hex_16.Thm_Groundwork_TM_Frag_branch_runs_false
import Theorems.hex_b0.hex_a8.Thm_Groundwork_TM_Frag_loop_runs_iter
import Theorems.hex_ae.hex_b0.Thm_Groundwork_TM_Frag_loop_runs_exit
import Theorems.hex_d7.hex_97.Thm_Groundwork_TM_dupF_within
import Theorems.hex_f6.hex_e6.Thm_Groundwork_TM_swapF_within
import Theorems.hex_11.hex_ce.Thm_Groundwork_TM_consF_within
import Theorems.hex_8b.hex_33.Thm_Groundwork_TM_unconsF_within
import Theorems.hex_df.hex_6c.Thm_Groundwork_TM_toA_within
import Theorems.hex_9b.hex_92.Thm_Groundwork_TM_toB_within
import Theorems.hex_19.hex_8c.Thm_Groundwork_TM_fromA_within
import Theorems.hex_48.hex_e1.Thm_Groundwork_TM_fromB_within
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Definitions.hex_2b.hex_80.Def_CutRankSched_Impl_Spec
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
open Module
namespace CutRankSched.MathB
universe u
abbrev Pq (q : ℕ) : ℕ := ∏ j ∈ Finset.Icc 1 q, (2 ^ j - 1)
theorem Pq_succ (q : ℕ) : Pq (q + 1) = Pq q * (2 ^ (q + 1) - 1) :=
  Finset.prod_Icc_succ_top (by omega) _
theorem Pq_pos (q : ℕ) : 0 < Pq q := by
  induction q with
  | zero => simp [Pq]
  | succ q ih =>
    rw [Pq_succ]
    have : 1 ≤ 2 ^ (q + 1) - 1 := by
      have : 2 ≤ 2 ^ (q + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.mul_pos ih this
abbrev WF (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] (L : ℕ) : Type u :=
  {U : Fin L → Submodule (ZMod 2) V // Antitone U}
section
variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
instance finite_submodule : Finite (Submodule (ZMod 2) V) := by
  have : Finite V := Module.finite_of_finite (ZMod 2)
  exact Finite.of_injective (fun p : Submodule (ZMod 2) V => (p : Set V)) SetLike.coe_injective
instance finite_WF (L : ℕ) : Finite (WF V L) := Subtype.finite
abbrev Hyp (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] : Type u :=
  {H : Submodule (ZMod 2) V // finrank (ZMod 2) H + 1 = finrank (ZMod 2) V}
theorem ker_finrank (f : Module.Dual (ZMod 2) V) (hf : f ≠ 0) :
    finrank (ZMod 2) (LinearMap.ker f) + 1 = finrank (ZMod 2) V := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  have h1 : finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range f)
    simpa using this
  have h2 : finrank (ZMod 2) (LinearMap.range f) ≠ 0 := by
    intro h0
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact hf h0
  omega
theorem exists_hyp (U : Submodule (ZMod 2) V) (hU : U ≠ ⊤) : ∃ H : Hyp V, U ≤ H.1 := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.mpr hU)
  exact ⟨⟨LinearMap.ker f, ker_finrank f hf⟩, hle⟩
instance finite_hyp : Finite (Hyp V) := Subtype.finite
theorem card_hyp_le : Nat.card (Hyp V) + 1 ≤ 2 ^ finrank (ZMod 2) V := by
  classical
  have hex : ∀ H : Hyp V, ∃ f : Module.Dual (ZMod 2) V, f ≠ 0 ∧ LinearMap.ker f = H.1 := by
    intro H
    have hne : H.1 ≠ ⊤ := by
      intro h
      have := H.2
      rw [h, finrank_top] at this
      omega
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top H.1 (lt_top_iff_ne_top.mpr hne)
    refine ⟨f, hf, (Submodule.eq_of_le_of_finrank_eq hle ?_).symm⟩
    have := ker_finrank f hf
    have := H.2
    omega
  choose F hF0 hFk using hex
  let g : Option (Hyp V) → Module.Dual (ZMod 2) V := fun o => o.elim 0 F
  have hg : Function.Injective g := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd hab.symm (hF0 b)
    · exact absurd hab (hF0 a)
    · simp only [g, Option.elim] at hab
      have : a.1 = b.1 := by rw [← hFk a, ← hFk b, hab]
      rw [Subtype.ext this]
  haveI : Finite (Module.Dual (ZMod 2) V) := Module.finite_of_finite (ZMod 2)
  have hc := Nat.card_le_card_of_injective g hg
  haveI : Fintype (Hyp V) := Fintype.ofFinite _
  have e1 : Nat.card (Option (Hyp V)) = Nat.card (Hyp V) + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
  have e2 : Nat.card (Module.Dual (ZMod 2) V) = 2 ^ finrank (ZMod 2) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Subspace.dual_finrank_eq]
    simp
  rw [e1, e2] at hc
  exact hc
end
theorem card_WF_le : ∀ (q : ℕ) (V : Type u) [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V], finrank (ZMod 2) V = q → ∀ L : ℕ,
      Nat.card (WF V L) ≤ Pq q * (L + q).choose q := by
  intro q
  induction q with
  | zero =>
    intro V _ _ _ hq L
    have hsub : Subsingleton (Submodule (ZMod 2) V) := by
      have : Subsingleton V := Module.finrank_zero_iff.mp hq
      infer_instance
    have : Subsingleton (WF V L) := by
      constructor
      intro a b
      apply Subtype.ext
      funext s
      exact Subsingleton.elim _ _
    have := Finite.card_le_one_iff_subsingleton.mpr this
    simp [Pq]
    omega
  | succ q ihq =>
    intro V _ _ _ hq L
    induction L with
    | zero =>
      have : Subsingleton (WF V 0) := by
        constructor
        intro a b
        apply Subtype.ext
        funext s
        exact Fin.elim0 s
      have h1 := Finite.card_le_one_iff_subsingleton.mpr this
      have := Pq_pos (q + 1)
      simp
      omega
    | succ L ihL =>
      classical
      let Φ : WF V (L + 1) → WF V L ⊕ (Σ H : Hyp V, WF H.1 (L + 1)) := fun U =>
        if h : U.1 0 = ⊤ then
          Sum.inl ⟨fun i => U.1 i.succ, fun i j hij => U.2 (Fin.succ_le_succ_iff.mpr hij)⟩
        else
          Sum.inr ⟨(exists_hyp (U.1 0) h).choose,
            ⟨fun s => Submodule.comap ((exists_hyp (U.1 0) h).choose.1.subtype) (U.1 s),
              fun i j hij => Submodule.comap_mono (U.2 hij)⟩⟩
      let Ψ : WF V L ⊕ (Σ H : Hyp V, WF H.1 (L + 1)) → (Fin (L + 1) → Submodule (ZMod 2) V) :=
        fun x => x.elim (fun T => Fin.cons ⊤ T.1) (fun p => fun s => Submodule.map p.1.1.subtype (p.2.1 s))
      have hΨΦ : ∀ U, Ψ (Φ U) = U.1 := by
        intro U
        by_cases h : U.1 0 = ⊤
        · simp only [Φ, h, dif_pos, Ψ, Sum.elim_inl]
          funext s
          refine Fin.cases ?_ (fun i => ?_) s
          · simp [h]
          · simp
        · simp only [Φ, h, dif_neg, not_false_eq_true, Ψ, Sum.elim_inr]
          funext s
          rw [Submodule.map_comap_subtype]
          have h1 := (exists_hyp (U.1 0) h).choose_spec
          have h2 : U.1 s ≤ U.1 0 := U.2 (Fin.zero_le s)
          exact inf_eq_right.mpr (h2.trans h1)
      have hinj : Function.Injective Φ := by
        intro a b hab
        apply Subtype.ext
        rw [← hΨΦ a, ← hΨΦ b, hab]
      haveI : Fintype (Hyp V) := Fintype.ofFinite _
      have hc := Nat.card_le_card_of_injective Φ hinj
      rw [Nat.card_sum, Nat.card_sigma] at hc
      have hH : ∀ H : Hyp V, Nat.card (WF H.1 (L + 1)) ≤ Pq q * (L + 1 + q).choose q := by
        intro H
        exact ihq H.1 (by have := H.2; omega) (L + 1)
      have hsum : ∑ H : Hyp V, Nat.card (WF H.1 (L + 1)) ≤
          Fintype.card (Hyp V) * (Pq q * (L + 1 + q).choose q) := by
        have := Finset.sum_le_card_nsmul Finset.univ (fun H : Hyp V => Nat.card (WF H.1 (L + 1)))
          (Pq q * (L + 1 + q).choose q) (fun H _ => hH H)
        simpa using this
      have hcard : Fintype.card (Hyp V) ≤ 2 ^ (q + 1) - 1 := by
        have := card_hyp_le (V := V)
        rw [hq, Nat.card_eq_fintype_card] at this
        omega
      have hpas : (L + 1 + (q + 1)).choose (q + 1) =
          (L + (q + 1)).choose (q + 1) + (L + 1 + q).choose q := by
        have : L + 1 + (q + 1) = (L + 1 + q) + 1 := by omega
        rw [this, Nat.choose_succ_succ']
        have : L + 1 + q = L + (q + 1) := by omega
        rw [this]; ring
      rw [hpas, Pq_succ]
      refine hc.trans ?_
      calc _
          ≤ Pq q * (2 ^ (q + 1) - 1) * (L + (q + 1)).choose (q + 1) +
            (2 ^ (q + 1) - 1) * (Pq q * (L + 1 + q).choose q) := by
            have := ihL
            rw [Pq_succ] at this
            exact Nat.add_le_add this (hsum.trans (Nat.mul_le_mul_right _ hcard))
        _ = Pq q * (2 ^ (q + 1) - 1) * ((L + (q + 1)).choose (q + 1) + (L + 1 + q).choose q) := by
            ring
theorem Pq_le (q : ℕ) : Pq q ≤ 2 ^ (q * (q + 1) / 2) := by
  induction q with
  | zero => simp [Pq]
  | succ q ih =>
    rw [Pq_succ]
    have e : (q + 1) * (q + 1 + 1) / 2 = q * (q + 1) / 2 + (q + 1) := by
      have : (q + 1) * (q + 1 + 1) = q * (q + 1) + 2 * (q + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    rw [e, pow_add 2 (q * (q + 1) / 2) (q + 1)]
    exact Nat.mul_le_mul ih (Nat.sub_le (2 ^ (q + 1)) 1)
theorem choose_le_pow' (L q : ℕ) : (L + q).choose q ≤ (L + 1) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := Nat.add_one_mul_choose_eq (L + q) q
    have e : L + (q + 1) = L + q + 1 := by omega
    rw [e]
    have h2 : (L + q + 1).choose (q + 1) * (q + 1) ≤ (L + 1) ^ (q + 1) * (q + 1) := by
      rw [← h]
      calc (L + q + 1) * (L + q).choose q ≤ (L + q + 1) * (L + 1) ^ q := Nat.mul_le_mul_left _ ih
        _ ≤ ((L + 1) * (q + 1)) * (L + 1) ^ q := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (L + 1) ^ (q + 1) * (q + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
theorem bound_le (q L : ℕ) :
    Pq q * (L + q).choose q ≤ 2 ^ (q * (q + 1) / 2) * (L + 1) ^ q :=
  Nat.mul_le_mul (Pq_le q) (choose_le_pow' L q)
theorem lemma_5_3' (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (q L : ℕ) (hq : Module.finrank (ZMod 2) V = q) :
    Nat.card {U : Fin L → Submodule (ZMod 2) V // Antitone U} ≤
        (∏ j ∈ Finset.Icc 1 q, (2 ^ j - 1)) * (L + q).choose q ∧
      (∏ j ∈ Finset.Icc 1 q, (2 ^ j - 1)) * (L + q).choose q ≤ 2 ^ (q * (q + 1) / 2) * (L + 1) ^ q :=
  ⟨card_WF_le q V hq L, bound_le q L⟩
end CutRankSched.MathB
namespace CutRankSched.MathB
theorem flagOf_le_rowSpace (I : Instance) (L k : ℕ) (lam : Fin I.n → Fin L) (s : Fin L) :
    flagOf I L k lam s ≤ rowSpace I k := by
  apply Submodule.span_mono
  rintro v ⟨j, hj, -, rfl⟩
  exact ⟨j, hj, rfl⟩
theorem flagOf_antitone (I : Instance) (L k : ℕ) (lam : Fin I.n → Fin L) :
    Antitone (flagOf I L k lam) := by
  intro s s' hss
  apply Submodule.span_mono
  rintro v ⟨j, hj, hs, rfl⟩
  exact ⟨j, hj, hss.trans hs, rfl⟩
theorem mem_dpSet (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) :
    ∃ lam : Fin I.n → Fin L, LegalPrefix I L k lam ∧ st = stateOf I L k lam := by
  rw [dp_invariant I L hL k hk] at hst
  exact hst
theorem dp_flag_le_rowSpace (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) (s : Fin L) : st.1 s ≤ rowSpace I k := by
  obtain ⟨lam, -, rfl⟩ := mem_dpSet I L hL k hk st hst
  exact flagOf_le_rowSpace I L k lam s
theorem dp_flag_antitone (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) : Antitone st.1 := by
  obtain ⟨lam, -, rfl⟩ := mem_dpSet I L hL k hk st hst
  exact flagOf_antitone I L k lam
theorem dp_label (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) (j : Fin I.n) :
    (j ∉ frontier I k → st.2 j = none) ∧ (j ∈ frontier I k → ∃ x, st.2 j = some x) := by
  obtain ⟨lam, -, rfl⟩ := mem_dpSet I L hL k hk st hst
  constructor
  · intro h; simp [stateOf, h]
  · intro h; exact ⟨lam j, by simp [stateOf, h]⟩
noncomputable def padMap (n k : ℕ) : ({b : Fin n // k ≤ b.val} → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearMap.pi fun c : Fin n =>
    if h : k ≤ c.val then LinearMap.proj (⟨c, h⟩ : {b : Fin n // k ≤ b.val}) else 0
theorem finrank_rowSpace_le_rank (I : Instance) (k : ℕ) :
    finrank (ZMod 2) (rowSpace I k) ≤ (cross I k).rank := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : rowSpace I k ≤
      Submodule.map (padMap I.n k) (Submodule.span (ZMod 2) (Set.range (cross I k).row)) := by
    apply Submodule.span_le.mpr
    rintro v ⟨j, hj, rfl⟩
    refine ⟨(cross I k).row ⟨j, hj⟩, Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    funext c
    simp only [padMap, LinearMap.pi_apply, signature]
    by_cases h : k ≤ c.val
    · simp [h, Matrix.row, cross]
    · simp [h]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
theorem finrank_rowSpace_le_cutRank (I : Instance) (k : ℕ) (hk : k ≤ I.n) :
    finrank (ZMod 2) (rowSpace I k) ≤ cutRank I :=
  (finrank_rowSpace_le_rank I k).trans
    (Finset.le_sup (f := fun k => (cross I k).rank) (Finset.mem_range.mpr (by omega)))
theorem card_frontier_le_width (I : Instance) (k : ℕ) (hk : k ≤ I.n) :
    (frontier I k).card ≤ width I :=
  Finset.le_sup (f := fun k => (frontier I k).card) (Finset.mem_range.mpr (by omega))
theorem dim_flag_le (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) (s : Fin L) :
    finrank (ZMod 2) (st.1 s) ≤ cutRank I :=
  (Submodule.finrank_mono (dp_flag_le_rowSpace I L hL k hk st hst s)).trans
    (finrank_rowSpace_le_cutRank I k hk)
theorem state_count_aux (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) :
    (dpSet I L k).ncard ≤
      Nat.card (WF (rowSpace I k) L) * L ^ (frontier I k).card := by
  classical
  let R := rowSpace I k
  let g : dpSet I L k → WF R L × ((frontier I k) → Fin L) := fun st =>
    (⟨fun s => Submodule.comap R.subtype (st.1.1 s), fun i j hij =>
        Submodule.comap_mono (dp_flag_antitone I L hL k hk st.1 st.2 hij)⟩,
      fun j => (st.1.2 j.1).getD ⟨0, hL⟩)
  have hg : Function.Injective g := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [g, Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    apply Subtype.ext
    apply Prod.ext
    · funext s
      have e : Submodule.comap R.subtype (a.1 s) = Submodule.comap R.subtype (b.1 s) :=
        congrFun (congrArg Subtype.val h1) s
      have ea : Submodule.map R.subtype (Submodule.comap R.subtype (a.1 s)) = a.1 s := by
        rw [Submodule.map_comap_subtype]
        exact inf_eq_right.mpr (dp_flag_le_rowSpace I L hL k hk a ha s)
      have eb : Submodule.map R.subtype (Submodule.comap R.subtype (b.1 s)) = b.1 s := by
        rw [Submodule.map_comap_subtype]
        exact inf_eq_right.mpr (dp_flag_le_rowSpace I L hL k hk b hb s)
      rw [← ea, ← eb, e]
    · funext j
      by_cases hj : j ∈ frontier I k
      · obtain ⟨x, hx⟩ := (dp_label I L hL k hk a ha j).2 hj
        obtain ⟨y, hy⟩ := (dp_label I L hL k hk b hb j).2 hj
        have e := congrFun h2 ⟨j, hj⟩
        simp only [hx, hy, Option.getD_some] at e
        rw [hx, hy, e]
      · rw [(dp_label I L hL k hk a ha j).1 hj, (dp_label I L hL k hk b hb j).1 hj]
  have hc := Nat.card_le_card_of_injective g hg
  rw [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_fun] at hc
  simpa using hc
theorem state_count' (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) :
    (dpSet I L k).ncard ≤
        2 ^ (Module.finrank (ZMod 2) (rowSpace I k) * (Module.finrank (ZMod 2) (rowSpace I k) + 1) / 2) *
          (L + 1) ^ Module.finrank (ZMod 2) (rowSpace I k) * L ^ (frontier I k).card ∧
      2 ^ (Module.finrank (ZMod 2) (rowSpace I k) * (Module.finrank (ZMod 2) (rowSpace I k) + 1) / 2) *
          (L + 1) ^ Module.finrank (ZMod 2) (rowSpace I k) * L ^ (frontier I k).card ≤
        2 ^ (cutRank I * (cutRank I + 1) / 2) * (L + 1) ^ cutRank I * L ^ width I := by
  set q := Module.finrank (ZMod 2) (rowSpace I k) with hq
  refine ⟨?_, ?_⟩
  · refine (state_count_aux I L hL k hk).trans (Nat.mul_le_mul_right _ ?_)
    exact (card_WF_le q (rowSpace I k) hq.symm L).trans (bound_le q L)
  · have h1 := finrank_rowSpace_le_cutRank I k hk
    have h2 := card_frontier_le_width I k hk
    rw [← hq] at h1
    refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
    · exact Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (Nat.mul_le_mul h1 (by omega)))
    · exact Nat.pow_le_pow_right (by omega) h1
    · exact Nat.pow_le_pow_right hL h2
end CutRankSched.MathB
end

section
set_option autoImplicit false
namespace CutRankSched
theorem ncard_dpSet_le_Sb (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) :
    (dpSet I L k).ncard ≤ CutRankSched.Impl.Sb I L := by
  have h := MathB.state_count' I L hL k hk
  exact h.1.trans h.2
theorem dpSet_finite (I : Instance) (L : ℕ) (k : ℕ) : (dpSet I L k).Finite := by
  haveI : Finite (Fin L → Submodule (ZMod 2) (Fin I.n → ZMod 2)) := inferInstance
  exact Set.toFinite _
theorem finrank_flag_le (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) (st : State I L)
    (hst : st ∈ dpSet I L k) (s : Fin L) : Module.finrank (ZMod 2) (st.1 s) ≤ cutRank I :=
  MathB.dim_flag_le I L hL k hk st hst s
end CutRankSched
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.ReprAux
open CutRankSched OAI.Algorithms.SubexponentialSAT CutRankSched.Impl
theorem mem_canon (l : List Vec) (x : Vec) : x ∈ canon l ↔ x ∈ l := by
  simp [canon, List.mem_insertionSort, List.mem_dedup]
theorem nodup_canon (l : List Vec) : (canon l).Nodup :=
  (List.perm_insertionSort (· ≤ ·) l.dedup).nodup_iff.2 (List.nodup_dedup l)
theorem canon_eq (l l' : List Vec) (h : ∀ x, x ∈ l ↔ x ∈ l') : canon l = canon l' := by
  apply List.Perm.eq_of_sortedLE (List.sortedLE_insertionSort) (List.sortedLE_insertionSort)
  change (canon l).Perm (canon l')
  rw [List.perm_ext_iff_of_nodup (nodup_canon l) (nodup_canon l')]
  intro x; rw [mem_canon, mem_canon, h]
theorem length_canon_le (l : List Vec) : (canon l).length ≤ l.length := by
  simp only [canon, List.length_insertionSort]
  exact (List.dedup_sublist l).length_le
theorem length_vecOf {n : ℕ} (v : Fin n → ZMod 2) : (vecOf v).length = n := by simp [vecOf]
theorem getD_vecOf {n : ℕ} (v : Fin n → ZMod 2) (c : ℕ) (hc : c < n) :
    (vecOf v).getD c false = decide (v ⟨c, hc⟩ = 1) := by
  simp [vecOf, List.getD_eq_getElem?_getD, hc]
theorem zmod2_eq_of_decide {a b : ZMod 2} (h : decide (a = 1) = decide (b = 1)) : a = b := by
  revert a b; decide
theorem vecOf_injective {n : ℕ} : Function.Injective (vecOf : (Fin n → ZMod 2) → Vec) := by
  intro v w h
  funext c
  have := congrArg (fun l => l.getD c.val false) h
  simp only [getD_vecOf _ _ c.2] at this
  exact zmod2_eq_of_decide this
theorem vecOf_eq_iff {n : ℕ} (v w : Fin n → ZMod 2) : vecOf v = vecOf w ↔ v = w :=
  vecOf_injective.eq_iff
theorem projV_vecOf {n : ℕ} (k : ℕ) (v : Fin n → ZMod 2) : projV k (vecOf v) = vecOf (proj n k v) := by
  apply List.ext_getElem
  · simp [projV, vecOf]
  · intro c h1 h2
    have hc : c < n := by simpa [vecOf] using h2
    simp only [projV, vecOf, List.getElem_map, List.getElem_range, List.getElem_finRange]
    rw [← vecOf, getD_vecOf _ _ hc]
    simp only [proj, LinearMap.pi_apply]
    by_cases hk : c = k
    · simp [hk]
    · simp [hk]
theorem addV_vecOf {n : ℕ} (a b : Fin n → ZMod 2) : addV (vecOf a) (vecOf b) = vecOf (a + b) := by
  apply List.ext_getElem
  · simp [addV, vecOf]
  · intro c h1 h2
    simp only [addV, vecOf, List.getElem_zipWith, List.getElem_map, List.getElem_finRange, Pi.add_apply]
    generalize a _ = x; generalize b _ = y
    revert x y; decide
theorem mem_subOf {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (x : Vec) :
    x ∈ subOf U ↔ ∃ u ∈ U, vecOf u = x := by
  classical
  unfold subOf
  rw [mem_canon]
  simp
theorem length_subOf_le {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (subOf U).length ≤ 2 ^ Module.finrank (ZMod 2) U := by
  classical
  unfold subOf
  refine (length_canon_le _).trans ?_
  rw [List.length_map, Finset.length_toList]
  have h1 : (Finset.univ.filter (· ∈ U)).card = Fintype.card U := by
    rw [Fintype.card_subtype]
  rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card]
theorem subOf_injective {n : ℕ} : Function.Injective (subOf : Submodule (ZMod 2) (Fin n → ZMod 2) → List Vec) := by
  intro U V h
  have key : ∀ (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → ZMod 2), u ∈ W ↔ vecOf u ∈ subOf W := by
    intro W u
    rw [mem_subOf]
    constructor
    · intro hu; exact ⟨u, hu, rfl⟩
    · rintro ⟨w, hw, hwe⟩; rwa [vecOf_injective hwe] at hw
  ext u
  rw [key U, key V, h]
variable {I : Instance} {L : ℕ} {d : Dat}
theorem Lc_eq (hd : RepD I L d) : d.Lc = L := by
  obtain ⟨hn, -, hL, -, hLn, -⟩ := hd
  simp only [Dat.Lc, hn, hL]; omega
theorem mem_frontier (k : ℕ) (j : Fin I.n) :
    j ∈ frontier I k ↔ j.val < k ∧ ∃ h : Fin I.n, k ≤ h.val ∧ Residual I j h := by
  unfold CutRankSched.frontier; simp
theorem frontB_iff (hd : RepD I L d) (k : ℕ) (j : Fin I.n) : frontB d k j = true ↔ j ∈ frontier I k := by
  obtain ⟨hn, -, -, -, -, -, hR, -⟩ := hd
  rw [mem_frontier]
  simp only [frontB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, hn]
  constructor
  · rintro ⟨hj, h, hh, hk, hm⟩
    exact ⟨hj, ⟨h, hh⟩, hk, (hR j ⟨h, hh⟩).1 hm⟩
  · rintro ⟨hj, h, hk, hr⟩
    exact ⟨hj, h.val, h.2, hk, (hR j h).2 hr⟩
theorem sigV_eq (hd : RepD I L d) (k' : ℕ) (j : Fin I.n) : sigV d k' j = vecOf (signature I k' j) := by
  obtain ⟨hn, -, -, -, -, hA, -⟩ := hd
  apply List.ext_getElem
  · simp [sigV, vecOf, hn]
  · intro c h1 h2
    have hc : c < I.n := by simpa [vecOf] using h2
    simp only [sigV, vecOf, List.getElem_map, List.getElem_range, List.getElem_finRange, signature]
    have := hA j ⟨c, hc⟩
    by_cases hk : k' ≤ c
    · simp only [hk, decide_true, Bool.true_and, if_true]
      simp only [Fin.cast_mk] at *
      cases h : mget d.Amat j c
      · simp only [h, Bool.false_eq_true, false_iff] at this; simp [hk, this]
      · simp only [h, true_iff] at this; simp [hk, this]
    · simp [hk]
theorem srOf_fst_length (st : State I L) : (srOf st).1.length = L := by simp [srOf]
theorem srOf_fst_getD (st : State I L) (t : Fin L) : (srOf st).1.getD t [] = subOf (st.1 t) := by
  simp [srOf, List.getD_eq_getElem?_getD, t.2]
theorem srOf_fst_getElem (st : State I L) (s : ℕ) (h : s < (srOf st).1.length) :
    (srOf st).1[s] = subOf (st.1 ⟨s, by simpa [srOf] using h⟩) := by
  simp [srOf]
theorem srOf_snd_getElem (st : State I L) (j : ℕ) (h : j < (srOf st).2.length) :
    (srOf st).2[j] = (st.2 ⟨j, by simpa [srOf] using h⟩).map Fin.val := by
  simp [srOf]
theorem srOf_snd_getD (st : State I L) (j : Fin I.n) : (srOf st).2.getD j none = (st.2 j).map Fin.val := by
  simp [srOf, List.getD_eq_getElem?_getD, j.2]
theorem map_val_ne {L : ℕ} (o : Option (Fin L)) (t : Fin L) :
    (o.map Fin.val != some (t : ℕ)) = true ↔ o ≠ some t := by
  cases o with
  | none => simp
  | some a => simp [Fin.ext_iff]
theorem legal1 (st : State I L) (k : ℕ) (hk : k < I.n) (t : Fin L) :
    ((srOf st).1.getD t []).all (fun v => !(v.getD k false)) = true ↔ ∀ v ∈ st.1 t, v ⟨k, hk⟩ = 0 := by
  rw [srOf_fst_getD, List.all_eq_true]
  constructor
  · intro h v hv
    have := h (vecOf v) ((mem_subOf _ _).2 ⟨v, hv, rfl⟩)
    rw [getD_vecOf _ _ hk] at this
    revert this; generalize v ⟨k, hk⟩ = a; revert a; decide
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := (mem_subOf _ _).1 hx
    rw [getD_vecOf _ _ hk]
    have := h v hv
    revert this; generalize v ⟨k, hk⟩ = a; revert a; decide
theorem subOf_eq_canon {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (l : List Vec)
    (h : ∀ x, x ∈ l ↔ ∃ w ∈ W, vecOf w = x) : subOf W = canon l := by
  classical
  unfold subOf
  apply canon_eq
  intro x; rw [h]; simp
theorem mem_sup_span {n : ℕ} (k : ℕ) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (b w : Fin n → ZMod 2) :
    w ∈ U.map (proj n k) ⊔ Submodule.span (ZMod 2) {b} ↔
      ∃ u ∈ U, w = proj n k u ∨ w = b + proj n k u := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    refine ⟨u, hu, ?_⟩
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h01 a with rfl | rfl
    · left; simp
    · right; simp [add_comm]
  · rintro ⟨u, hu, h | h⟩
    · exact ⟨proj n k u, Submodule.mem_map_of_mem hu, 0, Submodule.zero_mem _, by simp [h]⟩
    · exact ⟨proj n k u, Submodule.mem_map_of_mem hu, b, Submodule.mem_span_singleton_self b,
        by rw [h, add_comm]⟩
theorem residual_symm {I : Instance} {i j : Fin I.n} (h : Residual I i j) : Residual I j i := by
  obtain ⟨⟨hne, hov⟩, ha⟩ := h
  refine ⟨⟨hne.symm, by rwa [Set.inter_comm]⟩, ?_⟩
  rw [← ha]
  simp only [A, symp]
  rw [dotProduct_comm (I.p j).1, dotProduct_comm (I.p j).2, add_comm]
theorem stateOf_zero (I : Instance) (L : ℕ) (lam : Fin I.n → Fin L) :
    stateOf I L 0 lam = ((fun _ => ⊥), (fun _ => none)) := by
  unfold stateOf flagOf
  ext1
  · funext s; simp
  · funext j
    have : j ∉ CutRankSched.frontier I 0 := by rw [mem_frontier]; simp
    simp [this]
theorem next_stateOf (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L) :
    next I L ⟨k, hk⟩ (stateOf I L k lam) (lam ⟨k, hk⟩) = stateOf I L (k + 1) lam := by
  unfold next
  ext1
  · funext s
    have := flag_update I L k hk lam (lam ⟨k, hk⟩) s
    rw [Function.update_eq_self] at this
    change Submodule.map (proj I.n k) (flagOf I L k lam s) ⊔ _ = flagOf I L (k + 1) lam s
    rw [this]
  · funext j
    simp only [stateOf]
    by_cases hj : j ∈ CutRankSched.frontier I (k + 1)
    · rw [if_pos hj, if_pos hj]
      by_cases hjk : j = ⟨k, hk⟩
      · rw [if_pos hjk, hjk]
      · rw [if_neg hjk]
        have := (frontier_rule I L k hk lam (lam ⟨k, hk⟩)).2 hj
        rw [Finset.mem_insert] at this
        rw [if_pos (this.resolve_left hjk)]
    · rw [if_neg hj, if_neg hj]
theorem legalPrefix_succ (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L)
    (hp : LegalPrefix I L k lam) (hl : legal I L ⟨k, hk⟩ (stateOf I L k lam) (lam ⟨k, hk⟩)) :
    LegalPrefix I L (k + 1) lam := by
  obtain ⟨hl1, hl2⟩ := hl
  have le := legality_equivalence I L k hk lam (lam ⟨k, hk⟩)
  have A1 : ∀ j : Fin I.n, j < ⟨k, hk⟩ → A I j ⟨k, hk⟩ = 1 → lam j < lam ⟨k, hk⟩ :=
    le.2.1 (le.1.1 hl1)
  have R1 : ∀ j : Fin I.n, j.val < k → Residual I j ⟨k, hk⟩ → lam j ≠ lam ⟨k, hk⟩ := by
    apply (frontier_rule I L k hk lam (lam ⟨k, hk⟩)).1.1
    intro j hj hr
    have := hl2 j hj hr
    simp only [stateOf, if_pos hj] at this
    exact fun h => this (by rw [h])
  obtain ⟨hp1, hp2⟩ := hp
  constructor
  · intro i j hi hj hij ha
    by_cases hjk : j.val < k
    · exact hp1 i j (by have := Fin.lt_def.1 hij; omega) hjk hij ha
    · have : j = ⟨k, hk⟩ := Fin.ext (by simp only []; omega)
      subst this
      exact A1 i hij ha
  · intro i j hi hj hr
    by_cases hik : i.val < k <;> by_cases hjk : j.val < k
    · exact hp2 i j hik hjk hr
    · have : j = ⟨k, hk⟩ := Fin.ext (by simp only []; omega)
      subst this; exact R1 i hik hr
    · have : i = ⟨k, hk⟩ := Fin.ext (by simp only []; omega)
      subst this; exact fun h => R1 j hjk (residual_symm hr) h.symm
    · have h1 : i = ⟨k, hk⟩ := Fin.ext (by simp only []; omega)
      have h2 : j = ⟨k, hk⟩ := Fin.ext (by simp only []; omega)
      exact absurd (h1.trans h2.symm) hr.1.1
open Groundwork in
theorem len_list_le {α : Type} [Enc α] (l : List α) (B : ℕ) (h : ∀ a ∈ l, len a ≤ B) :
    len l ≤ l.length * (B + 2) + 2 := by
  induction l with
  | nil => simp [len_nil]
  | cons a l ih =>
    rw [len_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith
def PF {α : Type} (f : α → List Bool) : Prop := ∀ a b s t, f a ++ s = f b ++ t → a = b ∧ s = t
theorem pf_serB : PF serB := by
  intro a b s t h
  simp only [serB, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  exact h
theorem pf_serL {α : Type} {f : α → List Bool} (hf : PF f) : PF (serL f) := by
  intro a b s t h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa [serL] using h
    | cons y l => simp [serL] at h
  | cons x l ih =>
    cases b with
    | nil => simp [serL] at h
    | cons y l' =>
      simp only [serL, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, h2⟩ := hf x y _ _ h
      have := ih l' (by simpa [serL, List.append_assoc] using h2)
      exact ⟨by rw [this.1], this.2⟩
theorem pf_serO {α : Type} {f : α → List Bool} (hf : PF f) : PF (serO f) := by
  intro a b s t h
  cases a with
  | none => cases b with
    | none => simpa [serO] using h
    | some y => simp [serO] at h
  | some x => cases b with
    | none => simp [serO] at h
    | some y =>
      simp only [serO, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h2⟩ := hf x y _ _ h
      exact ⟨rfl, h2⟩
theorem pf_serN : PF serN := by
  intro a b s t h
  obtain ⟨h1, h2⟩ := pf_serL pf_serB _ _ _ _ h
  refine ⟨?_, h2⟩
  rw [← ParseAux.bitsVal_bits a, ← ParseAux.bitsVal_bits b, h1]
open Groundwork in
theorem len_nat_eq_bits (k : ℕ) : len k = len k.bits := rfl
open Groundwork in
def LB {α : Type} [Enc α] (f : α → List Bool) : Prop := ∀ a, (f a).length ≤ 4 * len a
open Groundwork in
theorem lb_serB : LB serB := by intro a; simp [serB, len_bool]
open Groundwork in
theorem lb_serL {α : Type} [Enc α] {f : α → List Bool} (hf : LB f) : LB (serL f) := by
  intro l
  induction l with
  | nil => simp [serL, len_nil]
  | cons a l ih =>
    have e : (serL f (a :: l)).length = 2 + (f a).length + (serL f l).length := by
      simp [serL]; omega
    rw [e, len_cons]
    have := hf a
    omega
open Groundwork in
theorem lb_serO {α : Type} [Enc α] {f : α → List Bool} (hf : LB f) : LB (serO f) := by
  intro o
  cases o with
  | none => simp [serO, len_none]
  | some a => have := hf a; simp [serO, len_some]; omega
open Groundwork in
theorem lb_serN : LB serN := by
  intro k
  rw [len_nat_eq_bits]
  exact lb_serL lb_serB k.bits
end CutRankSched.Impl.ReprAux
namespace CutRankSched.Impl
open CutRankSched OAI.Algorithms.SubexponentialSAT ReprAux
variable {I : Instance} {L : ℕ} {d : Dat}
theorem legalR_srOf (hd : RepD I L d) (k : ℕ) (hk : k < I.n) (st : State I L) (t : Fin L) :
    legalR d k (srOf st) t = true ↔ legal I L ⟨k, hk⟩ st t := by
  have hn : d.n = I.n := hd.1
  have hR := hd.2.2.2.2.2.2.1
  unfold legalR legal
  rw [Bool.and_eq_true, legal1 st k hk t]
  apply and_congr Iff.rfl
  rw [List.all_eq_true, show min k d.n = k by omega]
  simp only [List.mem_range]
  constructor
  · intro h j hj hres
    have hjk : j.val < k := ((mem_frontier k j).1 hj).1
    have := h j.val hjk
    rw [srOf_snd_getD st j, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at this
    rcases this with (h1 | h1) | h1
    · have := (frontB_iff hd k j).2 hj; simp_all
    · have := (hR j ⟨k, hk⟩).2 hres; simp_all
    · exact (map_val_ne _ _).1 h1
  · intro h j hj
    have hjn : j < I.n := by omega
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    have e := srOf_snd_getD st ⟨j, hjn⟩
    simp only at e
    rw [e]
    by_cases hf : frontB d k j = true
    · by_cases hr : mget d.Rmat j k = true
      · right
        rw [map_val_ne]
        exact h ⟨j, hjn⟩ ((frontB_iff hd k ⟨j, hjn⟩).1 hf) ((hR ⟨j, hjn⟩ ⟨k, hk⟩).1 hr)
      · left; right; simpa using hr
    · left; left; simpa using hf
theorem nextR_srOf (hd : RepD I L d) (k : ℕ) (hk : k < I.n) (st : State I L) (t : Fin L) :
    nextR d k (srOf st) t = srOf (next I L ⟨k, hk⟩ st t) := by
  have hn : d.n = I.n := hd.1
  unfold nextR
  ext1
  · apply List.ext_getElem
    · simp [srOf]
    · intro s h1 h2
      have hs : s < L := by simpa [srOf] using h2
      rw [srOf_fst_getElem]
      simp only [List.getElem_map, List.getElem_range]
      have e1 := srOf_fst_getD st ⟨s, hs⟩
      simp only at e1
      rw [e1, sigV_eq hd (k + 1) ⟨k, hk⟩]
      symm
      apply subOf_eq_canon
      intro x
      simp only [next, List.mem_append, List.mem_map]
      have hle : ((⟨s, hs⟩ : Fin L) ≤ t) ↔ s ≤ (t : ℕ) := Iff.rfl
      by_cases hst : s ≤ (t : ℕ)
      · simp only [hst, if_true, show ((⟨s, hs⟩ : Fin L) ≤ t) from hst, mem_sup_span, List.mem_map]
        constructor
        · rintro (⟨y, hy, rfl⟩ | ⟨y, ⟨z, hz, rfl⟩, rfl⟩)
          · obtain ⟨u, hu, rfl⟩ := (mem_subOf _ _).1 hy
            exact ⟨proj I.n k u, ⟨u, hu, Or.inl rfl⟩, by rw [projV_vecOf]⟩
          · obtain ⟨u, hu, rfl⟩ := (mem_subOf _ _).1 hz
            exact ⟨_, ⟨u, hu, Or.inr rfl⟩, by rw [projV_vecOf, addV_vecOf]⟩
        · rintro ⟨w, ⟨u, hu, rfl | rfl⟩, rfl⟩
          · exact Or.inl ⟨vecOf u, (mem_subOf _ _).2 ⟨u, hu, rfl⟩, projV_vecOf _ _⟩
          · exact Or.inr ⟨_, ⟨vecOf u, (mem_subOf _ _).2 ⟨u, hu, rfl⟩, rfl⟩, by rw [projV_vecOf, addV_vecOf]⟩
      · have : ¬ ((⟨s, hs⟩ : Fin L) ≤ t) := hst
        simp only [hst, this, if_false, List.not_mem_nil, or_false, sup_bot_eq, Submodule.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨u, hu, rfl⟩ := (mem_subOf _ _).1 hy
          exact ⟨proj I.n k u, ⟨u, hu, rfl⟩, by rw [projV_vecOf]⟩
        · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨vecOf u, (mem_subOf _ _).2 ⟨u, hu, rfl⟩, projV_vecOf _ _⟩
  · apply List.ext_getElem
    · simp [srOf, hn]
    · intro j h1 h2
      have hj : j < I.n := by simpa [srOf] using h2
      rw [srOf_snd_getElem]
      simp only [List.getElem_map, List.getElem_range]
      have e2 := srOf_snd_getD st ⟨j, hj⟩
      simp only at e2
      have ef := frontB_iff hd (k + 1) ⟨j, hj⟩
      simp only at ef
      simp only [next]
      by_cases hf : frontB d (k + 1) j = true
      · have hf' := ef.1 hf
        rw [if_pos hf, if_pos hf']
        by_cases hjk : j = k
        · have : (⟨j, hj⟩ : Fin I.n) = ⟨k, hk⟩ := Fin.ext hjk
          rw [if_pos hjk, if_pos this]; rfl
        · have : (⟨j, hj⟩ : Fin I.n) ≠ ⟨k, hk⟩ := fun h => hjk (Fin.mk.inj h)
          rw [if_neg hjk, if_neg this, e2]
      · have hf' : (⟨j, hj⟩ : Fin I.n) ∉ CutRankSched.frontier I (k + 1) := fun h => hf (ef.2 h)
        rw [if_neg hf, if_neg hf']
        rfl
theorem initR_eq (hd : RepD I L d) :
    initR d = srOf (((fun _ => ⊥), (fun _ => none)) : State I L) := by
  have hn : d.n = I.n := hd.1
  have hsub : subOf (⊥ : Submodule (ZMod 2) (Fin I.n → ZMod 2)) = [List.replicate d.n false] := by
    rw [subOf_eq_canon _ [List.replicate d.n false]]
    · simp [canon]
    · intro x
      simp only [List.mem_singleton, Submodule.mem_bot, exists_eq_left]
      have : vecOf (0 : Fin I.n → ZMod 2) = List.replicate d.n false := by
        rw [hn]; apply List.ext_getElem <;> simp [vecOf]
      rw [this]; exact eq_comm
  unfold initR srOf
  ext1
  · simp only [hsub, Lc_eq hd]
    apply List.ext_getElem <;> simp
  · simp only [hn]
    apply List.ext_getElem <;> simp
theorem srOf_injective : Function.Injective (srOf : State I L → SR) := by
  intro a b h
  ext1
  · funext s
    have := congrArg (fun x : SR => x.1.getD s.val []) h
    simp only [srOf_fst_getD] at this
    exact subOf_injective this
  · funext j
    have := congrArg (fun x : SR => x.2.getD j.val none) h
    simp only [srOf_snd_getD] at this
    exact Option.map_injective Fin.val_injective this
theorem mem_succR_srOf (hd : RepD I L d) (k : ℕ) (hk : k < I.n) (st : State I L) (x : SR) :
    x ∈ succR d k (srOf st) ↔
      ∃ t : Fin L, legal I L ⟨k, hk⟩ st t ∧ x = srOf (next I L ⟨k, hk⟩ st t) := by
  unfold succR
  rw [List.mem_filterMap, Lc_eq hd]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [List.mem_range] at ht
    split_ifs at h with hl
    obtain rfl := Option.some.inj h
    have := (legalR_srOf hd k hk st ⟨t, ht⟩).1 hl
    exact ⟨⟨t, ht⟩, this, nextR_srOf hd k hk st ⟨t, ht⟩⟩
  · rintro ⟨t, hl, rfl⟩
    refine ⟨t, List.mem_range.2 t.2, ?_⟩
    rw [if_pos ((legalR_srOf hd k hk st t).2 hl), nextR_srOf hd k hk st t]
theorem dpSet_succ_iff (hd : RepD I L d) (k : ℕ) (hk : k < I.n) (x : SR) :
    (∃ st ∈ dpSet I L (k + 1), x = srOf st) ↔ ∃ st ∈ dpSet I L k, x ∈ succR d k (srOf st) := by
  simp only [dpSet, dif_pos hk, Set.mem_setOf_eq]
  constructor
  · rintro ⟨st', ⟨st, hst, t, hl, rfl⟩, rfl⟩
    exact ⟨st, hst, (mem_succR_srOf hd k hk st _).2 ⟨t, hl, rfl⟩⟩
  · rintro ⟨st, hst, hx⟩
    obtain ⟨t, hl, rfl⟩ := (mem_succR_srOf hd k hk st x).1 hx
    exact ⟨_, ⟨st, hst, t, hl, rfl⟩, rfl⟩
theorem mem_stepsTo (k : ℕ) (x y : SR) (t : ℕ) :
    t ∈ stepsTo d k x y ↔ t < d.Lc ∧ legalR d k x t = true ∧ nextR d k x t = y := by
  simp [stepsTo, List.mem_filter, List.mem_range]
theorem chain_sound (hd : RepD I L d) (lam : Fin I.n → Fin L) (xs : ℕ → SR)
    (h0 : xs 0 = initR d)
    (hstep : ∀ (k : ℕ) (hk : k < I.n), legalR d k (xs k) (lam ⟨k, hk⟩) = true ∧
      nextR d k (xs k) (lam ⟨k, hk⟩) = xs (k + 1)) :
    IsSchedule I L lam := by
  have key : ∀ k, k ≤ I.n → xs k = srOf (stateOf I L k lam) ∧ LegalPrefix I L k lam := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by rw [h0, stateOf_zero, initR_eq hd], ?_, ?_⟩
      · intro i j hi; omega
      · intro i j hi; omega
    | succ k ih =>
      intro hk1
      have hk : k < I.n := by omega
      obtain ⟨hx, hp⟩ := ih (by omega)
      obtain ⟨hl, hn⟩ := hstep k hk
      rw [hx] at hl hn
      have hl' := (legalR_srOf hd k hk _ _).1 hl
      rw [nextR_srOf hd k hk, next_stateOf] at hn
      exact ⟨hn.symm, legalPrefix_succ I L k hk lam hp hl'⟩
  obtain ⟨-, hp1, hp2⟩ := key I.n le_rfl
  exact ⟨fun i j hij ha => hp1 i j i.2 j.2 hij ha, fun i j hr => hp2 i j i.2 j.2 hr⟩
theorem len_srOf_le (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) (st : State I L) (hst : st ∈ dpSet I L k) :
    Groundwork.len (srOf st) ≤ 64 * (L + 1) * (I.n + 1) ^ 2 * 2 ^ cutRank I := by
  set X := 2 ^ cutRank I with hX
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have hsub : ∀ s : Fin L, Groundwork.len (subOf (st.1 s)) ≤ X * (3 * I.n + 4) + 2 := by
    intro s
    have h1 := len_list_le (subOf (st.1 s)) (3 * I.n + 2) (by
      intro v hv
      obtain ⟨u, -, rfl⟩ := (mem_subOf _ _).1 hv
      rw [Groundwork.len_bools, length_vecOf])
    have h2 := length_subOf_le (st.1 s)
    have h3 : 2 ^ Module.finrank (ZMod 2) (st.1 s) ≤ X :=
      Nat.pow_le_pow_right (by norm_num) (finrank_flag_le I L hL k hk st hst s)
    have : (subOf (st.1 s)).length * (3 * I.n + 2 + 2) ≤ X * (3 * I.n + 4) :=
      Nat.mul_le_mul (h2.trans h3) le_rfl
    omega
  have hfst : Groundwork.len (srOf st).1 ≤ L * (X * (3 * I.n + 4) + 2 + 2) + 2 := by
    have := len_list_le (srOf st).1 (X * (3 * I.n + 4) + 2) (by
      intro a ha
      simp only [srOf, List.mem_map, List.mem_finRange, true_and] at ha
      obtain ⟨s, rfl⟩ := ha
      exact hsub s)
    rwa [srOf_fst_length] at this
  have hsnd : Groundwork.len (srOf st).2 ≤ I.n * (3 * L + 6 + 2) + 2 := by
    have := len_list_le (srOf st).2 (3 * L + 6) (by
      intro a ha
      simp only [srOf, List.mem_map, List.mem_finRange, true_and] at ha
      obtain ⟨j, rfl⟩ := ha
      cases h : st.2 j with
      | none => simp [Groundwork.len_none]
      | some v =>
        simp only [Option.map_some, Groundwork.len_some, Groundwork.len_nat]
        have : Nat.size v.val ≤ L := (Nat.size_le.2 (lt_of_lt_of_le v.2 (Nat.lt_two_pow_self).le)).trans le_rfl
        have h' : Nat.size v.val ≤ v.val := Nat.size_le.2 Nat.lt_two_pow_self
        have := v.2
        omega)
    simpa [srOf] using this
  have hpair : Groundwork.len (srOf st) = Groundwork.len (srOf st).1 + Groundwork.len (srOf st).2 + 2 :=
    Groundwork.len_pair _ _
  rw [hpair]
  have e : 64 * (L + 1) * (I.n + 1) ^ 2 * X = 64 * (L + 1) * (I.n + 1) ^ 2 * X := rfl
  nlinarith [Nat.zero_le (L * X * I.n), Nat.zero_le (L * I.n), Nat.zero_le (L * X), Nat.zero_le (I.n * X),
    Nat.zero_le (L * I.n * I.n * X), Nat.zero_le (I.n * I.n * X), Nat.mul_le_mul_left (L * I.n) hX1,
    Nat.mul_le_mul_left L hX1, Nat.mul_le_mul_left I.n hX1, Nat.mul_le_mul_left 1 hX1]
theorem ser_prefix (x y : SR) (s t : List Bool) (h : ser x ++ s = ser y ++ t) : x = y ∧ s = t := by
  unfold ser at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := pf_serL (pf_serL (pf_serL pf_serB)) _ _ _ _ h
  obtain ⟨h3, h4⟩ := pf_serL (pf_serO pf_serN) _ _ _ _ h2
  exact ⟨Prod.ext h1 h3, h4⟩
theorem ser_length_le (x : SR) : (ser x).length ≤ 4 * Groundwork.len x := by
  unfold ser
  rw [List.length_append, Groundwork.len_pair]
  have h1 := lb_serL (lb_serL (lb_serL lb_serB)) x.1
  have h2 := lb_serL (lb_serO lb_serN) x.2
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
namespace CutRankSched.Impl.AlgoAux
open CutRankSched
def keyN : ℕ → ℕ → SR → ℕ
  | 0, _, _ => 0
  | c + 1, j, x => (if keyBit j x then 2 ^ c else 0) + keyN c (j + 1) x
theorem keyN_lt (c j : ℕ) (x : SR) : keyN c j x < 2 ^ c := by
  induction c generalizing j with
  | zero => simp [keyN]
  | succ c ih =>
    have := ih (j + 1)
    simp only [keyN, pow_succ]
    split_ifs <;> omega
theorem keyN_bits (c j : ℕ) (x y : SR) (h : keyN c j x = keyN c j y) :
    ∀ i, j ≤ i → i < j + c → keyBit i x = keyBit i y := by
  induction c generalizing j with
  | zero => intro i h1 h2; omega
  | succ c ih =>
    have hx := keyN_lt c (j + 1) x
    have hy := keyN_lt c (j + 1) y
    simp only [keyN] at h
    have hb : keyBit j x = keyBit j y := by
      cases hbx : keyBit j x <;> cases hby : keyBit j y <;> simp_all <;> omega
    have hr : keyN c (j + 1) x = keyN c (j + 1) y := by
      rw [hb] at h; omega
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact hb
    · exact ih (j + 1) hr i h1 (by omega)
theorem rpass_pairwise (j c : ℕ) (l : List SR)
    (h : l.Pairwise (fun x y => keyN c (j + 1) x ≤ keyN c (j + 1) y)) :
    (rpass j l).Pairwise (fun x y => keyN (c + 1) j x ≤ keyN (c + 1) j y) := by
  unfold rpass
  rw [List.pairwise_append, List.pairwise_filter, List.pairwise_filter]
  refine ⟨h.imp ?_, h.imp ?_, ?_⟩
  · intro x y hxy hx hy
    simp only [Bool.not_eq_true'] at hx hy
    simp [keyN, hx, hy, hxy]
  · intro x y hxy hx hy
    simp [keyN, hx, hy, hxy]
  · intro x hx y hy
    simp only [List.mem_filter, Bool.not_eq_true'] at hx hy
    have := keyN_lt c (j + 1) x
    simp [keyN, hx.2, hy.2]
    omega
theorem rsort_pairwise (P : ℕ) : ∀ j, j ≤ P → ∀ l : List SR,
    l.Pairwise (fun x y => keyN (P - j) j x ≤ keyN (P - j) j y) →
    (rsort j l).Pairwise (fun x y => keyN P 0 x ≤ keyN P 0 y) := by
  intro j
  induction j with
  | zero => intro _ l h; simpa [rsort] using h
  | succ j ih =>
    intro hj l h
    simp only [rsort]
    apply ih (by omega)
    have e : P - j = (P - (j + 1)) + 1 := by omega
    rw [e]
    exact rpass_pairwise j _ l h
theorem le_keyLen (s : List SR) (x : SR) (hx : x ∈ s) : (ser x).length ≤ keyLen s := by
  induction s with
  | nil => simp at hx
  | cons a s ih =>
    simp only [keyLen, List.map_cons, List.foldr_cons] at *
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)
theorem eq_of_ser_getD (x y : SR) (h : ∀ i, (ser x).getD i false = (ser y).getD i false) :
    x = y := by
  have key : ∀ x y : SR, (ser x).length ≤ (ser y).length →
      (∀ i, (ser x).getD i false = (ser y).getD i false) → x = y := by
    intro x y hle h
    have ht : (ser y).take (ser x).length = ser x := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        have := h i
        rw [List.getD_eq_getElem _ _ h2] at this
        rw [List.getElem_take, this, List.getD_eq_getElem]
    have hy : ser x ++ (ser y).drop (ser x).length = ser y ++ [] := by
      conv_rhs => rw [List.append_nil, ← List.take_append_drop (ser x).length (ser y)]
      rw [ht]
    exact (ser_prefix x y _ _ hy).1
  rcases le_total (ser x).length (ser y).length with hle | hle
  · exact key x y hle h
  · exact (key y x hle (fun i => (h i).symm)).symm
theorem eq_of_keyN (s : List SR) (P : ℕ) (hP : keyLen s ≤ P) (x y : SR) (hx : x ∈ s) (hy : y ∈ s)
    (h : keyN P 0 x = keyN P 0 y) : x = y := by
  apply eq_of_ser_getD
  intro i
  by_cases hi : i < P
  · exact keyN_bits P 0 x y h i (Nat.zero_le _) (by omega)
  · have h1 := le_keyLen s x hx
    have h2 := le_keyLen s y hy
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
theorem destutter_eq_dedup_of {α : Type} [DecidableEq α] {r : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise r → (∀ x ∈ l, ∀ y ∈ l, r x y → r y x → x = y) →
      l.destutter (· ≠ ·) = l.dedup
  | [], _, _ => by simp
  | [x], _, _ => by simp
  | x :: y :: xs, h, ha => by
    rw [List.pairwise_cons] at h
    have ha' : ∀ a ∈ y :: xs, ∀ b ∈ y :: xs, r a b → r b a → a = b :=
      fun a ha1 b hb1 => ha a (List.mem_cons_of_mem _ ha1) b (List.mem_cons_of_mem _ hb1)
    have ih := destutter_eq_dedup_of h.2 ha'
    rw [List.destutter_cons_cons, ← List.destutter_cons', ← List.destutter_cons', ih]
    obtain rfl | hxy := eq_or_ne x y
    · simpa using ih
    · have hxy' := hxy
      simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons] at h
      have : x ∉ xs := fun hx ↦ hxy (ha x (by simp) y (by simp) h.1.1 (h.2.1 x hx))
      rw [if_pos hxy, List.dedup_cons_of_notMem (a := x) (by simp [*])]
end CutRankSched.Impl.AlgoAux
namespace CutRankSched.Impl
open CutRankSched
theorem rsort_perm (P : ℕ) (s : List SR) : (rsort P s).Perm s := by
  induction P generalizing s with
  | zero => simp [rsort]
  | succ j ih =>
    simp only [rsort]
    refine (ih _).trans ?_
    unfold rpass
    refine List.perm_append_comm.trans ?_
    have := List.filter_append_perm (fun x => keyBit j x) s
    simpa using this
theorem rsort_dedup_spec (s : List SR) (P : ℕ) (hP : keyLen s ≤ P) :
    (dedupAdj (rsort P s)).Nodup ∧ ∀ x, x ∈ dedupAdj (rsort P s) ↔ x ∈ s := by
  have hpw : (rsort P s).Pairwise (fun x y => AlgoAux.keyN P 0 x ≤ AlgoAux.keyN P 0 y) := by
    apply AlgoAux.rsort_pairwise P P le_rfl
    simp only [Nat.sub_self, AlgoAux.keyN]
    exact List.pairwise_of_forall (fun _ _ => le_rfl)
  have hperm := rsort_perm P s
  have hd : dedupAdj (rsort P s) = (rsort P s).dedup := by
    unfold dedupAdj
    apply AlgoAux.destutter_eq_dedup_of hpw
    intro x hx y hy h1 h2
    exact AlgoAux.eq_of_keyN s P hP x y (hperm.subset hx) (hperm.subset hy) (le_antisymm h1 h2)
  rw [hd]
  refine ⟨List.nodup_dedup _, fun x => ?_⟩
  rw [List.mem_dedup]
  exact hperm.mem_iff
theorem keyBit_eq_false_of_le (x : SR) (j : ℕ) (h : (ser x).length ≤ j) : keyBit j x = false := by
  unfold keyBit
  exact List.getD_eq_default _ _ h
def LayerOK (I : Instance) (L : ℕ) (k : ℕ) (l : List SR) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ ∃ st ∈ dpSet I L k, x = srOf st
theorem layerOK_zero {I : Instance} {L : ℕ} {d : Dat} (hd : RepD I L d) (hL : 1 ≤ L) :
    LayerOK I L 0 [initR d] := by
  refine ⟨List.nodup_singleton _, fun x => ?_⟩
  simp only [List.mem_singleton, dpSet, Set.mem_singleton_iff, exists_eq_left]
  rw [initR_eq hd]
theorem layerOK_succ {I : Instance} {L : ℕ} {d : Dat} (hd : RepD I L d) (hL : 1 ≤ L) (k : ℕ)
    (hk : k < I.n) (l : List SR) (hl : LayerOK I L k l) (s : List SR) (hs : s.Perm (l.flatMap (succR d k)))
    (l' : List SR) (hl' : l'.Nodup ∧ ∀ x, x ∈ l' ↔ x ∈ s) : LayerOK I L (k + 1) l' := by
  refine ⟨hl'.1, fun x => ?_⟩
  rw [hl'.2, hs.mem_iff, List.mem_flatMap, dpSet_succ_iff hd k hk]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨st, hst, rfl⟩ := (hl.2 y).1 hy
    exact ⟨st, hst, hxy⟩
  · rintro ⟨st, hst, hx⟩
    exact ⟨srOf st, (hl.2 _).2 ⟨st, hst, rfl⟩, hx⟩
theorem layerOK_length {I : Instance} {L : ℕ} (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) (l : List SR)
    (hl : LayerOK I L k l) : l.length ≤ Sb I L := by
  classical
  have hfin := dpSet_finite I L k
  have h1 : l.length = (l.toFinset : Set SR).ncard := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hl.1]
  have h2 : (l.toFinset : Set SR) ⊆ srOf '' dpSet I L k := by
    intro x hx
    simp only [Finset.mem_coe, List.mem_toFinset] at hx
    obtain ⟨st, hst, rfl⟩ := (hl.2 x).1 hx
    exact ⟨st, hst, rfl⟩
  rw [h1]
  calc (l.toFinset : Set SR).ncard ≤ (srOf '' dpSet I L k).ncard :=
        Set.ncard_le_ncard h2 (hfin.image _)
    _ ≤ (dpSet I L k).ncard := Set.ncard_image_le hfin
    _ ≤ Sb I L := ncard_dpSet_le_Sb I L hL k hk
theorem layerOK_len {I : Instance} {L : ℕ} (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) (l : List SR)
    (hl : LayerOK I L k l) (x : SR) (hx : x ∈ l) :
    Groundwork.len x ≤ 64 * (L + 1) * (I.n + 1) ^ 2 * 2 ^ cutRank I := by
  obtain ⟨st, hst, rfl⟩ := (hl.2 x).1 hx
  exact len_srOf_le hL k hk st hst
theorem succR_mem_layer {I : Instance} {L : ℕ} {d : Dat} (hd : RepD I L d) (k : ℕ) (hk : k < I.n)
    (l l' : List SR) (hl : LayerOK I L k l) (hl' : LayerOK I L (k + 1) l') (x : SR) (hx : x ∈ l)
    (y : SR) (hy : y ∈ succR d k x) : y ∈ l' := by
  obtain ⟨st, hst, rfl⟩ := (hl.2 x).1 hx
  exact (hl'.2 y).2 ((dpSet_succ_iff hd k hk y).2 ⟨st, hst, hy⟩)
theorem exists_pred {I : Instance} {L : ℕ} {d : Dat} (hd : RepD I L d) (k : ℕ) (hk : k < I.n)
    (l l' : List SR) (hl : LayerOK I L k l) (hl' : LayerOK I L (k + 1) l') (y : SR) (hy : y ∈ l') :
    ∃ x ∈ l, (stepsTo d k x y) ≠ [] := by
  obtain ⟨st, hst, hmem⟩ := (dpSet_succ_iff hd k hk y).1 ((hl'.2 y).1 hy)
  obtain ⟨t, hlegal, rfl⟩ := (mem_succR_srOf hd k hk st _).1 hmem
  refine ⟨srOf st, (hl.2 _).2 ⟨st, hst, rfl⟩, List.ne_nil_of_mem (a := t.val) ?_⟩
  rw [mem_stepsTo]
  refine ⟨?_, (legalR_srOf hd k hk st t).2 hlegal, nextR_srOf hd k hk st t⟩
  have hn : d.n = I.n := hd.1
  have hdL : d.L = L := hd.2.2.1
  have hLn : L ≤ I.n := hd.2.2.2.2.1
  have := t.isLt
  unfold Dat.Lc
  rw [hn, hdL]
  omega
theorem feasible_iff_layer {I : Instance} {L : ℕ} {d : Dat} (hd : RepD I L d) (hI : I.Valid)
    (hL : 1 ≤ L) (hn : L < I.n) (hm : ¬ I.m * L < I.n) (l : List SR) (hl : LayerOK I L I.n l) :
    l ≠ [] ↔ Feasible I L := by
  rw [← clause_a I L hI hL]
  unfold Algorithm1Accepts
  have h1 : ¬ I.n = 0 := by omega
  have h2 : ¬ I.n ≤ L := by omega
  simp only [h1, h2, hm, not_false_eq_true, true_and, false_or]
  rw [← List.length_pos_iff_ne_nil, List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨st, hst, -⟩ := (hl.2 x).1 hx
    exact ⟨st, hst⟩
  · rintro ⟨st, hst⟩
    exact ⟨srOf st, (hl.2 _).2 ⟨st, hst, rfl⟩⟩
end CutRankSched.Impl
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.VMAux
open Groundwork Groundwork.TM Turing CutRankSched.Impl.VM
theorem pw_mono (c a R : ℕ) (h : a ≤ R) : c * (a + 1) ^ c ≤ c * (R + 1) ^ c :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
theorem K_mono {K K' : ℕ} (R : ℕ) (h : K ≤ K') : K * (R + 1) ^ K ≤ K' * (R + 1) ^ K' :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (by omega) h)
theorem bnd (a c d : ℕ) : ∃ K, ∀ R : ℕ, a * (R + 1) + d * (3 * (R + 1)) ^ c ≤ K * (R + 1) ^ K := by
  refine ⟨a + d * 3 ^ c + c + 1, fun R => ?_⟩
  have h1 : 1 ≤ R + 1 := by omega
  have hK1 : (R + 1) ^ 1 ≤ (R + 1) ^ (a + d * 3 ^ c + c + 1) := Nat.pow_le_pow_right h1 (by omega)
  have hKc : (R + 1) ^ c ≤ (R + 1) ^ (a + d * 3 ^ c + c + 1) := Nat.pow_le_pow_right h1 (by omega)
  rw [pow_one] at hK1
  rw [mul_pow]
  have e1 : a * (R + 1) ≤ a * (R + 1) ^ (a + d * 3 ^ c + c + 1) := Nat.mul_le_mul_left _ hK1
  have e2 : d * (3 ^ c * (R + 1) ^ c) ≤ (d * 3 ^ c) * (R + 1) ^ (a + d * 3 ^ c + c + 1) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hKc
  nlinarith
theorem polyW {α β : Type} [Enc α] [Enc β] {f : α → β} (hf : PolyT f) :
    ∃ (P : Fr) (c : ℕ), (∀ (x : α) (M A B N : List Sym),
      P.Within (st (wd x ++ M) A B N) (c * (len x + 1) ^ c) (st (wd (f x) ++ M) A B N)) ∧
      ∀ x, len (f x) ≤ c * (len x + 1) ^ c := by
  obtain ⟨P, c, h1, h2⟩ := hf
  exact ⟨P, c, fun x M A B N => h1 x M A B N, h2⟩
variable {C W : Type} [Enc C] [Enc W]
theorem enc_eq (c : Cfg C W) (Mr Ar Br N : List Sym) :
    enc c Mr Ar Br N = st (wd c.ctx ++ (wds c.M ++ Mr)) (mwds c.A ++ Ar) (mwds c.B ++ Br) N := by
  simp [enc, List.append_assoc]
theorem wds_cons (w : W) (l : List W) : wds (w :: l) = wd w ++ wds l := by simp [wds]
theorem mwds_cons (w : W) (l : List W) : mwds (w :: l) = mirror (wd w) ++ mwds l := by simp [mwds]
theorem wd_pair (x : C) (w : W) : wd (x, w) = code (.cons (Enc.toV x) (Enc.toV w)) := rfl
theorem vm_len_pair (x : C) (w : W) : len (x, w) = len x + len w + 2 := by
  show (code (.cons (Enc.toV x) (Enc.toV w))).length = (code (Enc.toV x)).length + (code (Enc.toV w)).length + 2
  simp [code]; omega
theorem wd_bool' (b : Bool) : wd b = [Sym.bit b] := rfl
def q0 : TM2.Stmt (fun _ : Stk => Sym) Bool (Option Sym) :=
  .peek .main (fun _ s => s) (.branch (fun v => v == some (Sym.bit true))
    (.pop .main (fun _ _ => none) (.goto fun _ => true))
    (.pop .main (fun _ _ => none) (.goto fun _ => false)))
theorem q0_step (bv : Bool) (M A B N : List Sym) :
    TM2.stepAux q0 none (st (Sym.bit bv :: M) A B N) = ⟨some bv, none, st M A B N⟩ := by
  cases bv <;> simp [q0, TM2.stepAux, upd_main, st_main] <;> rfl
def q1 : TM2.Stmt (fun _ : Stk => Sym) Unit (Option Sym) :=
  .peek .main (fun _ s => s) (.branch (fun v => v == some (Sym.bit true))
    (.pop .main (fun _ _ => none) (.goto fun _ => ()))
    (.pop .main (fun _ _ => none) .halt))
theorem q1_true (M A B N : List Sym) :
    TM2.stepAux q1 none (st (Sym.bit true :: M) A B N) = ⟨some (), none, st M A B N⟩ := by
  simp [q1, TM2.stepAux, upd_main, st_main]
theorem q1_false (M A B N : List Sym) :
    TM2.stepAux q1 none (st (Sym.bit false :: M) A B N) = ⟨none, none, st M A B N⟩ := by
  simp [q1, TM2.stepAux, upd_main, st_main]; rfl
def Spec {α β : Type} [Enc α] [Enc β] (P : Fr) (f : α → β) (c : ℕ) : Prop :=
  ∀ (x : α) (M A B N : List Sym),
    P.Within (st (wd x ++ M) A B N) (c * (len x + 1) ^ c) (st (wd (f x) ++ M) A B N)
def popFr (X : Slot) (Pg : Fr) : Fr :=
  match X with
  | .M => consF.seq Pg
  | .A => (((mv .a .main).seq swapF).seq consF).seq Pg
  | .B => (((mv .b .main).seq swapF).seq consF).seq Pg
theorem pop_within (X : Slot) {g : C × W → C} {Pg : Fr} {cg : ℕ} (hPg : Spec Pg g cg)
    (c : Cfg C W) (w : W) (rest : List W) (hc : c.get X = w :: rest) (Mr Ar Br N : List Sym) :
    (popFr X Pg).Within (enc c Mr Ar Br N) (6 * (len c.ctx + len w) + 12 + cg * (len (c.ctx, w) + 1) ^ cg)
      (enc { c.set X rest with ctx := g (c.ctx, w) } Mr Ar Br N) := by
  obtain ⟨ctx, A, B, M⟩ := c
  cases X <;> simp only [Cfg.get] at hc <;> subst hc <;> simp only [Cfg.set, enc_eq, wds_cons, mwds_cons, List.append_assoc]
  · have h := ((((fromA_within (Enc.toV w) (wd ctx ++ (wds M ++ Mr)) (mwds rest ++ Ar) (mwds B ++ Br) N).seq
      (swapF_within (Enc.toV w) (Enc.toV ctx) (wds M ++ Mr) (mwds rest ++ Ar) (mwds B ++ Br) N)).seq
      (consF_within (Enc.toV ctx) (Enc.toV w) (wds M ++ Mr) (mwds rest ++ Ar) (mwds B ++ Br) N)).seq
      (hPg (ctx, w) (wds M ++ Mr) (mwds rest ++ Ar) (mwds B ++ Br) N))
    refine h.mono ?_
    simp only [len, wd] at *; omega
  · have h := ((((fromB_within (Enc.toV w) (wd ctx ++ (wds M ++ Mr)) (mwds A ++ Ar) (mwds rest ++ Br) N).seq
      (swapF_within (Enc.toV w) (Enc.toV ctx) (wds M ++ Mr) (mwds A ++ Ar) (mwds rest ++ Br) N)).seq
      (consF_within (Enc.toV ctx) (Enc.toV w) (wds M ++ Mr) (mwds A ++ Ar) (mwds rest ++ Br) N)).seq
      (hPg (ctx, w) (wds M ++ Mr) (mwds A ++ Ar) (mwds rest ++ Br) N))
    refine h.mono ?_
    simp only [len, wd] at *; omega
  · have h := (consF_within (Enc.toV ctx) (Enc.toV w) (wds rest ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N).seq
      (hPg (ctx, w) (wds rest ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N)
    refine h.mono ?_
    simp only [len, wd] at *; omega
def pushFr (X : Slot) (Ph : Fr) : Fr :=
  match X with
  | .M => Ph.seq unconsF
  | .A => ((Ph.seq unconsF).seq swapF).seq (mv .main .a)
  | .B => ((Ph.seq unconsF).seq swapF).seq (mv .main .b)
theorem push_within (X : Slot) {h : C → C × W} {Ph : Fr} {ch : ℕ} (hPh : Spec Ph h ch)
    (hlen : ∀ x, len (h x) ≤ ch * (len x + 1) ^ ch) (c : Cfg C W) (Mr Ar Br N : List Sym) :
    (pushFr X Ph).Within (enc c Mr Ar Br N) (6 * (ch * (len c.ctx + 1) ^ ch) + 11)
      (enc { c.set X ((h c.ctx).2 :: c.get X) with ctx := (h c.ctx).1 } Mr Ar Br N) := by
  obtain ⟨ctx, A, B, M⟩ := c
  have hl := hlen ctx
  have hl2 : len (h ctx) = len (h ctx).1 + len (h ctx).2 + 2 := vm_len_pair _ _
  cases X <;> simp only [Cfg.get, Cfg.set, enc_eq, wds_cons, mwds_cons, List.append_assoc]
  · have h0 := (((hPh ctx (wds M ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N).seq
      (unconsF_within (Enc.toV (h ctx).1) (Enc.toV (h ctx).2) (wds M ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N)).seq
      (swapF_within (Enc.toV (h ctx).1) (Enc.toV (h ctx).2) (wds M ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N)).seq
      (toA_within (Enc.toV (h ctx).2) (wd (h ctx).1 ++ (wds M ++ Mr)) (mwds A ++ Ar) (mwds B ++ Br) N)
    refine h0.mono ?_
    simp only [len, wd] at *; omega
  · have h0 := (((hPh ctx (wds M ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N).seq
      (unconsF_within (Enc.toV (h ctx).1) (Enc.toV (h ctx).2) (wds M ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N)).seq
      (swapF_within (Enc.toV (h ctx).1) (Enc.toV (h ctx).2) (wds M ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N)).seq
      (toB_within (Enc.toV (h ctx).2) (wd (h ctx).1 ++ (wds M ++ Mr)) (mwds A ++ Ar) (mwds B ++ Br) N)
    refine h0.mono ?_
    simp only [len, wd] at *; omega
  · have h0 := (hPh ctx (wds M ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N).seq
      (unconsF_within (Enc.toV (h ctx).1) (Enc.toV (h ctx).2) (wds M ++ Mr) (mwds A ++ Ar) (mwds B ++ Br) N)
    refine h0.mono ?_
    simp only [len, wd] at *; omega
def preFr (Pb : Fr) : Fr := dupF.seq Pb
theorem pre_within {b : C → Bool} {Pb : Fr} {cb : ℕ} (hPb : Spec Pb b cb) (x : C) (M A B N : List Sym) :
    (preFr Pb).Within (st (wd x ++ M) A B N) (3 * len x + 3 + cb * (len x + 1) ^ cb)
      (st (Sym.bit (b x) :: (wd x ++ M)) A B N) :=
  (dupF_within (Enc.toV x) M A B N).seq (hPb x (wd x ++ M) A B N)
theorem loop_pos {R : ℕ} {b : C → Bool} {hb : PolyT b} {body : Prog C W} {c c' : Cfg C W} {n : ℕ}
    (h : Exec R (.loop b hb body) c n c') : 1 ≤ n ∧ len c.ctx ≤ R := by
  cases h with
  | loopF hR _ => exact ⟨le_rfl, hR⟩
  | loopT hR _ _ _ => exact ⟨by omega, hR⟩
theorem loop_part {b : C → Bool} {hb : PolyT b} {body : Prog C W} {Pb Pbody : Fr} {cb Kb K0 : ℕ}
    (hPb : Spec Pb b cb)
    (hK0 : ∀ (R : ℕ) (x : C), len x ≤ R → 3 * len x + 3 + cb * (len x + 1) ^ cb + 1 ≤ K0 * (R + 1) ^ K0)
    (hbody : ∀ (R n : ℕ) (c c' : Cfg C W), Exec R body c n c' → ∀ Mr Ar Br N : List Sym,
       Pbody.Within (enc c Mr Ar Br N) (n * (Kb * (R + 1) ^ Kb)) (enc c' Mr Ar Br N))
    (R n : ℕ) (c c' : Cfg C W) (hE : Exec R (.loop b hb body) c n c') (Mr Ar Br N : List Sym) :
    (Frag.loop q1 (Pbody.seq (preFr Pb))).Within
      (st (Sym.bit (b c.ctx) :: (wd c.ctx ++ (wds c.M ++ Mr))) (mwds c.A ++ Ar) (mwds c.B ++ Br) N)
      (n * (Kb * (R + 1) ^ Kb + K0 * (R + 1) ^ K0)) (enc c' Mr Ar Br N) := by
  generalize hp : Prog.loop b hb body = p at hE
  induction hE with
  | loopF hR hf =>
    cases hp
    rw [hf, enc_eq]
    have h1 := hK0 R _ hR
    exact (Frag.Within.of_runs (Frag.loop_runs_exit (q1_false _ _ _ _))).mono (by rw [Nat.one_mul]; omega)
  | @loopT b' hb' body' c₀ c₁ c₂ n₁ m₁ hR ht hB hL _ ihL =>
    cases hp
    have hR' := (loop_pos hL).2
    obtain ⟨k1, hk1, r1⟩ := hbody R n₁ c₀ c₁ hB Mr Ar Br N
    obtain ⟨k2, hk2, r2⟩ := pre_within hPb c₁.ctx (wds c₁.M ++ Mr) (mwds c₁.A ++ Ar) (mwds c₁.B ++ Br) N
    obtain ⟨k3, hk3, r3⟩ := ihL rfl
    simp only [enc_eq] at r1
    rw [ht]
    have r := Frag.loop_runs_iter (q1_true _ _ _ _) (Frag.seq_runs r1 r2) r3
    refine ⟨_, ?_, r⟩
    have h1 := hK0 R _ hR'
    have e : (n₁ + 1 + m₁) * (Kb * (R + 1) ^ Kb + K0 * (R + 1) ^ K0) =
      n₁ * (Kb * (R + 1) ^ Kb) + (n₁ * (K0 * (R + 1) ^ K0) + (Kb * (R + 1) ^ Kb + K0 * (R + 1) ^ K0)) +
        m₁ * (Kb * (R + 1) ^ Kb + K0 * (R + 1) ^ K0) := by ring
    rw [e]
    have : 0 ≤ n₁ * (K0 * (R + 1) ^ K0) := Nat.zero_le _
    omega
  | _ => cases hp
theorem pre_cost {cb K0 : ℕ} (hK0 : ∀ R : ℕ, 4 * (R + 1) + cb * (3 * (R + 1)) ^ cb ≤ K0 * (R + 1) ^ K0)
    (R : ℕ) (x : C) (hx : len x ≤ R) : 3 * len x + 3 + cb * (len x + 1) ^ cb + 1 ≤ K0 * (R + 1) ^ K0 := by
  have h := hK0 R
  have e : cb * (len x + 1) ^ cb ≤ cb * (3 * (R + 1)) ^ cb :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  omega
theorem pop_cost {cg K R a b : ℕ} (hK : ∀ R : ℕ, 12 * (R + 1) + cg * (3 * (R + 1)) ^ cg ≤ K * (R + 1) ^ K)
    (ha : a ≤ R) (hb : b ≤ R) :
    6 * (a + b) + 12 + cg * (a + b + 2 + 1) ^ cg ≤ 1 * (K * (R + 1) ^ K) := by
  have h := hK R
  have e : cg * (a + b + 2 + 1) ^ cg ≤ cg * (3 * (R + 1)) ^ cg :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  omega
theorem push_cost {ch K R a : ℕ} (hK : ∀ R : ℕ, 11 * (R + 1) + (6 * ch) * (3 * (R + 1)) ^ ch ≤ K * (R + 1) ^ K)
    (ha : a ≤ R) : 6 * (ch * (a + 1) ^ ch) + 11 ≤ 1 * (K * (R + 1) ^ K) := by
  have h := hK R
  have e : ch * (a + 1) ^ ch ≤ ch * (3 * (R + 1)) ^ ch :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have e2 : (6 * ch) * (3 * (R + 1)) ^ ch = 6 * (ch * (3 * (R + 1)) ^ ch) := by ring
  omega
end CutRankSched.Impl.VMAux
namespace CutRankSched.Impl.VM
open Groundwork Groundwork.TM Turing CutRankSched.Impl.VMAux
theorem compile_exists {C W : Type} [Enc C] [Enc W] (p : Prog C W) :
    ∃ (P : Fr) (K : ℕ), ∀ (R n : ℕ) (c c' : Cfg C W), Exec R p c n c' →
      ∀ Mr Ar Br N : List Sym, P.Within (enc c Mr Ar Br N) (n * (K * (R + 1) ^ K)) (enc c' Mr Ar Br N) := by
  induction p with
  | upd f hf =>
    obtain ⟨P, cf, hP, _⟩ := polyW hf
    refine ⟨P, cf, ?_⟩
    intro R n c c' hE Mr Ar Br N
    cases hE with
    | upd hR =>
      simp only [enc_eq]
      exact (hP c.ctx _ _ _ _).mono (by rw [Nat.one_mul]; exact pw_mono _ _ _ hR)
  | pop X g hg =>
    obtain ⟨Pg, cg, hP, _⟩ := polyW hg
    obtain ⟨K, hK⟩ := bnd 12 cg cg
    refine ⟨popFr X Pg, K, ?_⟩
    intro R n c c' hE Mr Ar Br N
    cases hE with
    | pop hc hR hw =>
      refine (pop_within X hP c _ _ hc Mr Ar Br N).mono ?_
      rw [vm_len_pair]
      exact pop_cost hK hR hw
  | push X h hh =>
    obtain ⟨Ph, ch, hP, hlen⟩ := polyW hh
    obtain ⟨K, hK⟩ := bnd 11 ch (6 * ch)
    refine ⟨pushFr X Ph, K, ?_⟩
    intro R n c c' hE Mr Ar Br N
    cases hE with
    | push hR =>
      exact (push_within X hP hlen c Mr Ar Br N).mono (push_cost hK hR)
  | seq p q ihp ihq =>
    obtain ⟨P1, K1, h1⟩ := ihp
    obtain ⟨P2, K2, h2⟩ := ihq
    refine ⟨P1.seq P2, max K1 K2, ?_⟩
    intro R n c c' hE Mr Ar Br N
    cases hE with
    | seq hp hq =>
      refine ((h1 _ _ _ _ hp Mr Ar Br N).seq (h2 _ _ _ _ hq Mr Ar Br N)).mono ?_
      have a1 := K_mono R (le_max_left K1 K2)
      have a2 := K_mono R (le_max_right K1 K2)
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
  | ite b hb p q ihp ihq =>
    obtain ⟨P1, K1, h1⟩ := ihp
    obtain ⟨P2, K2, h2⟩ := ihq
    obtain ⟨Pb, cb, hPb, _⟩ := polyW hb
    obtain ⟨K0, hK0⟩ := bnd 4 cb cb
    refine ⟨(preFr Pb).seq (Frag.branch q0 P1 P2), max (max K1 K2) K0, ?_⟩
    intro R n c c' hE Mr Ar Br N
    have m1 := K_mono R (le_trans (le_max_left K1 K2) (le_max_left (max K1 K2) K0))
    have m2 := K_mono R (le_trans (le_max_right K1 K2) (le_max_left (max K1 K2) K0))
    have m0 := K_mono R (le_max_right (max K1 K2) K0)
    cases hE with
    | iteT hR ht hp =>
      obtain ⟨k1, hk1, r1⟩ := pre_within hPb c.ctx (wds c.M ++ Mr) (mwds c.A ++ Ar) (mwds c.B ++ Br) N
      obtain ⟨k2, hk2, r2⟩ := h1 _ _ _ _ hp Mr Ar Br N
      rw [ht] at r1
      simp only [enc_eq] at r2 ⊢
      refine ⟨_, ?_, Frag.seq_runs r1 (Frag.branch_runs_true (q0_step true _ _ _ _) r2)⟩
      have hc := pre_cost hK0 R c.ctx hR
      have := hk2.trans (Nat.mul_le_mul_left _ m1)
      rw [add_mul, one_mul]
      omega
    | iteF hR hf hq =>
      obtain ⟨k1, hk1, r1⟩ := pre_within hPb c.ctx (wds c.M ++ Mr) (mwds c.A ++ Ar) (mwds c.B ++ Br) N
      obtain ⟨k2, hk2, r2⟩ := h2 _ _ _ _ hq Mr Ar Br N
      rw [hf] at r1
      simp only [enc_eq] at r2 ⊢
      refine ⟨_, ?_, Frag.seq_runs r1 (Frag.branch_runs_false (q0_step false _ _ _ _) r2)⟩
      have hc := pre_cost hK0 R c.ctx hR
      have := hk2.trans (Nat.mul_le_mul_left _ m2)
      rw [add_mul, one_mul]
      omega
  | loop b hb body ih =>
    obtain ⟨Pbody, Kb, hbody⟩ := ih
    obtain ⟨Pb, cb, hPb, _⟩ := polyW hb
    obtain ⟨K0, hK0⟩ := bnd 4 cb cb
    refine ⟨(preFr Pb).seq (Frag.loop q1 (Pbody.seq (preFr Pb))), 3 * max Kb K0, ?_⟩
    intro R n c c' hE Mr Ar Br N
    obtain ⟨hn, hR⟩ := loop_pos hE
    obtain ⟨k1, hk1, r1⟩ := pre_within hPb c.ctx (wds c.M ++ Mr) (mwds c.A ++ Ar) (mwds c.B ++ Br) N
    obtain ⟨k2, hk2, r2⟩ := loop_part hPb (pre_cost hK0) hbody R n c c' hE Mr Ar Br N
    rw [enc_eq c]
    refine ⟨_, ?_, Frag.seq_runs r1 r2⟩
    have hc := pre_cost hK0 R c.ctx hR
    have mb := K_mono R (le_max_left Kb K0)
    have m0 := K_mono R (le_max_right Kb K0)
    set M := max Kb K0
    have m3 : 3 * (M * (R + 1) ^ M) ≤ 3 * M * (R + 1) ^ (3 * M) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    have e1 : n * (Kb * (R + 1) ^ Kb + K0 * (R + 1) ^ K0) ≤ n * (2 * (M * (R + 1) ^ M)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : n * (3 * (M * (R + 1) ^ M)) ≤ n * (3 * M * (R + 1) ^ (3 * M)) := Nat.mul_le_mul_left _ m3
    have e3 : M * (R + 1) ^ M ≤ n * (M * (R + 1) ^ M) := Nat.le_mul_of_pos_left _ hn
    have e4 : n * (2 * (M * (R + 1) ^ M)) = 2 * (n * (M * (R + 1) ^ M)) := by ring
    have e5 : n * (3 * (M * (R + 1) ^ M)) = 3 * (n * (M * (R + 1) ^ M)) := by ring
    omega
end CutRankSched.Impl.VM
end


