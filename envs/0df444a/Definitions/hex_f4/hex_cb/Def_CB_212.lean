-- Prove2me | Definitions.hex_f4.hex_cb.Def_CB_212
-- name    : CB_212
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:03:07.113289+00:00
-- url     : https://prove2.me/theorems/f4cb0e82-a37e-5d1d-b449-beee23b6aa07
-- title:
--   Coordinating Boundaries library, part 212
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.GLOB.PolyG3`, `Solutions.GLOB.PolyG4`, `Solutions.GLOB.PolyG5`, `Solutions.GLOB.PolyG6`, `Solutions.GLOB.PolyG7`, `Solutions.GLOB.Main`, `Stub:CoordBoundaries.Throughput.M2.exists_glob` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_211`, `Definitions.Def_CB_23`, `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_04.hex_b0.Def_CB_211
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_01.hex_3d.Def_CB_23
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_ab.hex_19.Def_CB_60

section
open Classical Turing Turing.MultiTapeTM
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP size_add)
theorem getD_mem_or' {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  by_cases h : i < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
  · right; rw [List.getD_eq_default _ _ (by omega)]
theorem len_st (s : St) : (encSt7 s).length = 2 * Nat.size s.1 + 2 * Nat.size s.2.1 + 2 * Nat.size s.2.2.1 +
    2 * Nat.size s.2.2.2.1 + 2 * Nat.size s.2.2.2.2.1 + 2 * (encList encNat s.2.2.2.2.2.1).length +
    Nat.size s.2.2.2.2.2.2 + 6 := by
  obtain ⟨a, b, c, e, f, l, g⟩ := s
  simp only [length_encPair, len_encNat]
  ring
theorem len_ia (e : IArc) : (encIA e).length = 2 * Nat.size e.1 + 2 * Nat.size e.2.1 +
    2 * (encOption encNat e.2.2.1).length + Nat.size e.2.2.2 + 3 := by
  obtain ⟨a, b, c, f⟩ := e
  simp only [length_encPair, len_encNat]
  ring
theorem len_toList (o : Option ℕ) : (encList encNat o.toList).length ≤ 2 * (encOption encNat o).length := by
  rcases o with _ | v
  · simp [show encList encNat ([] : List ℕ) = [] from rfl]
  · rw [Option.toList_some, encList_cons, encOption_some, List.length_append, length_frame,
      show (encList encNat ([] : List ℕ)) = [] from rfl, len_encNat]
    simp [Nat.size_eq_bits_len]
theorem dagI_size (pre : Pre) (B si : ℕ) : (encDag (dagI pre B si)).length ≤ (encPre pre).length := by
  unfold dagI
  have h0 : (encIdags pre.2.2.2).length ≤ (encPre pre).length := by
    have h1 : (encPair encNat (encPair (encList encBool) encIdags) pre.2).length ≤ (encPre pre).length :=
      enc_le_pair_right encNat (encPair encNat (encPair (encList encBool) encIdags)) pre
    have h2 : (encPair (encList encBool) encIdags pre.2.2).length ≤
        (encPair encNat (encPair (encList encBool) encIdags) pre.2).length :=
      enc_le_pair_right encNat (encPair (encList encBool) encIdags) pre.2
    have h3 : (encIdags pre.2.2.2).length ≤ (encPair (encList encBool) encIdags pre.2.2).length :=
      enc_le_pair_right (encList encBool) encIdags pre.2.2
    omega
  rcases getD_mem_or' pre.2.2.2 B [] with hb | hb
  · have h4 : (encList (encPair encBool encDag) (pre.2.2.2.getD B [])).length ≤ (encIdags pre.2.2.2).length :=
      elem_le (encList (encPair encBool encDag)) pre.2.2.2 _ hb
    rcases getD_mem_or' (pre.2.2.2.getD B []) si (false, []) with hs | hs
    · have h5 : (encPair encBool encDag ((pre.2.2.2.getD B []).getD si (false, []))).length ≤
          (encList (encPair encBool encDag) (pre.2.2.2.getD B [])).length := elem_le (encPair encBool encDag) _ _ hs
      have h6 : (encDag ((pre.2.2.2.getD B []).getD si (false, [])).2).length ≤
          (encPair encBool encDag ((pre.2.2.2.getD B []).getD si (false, []))).length :=
        enc_le_pair_right encBool encDag ((pre.2.2.2.getD B []).getD si (false, []))
      omega
    · rw [hs]; simp [show encList encIA ([] : List IArc) = [] from rfl]
  · rw [hb]; simp [show encList encIA ([] : List IArc) = [] from rfl]
theorem arc_size (G : List IArc) (p : IArc → Bool) (i : ℕ) :
    (encIA ((G.filter p).getD i dArc)).length ≤ (encDag G).length + 10 := by
  rcases getD_mem_or' (G.filter p) i dArc with h | h
  · have : (encIA ((G.filter p).getD i dArc)).length ≤ (encDag G).length := elem_le encIA G _ (List.mem_filter.1 h).1
    omega
  · rw [h]; simp [dArc]
theorem cand_size (l : List Cand) (i : ℕ) :
    (encCand (l.getD i (0, 0, 0, 0, 0))).length ≤ (encList encCand l).length + 10 := by
  rcases getD_mem_or' l i (0, 0, 0, 0, 0) with h | h
  · have := elem_le encCand l _ h
    omega
  · rw [h]; simp
theorem settleB_len (pre : Pre) (j : ℕ) (s : St) :
    (encSt7 (settleB pre j s)).length ≤ (encSt7 s).length + 4 * Nat.size j + 8 := by
  unfold settleB
  split_ifs with h1 h2 h3
  · simp only [mkS, len_st, encList_append', encList_cons, List.length_append, length_frame, len_encNat,
      show (encList encNat ([] : List ℕ)) = [] from rfl, List.length_nil, h1]
    have : Nat.size 2 = 2 := by decide
    have h0 : Nat.size 0 = 0 := by decide
    have h1' : Nat.size 1 = 1 := by decide
    omega
  · simp only [mkS, len_st, h1]
    have : Nat.size 4 = 3 := by decide
    have h1' : Nat.size 1 = 1 := by decide
    omega
  · omega
  · omega
theorem settleF_len (pre : Pre) (s : St) :
    (encSt7 (settleF pre s)).length ≤ (encSt7 s).length + 4 := by
  unfold settleF
  split_ifs with h1
  · simp only [mkS, len_st, h1.1]
    have : Nat.size 3 = 2 := by decide
    have h2 : Nat.size 2 = 2 := by decide
    omega
  · omega
theorem settle_len (pre : Pre) (j : ℕ) (s : St) :
    (encSt7 (settle pre j s)).length ≤ (encSt7 s).length + 4 * Nat.size j + 12 := by
  unfold settle
  have := settleF_len pre (settleB pre j s)
  have := settleB_len pre j s
  omega
def grS (pre : Pre) (j : ℕ) : ℕ := 2 * (encList encCand (candsI pre j)).length + 8 * (encPre pre).length +
  8 * Nat.size j + 120
theorem stepS_len (pre : Pre) (j : ℕ) (s : St) (i : ℕ) :
    (encSt7 (stepS pre j s i)).length ≤ (encSt7 s).length + grS pre j := by
  unfold grS
  have hD := dagI_size pre s.2.1 s.2.2.1
  unfold stepS
  split_ifs with h0 hi h1 h2
  · simp only [mkS, len_st, show encList encNat ([] : List ℕ) = [] from rfl, List.length_nil]
    have : Nat.size 4 = 3 := by decide
    have h0' : Nat.size 0 = 0 := by decide
    omega
  · simp only []
    set c := (candsI pre j).getD (i - 1) (0, 0, 0, 0, 0)
    have hc : (encCand c).length ≤ (encList encCand (candsI pre j)).length + 10 := cand_size (candsI pre j) (i - 1)
    have hst := settle_len pre j (mkS 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 [] 0)
    have hlc : (encCand c).length = 2 * Nat.size c.1 + 2 * Nat.size c.2.1 + 2 * Nat.size c.2.2.1 +
        2 * Nat.size c.2.2.2.1 + Nat.size c.2.2.2.2 + 4 := by
      obtain ⟨a, b, e, f, g⟩ := c
      simp only [length_encPair, len_encNat]; ring
    have hm := len_st (mkS 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 [] 0)
    dsimp only [mkS] at hm hst ⊢
    simp only [show encList encNat ([] : List ℕ) = [] from rfl, List.length_nil] at hm
    have : Nat.size 1 = 1 := by decide
    have h0' : Nat.size 0 = 0 := by decide
    omega
  · simp only []
    set e := (inI (dagI pre s.2.1 s.2.2.1) s.2.2.2.1).getD i dArc
    have he : (encIA e).length ≤ (encDag (dagI pre s.2.1 s.2.2.1)).length + 10 :=
      arc_size (dagI pre s.2.1 s.2.2.1) (fun a => a.2.1 == s.2.2.2.1) i
    have hle := len_ia e
    have hlt := len_toList e.2.2.1
    have hst := settle_len pre j
      (mkS 1 s.2.1 s.2.2.1 e.1 s.2.2.2.2.1 (e.2.2.1.toList ++ s.2.2.2.2.2.1) (s.2.2.2.2.2.2 + 1))
    have hct := size_add s.2.2.2.2.2.2 1
    have : Nat.size 1 = 1 := by decide
    have hm := len_st (mkS 1 s.2.1 s.2.2.1 e.1 s.2.2.2.2.1 (e.2.2.1.toList ++ s.2.2.2.2.2.1) (s.2.2.2.2.2.2 + 1))
    dsimp only [mkS] at hm hst ⊢
    rw [encList_append'] at hm
    have hs := len_st s
    rw [h1] at hs
    omega
  · simp only []
    set e := (outI (dagI pre s.2.1 s.2.2.1) s.2.2.2.1).getD i dArc
    have he : (encIA e).length ≤ (encDag (dagI pre s.2.1 s.2.2.1)).length + 10 :=
      arc_size (dagI pre s.2.1 s.2.2.1) (fun a => a.1 == s.2.2.2.1) i
    have hle := len_ia e
    have hlt := len_toList e.2.2.1
    have hst := settle_len pre j
      (mkS 2 s.2.1 s.2.2.1 e.2.1 s.2.2.2.2.1 (s.2.2.2.2.2.1 ++ e.2.2.1.toList) (s.2.2.2.2.2.2 + 1))
    have hct := size_add s.2.2.2.2.2.2 1
    have : Nat.size 1 = 1 := by decide
    have : Nat.size 2 = 2 := by decide
    have hm := len_st (mkS 2 s.2.1 s.2.2.1 e.2.1 s.2.2.2.2.1 (s.2.2.2.2.2.1 ++ e.2.2.1.toList) (s.2.2.2.2.2.2 + 1))
    dsimp only [mkS] at hm hst ⊢
    rw [encList_append'] at hm
    have hs := len_st s
    rw [h2] at hs
    omega
  · omega
end CoordBoundaries.Throughput.GLOB
end

section
open Classical Turing Turing.MultiTapeTM
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP size_add)
abbrev encFX : (Pre × ℕ) × List ℕ ↪ List Bool := encPair encPJ (encList encNat)
theorem foldJ_poly : ComputableInPolyTime (fun x : (Pre × ℕ) × List ℕ => foldJ x.1.1 x.1.2 x.2) encFX encSt7 := by
  unfold foldJ
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (list := fun x : (Pre × ℕ) × List ℕ => x.2) (init := fun _ => s0)
    (step := fun x st i => stepS x.1.1 x.1.2 st i)
    (by fun_prop) ⟨by fun_prop, ?_, inferInstance, inferInstance⟩
    (growth := fun x => grS x.1.1 x.1.2) ⟨?_, ?_⟩
  · exact stepS' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · have hc : PolyBounded (fun x : (Pre × ℕ) × List ℕ => (encFX x).length)
        (fun x => (encList encCand (candsI x.1.1 x.1.2)).length) :=
      (candsI' (encIn := encFX) (pre := fun x => x.1.1) (j := fun x => x.1.2) (by fun_prop)
        (by fun_prop)).polyBounded_length
    have hb : PolyBounded (fun x : (Pre × ℕ) × List ℕ => (encFX x).length)
        (fun x => 2 * (encList encCand (candsI x.1.1 x.1.2)).length + 16 * (encFX x).length + 120) :=
      (((PolyBounded.const 2).mul hc).add ((PolyBounded.const 16).mul PolyBounded.self)).add
        (PolyBounded.const 120)
    refine hb.mono fun x => ?_
    unfold grS
    have h1 : (encPre x.1.1).length ≤ (encFX x).length := by
      have a1 : (encPre x.1.1).length ≤ (encPJ x.1).length := enc_le_pair_left encPre encNat x.1
      have a2 : (encPJ x.1).length ≤ (encFX x).length := enc_le_pair_left encPJ (encList encNat) x
      omega
    have h2 : Nat.size x.1.2 ≤ (encFX x).length := by
      have a1 : (encNat x.1.2).length ≤ (encPJ x.1).length := enc_le_pair_right encPre encNat x.1
      have a2 : (encPJ x.1).length ≤ (encFX x).length := enc_le_pair_left encPJ (encList encNat) x
      rw [len_encNat] at a1
      omega
    omega
  · intro x st i _; exact stepS_len _ _ _ _
@[fun_prop]
theorem foldJ' {γ : Type} {encIn : γ ↪ List Bool} {pre : γ → Pre} {j : γ → ℕ} {seg : γ → List ℕ}
    (hp : ComputableInPolyTime pre encIn encPre) (hj : ComputableInPolyTime j encIn encNat)
    (hs : ComputableInPolyTime seg encIn (encList encNat)) :
    ComputableInPolyTime (fun x => foldJ (pre x) (j x) (seg x)) encIn encSt7 := by
  have h := foldJ_poly.comp ((hp.prod hj).prod hs)
  exact h
@[fun_prop]
theorem Wj' {γ : Type} {encIn : γ ↪ List Bool} {pre : γ → Pre} {j : γ → ℕ} {seg : γ → List ℕ}
    (hp : ComputableInPolyTime pre encIn encPre) (hj : ComputableInPolyTime j encIn encNat)
    (hs : ComputableInPolyTime seg encIn (encList encNat)) :
    ComputableInPolyTime (fun x => Wj (pre x) (j x) (seg x)) encIn (encList encNat) := by
  unfold Wj
  exact wtsS' hp hj (foldJ' hp hj hs)
theorem dropB' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α} {n : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA)) (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => (l x).drop (n x)) encIn (encList encA) := by
  have heq : (fun x => (l x).drop (n x)) = fun x => (l x).drop (min (n x) (l x).length) := by
    funext x
    by_cases h : n x ≤ (l x).length
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]
  rw [heq]
  have hm : ComputableInPolyTime (fun x => min (n x) (l x).length) encIn encNat :=
    min_bin hn (lenB' hl)
  have hu : ComputableInPolyTime (fun x => min (n x) (l x).length) encIn encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hm (lenU' hl) (fun x => min_le_right _ _)
  exact .of_tidy (ComputableTidilyInPolyTime.listDropWithInput hl.tidy hu.tidy)
theorem takeB' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α} {n : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA)) (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => (l x).take (n x)) encIn (encList encA) := by
  have heq : (fun x => (l x).take (n x)) = fun x => (l x).take (min (n x) (l x).length) := by
    funext x
    by_cases h : n x ≤ (l x).length
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
  rw [heq]
  have hm : ComputableInPolyTime (fun x => min (n x) (l x).length) encIn encNat :=
    min_bin hn (lenB' hl)
  have hu : ComputableInPolyTime (fun x => min (n x) (l x).length) encIn encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hm (lenU' hl) (fun x => min_le_right _ _)
  exact .of_tidy (ComputableTidilyInPolyTime.listTakeWithInput hl.tidy hu.tidy)
def wtP (p : Pre × ℕ) (hist : List ℕ) : List ℕ := wtJ p.2 (Wj p.1) hist
theorem wtP_poly : ComputableInPolyTime (fun x : (Pre × ℕ) × List ℕ => wtP x.1 x.2) encFX (encList encNat) := by
  unfold wtP wtJ
  have hl : ComputableInPolyTime (fun x : (Pre × ℕ) × List ℕ => x.2) encFX (encList encNat) := by fun_prop
  have hlen := lenB' hl
  have hq : ComputableInPolyTime (fun x : (Pre × ℕ) × List ℕ => x.2.length / x.1.2) encFX encNat := by
    fun_prop
  have hm : ComputableInPolyTime (fun x : (Pre × ℕ) × List ℕ => x.2.length / x.1.2 * x.1.2) encFX encNat := by
    fun_prop
  exact Wj' (by fun_prop) hq (dropB' hl hm)
end CoordBoundaries.Throughput.GLOB
end

section
open Classical Turing Turing.MultiTapeTM
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP size_add)
theorem len_encList' {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map (fun a => 2 * (e a).length + 1)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.length_append, length_frame, ih]
theorem sum_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) (f : α → ℕ)
    (hf : ∀ a ∈ l, f a ≤ (e a).length) : (l.map f).sum ≤ (encList e l).length := by
  rw [len_encList']
  apply List.sum_le_sum; intro a ha; have := hf a ha; omega
theorem length_le_encList' {α : Type} (e : α ↪ List Bool) (l : List α) : l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [encList_cons]; simp only [List.length_append, length_frame, List.length_cons]; omega
def totP (pre : Pre) : ℕ := (pre.2.2.2.map fun bl => (bl.map fun st => st.2.length).sum).sum
theorem idags_le (pre : Pre) : (encIdags pre.2.2.2).length ≤ (encPre pre).length := by
  have h1 : (encPair encNat (encPair (encList encBool) encIdags) pre.2).length ≤ (encPre pre).length :=
    enc_le_pair_right encNat (encPair encNat (encPair (encList encBool) encIdags)) pre
  have h2 : (encPair (encList encBool) encIdags pre.2.2).length ≤
      (encPair encNat (encPair (encList encBool) encIdags) pre.2).length :=
    enc_le_pair_right encNat (encPair (encList encBool) encIdags) pre.2
  have h3 : (encIdags pre.2.2.2).length ≤ (encPair (encList encBool) encIdags pre.2.2).length :=
    enc_le_pair_right (encList encBool) encIdags pre.2.2
  omega
theorem totP_le (pre : Pre) : totP pre ≤ (encPre pre).length := by
  refine le_trans ?_ (idags_le pre)
  unfold totP
  apply sum_le_encList
  intro bl _
  apply sum_le_encList
  intro st _
  have h1 : st.2.length ≤ (encDag st.2).length := length_le_encList' encIA st.2
  have h2 : (encDag st.2).length ≤ (encPair encBool encDag st).length := enc_le_pair_right encBool encDag st
  omega
theorem candsI_tot (pre : Pre) (j : ℕ) : (candsI pre j).length ≤ totP pre := by
  unfold candsI
  split_ifs
  · rw [List.length_flatMap]
    calc _ ≤ ((List.range pre.2.2.2.length).map fun B =>
          ((List.range (pre.2.2.2.getD B []).length).map fun si =>
            ((pre.2.2.2.getD B []).getD si (false, [])).2.length).sum).sum := by
          apply List.sum_le_sum; intro B _
          rw [List.length_flatMap]
          apply List.sum_le_sum; intro si _
          split_ifs
          · rw [List.length_map]; exact List.length_filter_le _ _
          · simp
      _ = totP pre := by
          unfold totP
          rw [← range_getD_sumN pre.2.2.2 [] (fun bl => (bl.map fun st => st.2.length).sum)]
          apply congrArg List.sum; apply List.map_congr_left; intro B _
          exact range_getD_sumN (pre.2.2.2.getD B []) (false, []) (fun st => st.2.length)
  · simp
theorem dagI_len (pre : Pre) (B si : ℕ) : (dagI pre B si).length ≤ (encPre pre).length :=
  le_trans (length_le_encList' encIA _) (dagI_size pre B si)
theorem wtsS_lenP (pre : Pre) (j : ℕ) (s : St) : (wtsS pre j s).length ≤ (encPre pre).length + 2 := by
  unfold wtsS
  split_ifs
  · apply nz_len _ _ _ (by omega)
    unfold w0; simp only [List.length_cons, List.length_map]
    have := candsI_tot pre j; have := totP_le pre; omega
  · apply nz_len _ _ _ (by omega)
    unfold wsI inI; rw [List.length_map]
    have := List.length_filter_le (fun a : IArc => a.2.1 == s.2.2.2.1) (dagI pre s.2.1 s.2.2.1)
    have := dagI_len pre s.2.1 s.2.2.1; omega
  · apply nz_len _ _ _ (by omega)
    unfold wsI outI; rw [List.length_map]
    have := List.length_filter_le (fun a : IArc => a.1 == s.2.2.2.1) (dagI pre s.2.1 s.2.2.1)
    have := dagI_len pre s.2.1 s.2.2.1; omega
  · simp
theorem wtP_len (p : Pre × ℕ) (hist : List ℕ) : (wtP p hist).length ≤ (encPre p.1).length + 2 := by
  unfold wtP wtJ Wj; exact wtsS_lenP _ _ _
theorem runP_poly : ComputableInPolyTime
    (fun x : (Pre × ℕ) × (ℕ × ℕ) × List Bool => runSeq (wtP x.1) x.2.1.1 x.2.1.2 [] x.2.2)
    (encPair encPJ (encPair (encPair encUnary encUnary) encBits)) (encList encNat) := by
  refine runSeq_polytime' encPJ wtP wtP_poly (fun p => (encPre p.1).length + 2) ?_ wtP_len
  refine (PolyBounded.self.add (PolyBounded.const 2)).mono fun p => ?_
  have : (encPre p.1).length ≤ (encPJ p).length := enc_le_pair_left encPre encNat p
  omega
end CoordBoundaries.Throughput.GLOB
end

section
open Classical Turing Turing.MultiTapeTM
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP size_add)
theorem canon_eq' (n : ℕ) (l : List ℕ) : canon n l = (List.range n).filter (fun x => decide (x ∈ l)) := by
  unfold canon
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact pw_lt_of (List.pairwise_insertionSort _ _)
      ((List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_dedup _))
  · exact (List.pairwise_lt_range).filter _
  · intro x
    simp only [List.mem_insertionSort, List.mem_dedup, List.mem_filter, List.mem_range, decide_eq_true_eq]
    tauto
section G
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop]
theorem canon' {n : γ → ℕ} {l : γ → List ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => canon (n x) (l x)) encIn (encList encNat) := by
  simp only [canon_eq']
  have hr := rangeB' hn
  have ht : ComputableInPolyTime (fun p : γ × ℕ => decide (p.2 ∈ l p.1)) (encPair encIn encNat) encBool := by
    fun_prop
  exact ComputableInPolyTime.filterWithInput (test := fun x y => decide (y ∈ l x)) hr ht
def extS2 (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (L : LInst) (fuel j : ℕ) (s : St) :
    Option (ℕ × ℕ) :=
  if (decide (s.1 = 3) && decide (s.2.1 < pl.2.length)) then
    ((wit (fuel, loL pl s.2.1, hiL pl s.2.1, canon L.2.length s.2.2.2.2.2.1, L)).find?
      (fun t => decide (t.1 = j))).elim none
      (fun t => if decide (t.2.1 < L.1) then some (s.2.1, t.2.1) else none)
  else none
theorem extS_eq2 (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (L : LInst) (fuel j : ℕ) (s : St) :
    extS wit pl L fuel j s = extS2 wit pl L fuel j s := by
  unfold extS extS2
  by_cases h : s.1 = 3 ∧ s.2.1 < pl.2.length
  · rw [if_pos h, if_pos (by simp [h.1, h.2])]
    generalize (wit (fuel, loL pl s.2.1, hiL pl s.2.1, canon L.2.length s.2.2.2.2.2.1, L)).find?
      (fun t => decide (t.1 = j)) = o
    rcases o with _ | t
    · rfl
    · simp only [Option.elim]
      by_cases h2 : t.2.1 < L.1
      · rw [if_pos h2, if_pos (by simpa using h2)]
      · rw [if_neg h2, if_neg (by simpa using h2)]
  · rw [if_neg h, if_neg (by simpa using h)]
theorem extS' {wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched} (hwit : ComputableInPolyTime wit encWitIn encS)
    {pl : γ → PartL} {L : γ → LInst} {fuel j : γ → ℕ} {s : γ → St}
    (hpl : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hf : ComputableInPolyTime fuel encIn encUnary) (hj : ComputableInPolyTime j encIn encNat)
    (hs : ComputableInPolyTime s encIn encSt7) :
    ComputableInPolyTime (fun x => extS wit (pl x) (L x) (fuel x) (j x) (s x)) encIn
      (encOption (encPair encNat encNat)) := by
  simp only [extS_eq2]
  unfold extS2
  obtain ⟨hph, hB, hsi, hnd, hah, hlb, hct⟩ := stc hs
  have hnL : ComputableInPolyTime (fun x => (L x).2.length) encIn encUnary := lenU' (by fun_prop)
  have hw : ComputableInPolyTime (fun x => wit (fuel x, loL (pl x) (s x).2.1, hiL (pl x) (s x).2.1,
      canon (L x).2.length (s x).2.2.2.2.2.1, L x)) encIn encS :=
    hwit.comp (hf.prod ((loL' hpl hB).prod ((hiL' hpl hB).prod ((canon' hnL hlb).prod hL))))
  have hfind : ComputableInPolyTime (fun x => (wit (fuel x, loL (pl x) (s x).2.1, hiL (pl x) (s x).2.1,
      canon (L x).2.length (s x).2.2.2.2.2.1, L x)).find? (fun t => decide (t.1 = j x))) encIn
      (encOption (encPair encNat (encPair encNat encNat))) := by
    refine ComputableInPolyTime.findWithInput (test := fun x t => decide (t.1 = j x)) hw ?_
    exact ComputableInPolyTime.decide_eq' (by fun_prop) (hj.comp (ComputableInPolyTime.fst _ _))
  have hbody : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) =>
      if decide (p.2.2.1 < (L p.1).1) then some ((s p.1).2.1, p.2.2.1) else none)
      (encPair encIn (encPair encNat (encPair encNat encNat))) (encOption (encPair encNat encNat)) := by
    have hL' : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) => L p.1)
        (encPair encIn (encPair encNat (encPair encNat encNat))) encL := by fun_prop
    have hs' : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) => s p.1)
        (encPair encIn (encPair encNat (encPair encNat encNat))) encSt7 := by fun_prop
    have hc : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) => decide (p.2.2.1 < (L p.1).1))
        (encPair encIn (encPair encNat (encPair encNat encNat))) encBool :=
      ComputableInPolyTime.binary_lt' (by fun_prop) (by fun_prop)
    have hsm : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) => some ((s p.1).2.1, p.2.2.1))
        (encPair encIn (encPair encNat (encPair encNat encNat))) (encOption (encPair encNat encNat)) := by
      fun_prop
    exact ComputableInPolyTime.ite' hc hsm (ComputableInPolyTime.const _)
  have hel := ComputableInPolyTime.optionElimWithInput
    (body := fun x (t : ℕ × ℕ × ℕ) => if decide (t.2.1 < (L x).1) then some ((s x).2.1, t.2.1) else none)
    hfind (ComputableInPolyTime.const none) hbody
  have hc : ComputableInPolyTime (fun x => decide ((s x).1 = 3) && decide ((s x).2.1 < (pl x).2.length))
      encIn encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_eq' hph (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.binary_lt' hB (lenB' (by fun_prop)))
  exact ComputableInPolyTime.ite' hc hel (ComputableInPolyTime.const _)
def szL (d : OutL) : List Bool :=
  d.2.2.1.flatMap fun bl => true :: bl.flatMap fun st => true :: st.2.2.map fun _ => true
theorem szL_len (d : OutL) : (szL d).length = szOut d := by
  unfold szL szOut
  generalize d.2.2.1 = X
  induction X with
  | nil => simp
  | cons bl X ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    have : (bl.flatMap fun st : StL => true :: st.2.2.map fun _ => true).length =
        (bl.map fun st : StL => st.2.2.length + 1).sum := by
      rw [List.length_flatMap]; simp
    rw [this, ih]; ring
theorem szL' {d : γ → OutL} (hd : ComputableInPolyTime d encIn encOut) :
    ComputableInPolyTime (fun x => szL (d x)) encIn (encList encBool) := by
  unfold szL
  have h1 : ComputableInPolyTime (fun x => (d x).2.2.1) encIn (encList (encList M2.encSt)) := by fun_prop
  have hin : ComputableInPolyTime (fun p : (γ × List StL) × StL => true :: p.2.2.2.map fun _ => true)
      (encPair (encPair encIn (encList M2.encSt)) M2.encSt) (encList encBool) := by
    have h2 : ComputableInPolyTime (fun p : (γ × List StL) × StL => p.2.2.2)
        (encPair (encPair encIn (encList M2.encSt)) M2.encSt) (encList encWArc) := by fun_prop
    have h3 := ComputableInPolyTime.mapWithInput (f := fun _ (_ : WArc) => true) h2
      (ComputableInPolyTime.const (encIn := encPair (encPair (encPair encIn (encList M2.encSt)) M2.encSt) encWArc)
        (encOut := encBool) true)
    fun_prop
  have hout : ComputableInPolyTime (fun p : γ × List StL => true :: p.2.flatMap fun st => true :: st.2.2.map fun _ => true)
      (encPair encIn (encList M2.encSt)) (encList encBool) := by
    have h2 : ComputableInPolyTime (fun p : γ × List StL => p.2) (encPair encIn (encList M2.encSt)) (encList M2.encSt) := by
      fun_prop
    have h3 := ComputableInPolyTime.flatMapWithInput (f := fun _ (st : StL) => true :: st.2.2.map fun _ => true) h2 hin
    fun_prop
  exact ComputableInPolyTime.flatMapWithInput (f := fun _ (bl : List StL) =>
    true :: bl.flatMap fun st => true :: st.2.2.map fun _ => true) h1 hout
theorem D0' {d : γ → OutL} (hd : ComputableInPolyTime d encIn encOut) :
    ComputableInPolyTime (fun x => D0 (d x)) encIn encNat := by
  have h := lenB' (szL' hd)
  simp only [szL_len] at h
  unfold D0; fun_prop
theorem D0U' {d : γ → OutL} (hd : ComputableInPolyTime d encIn encOut) :
    ComputableInPolyTime (fun x => D0 (d x)) encIn encUnary := by
  have h := lenU' (szL' hd)
  simp only [szL_len] at h
  unfold D0
  exact ComputableInPolyTime.unary_add' h (ComputableInPolyTime.const 1)
theorem codesH' {wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched} (hwit : ComputableInPolyTime wit encWitIn encS)
    {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst} {q fuel : γ → ℕ} {hist : γ → List ℕ}
    (hpl : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) (hq : ComputableInPolyTime q encIn encNat)
    (hf : ComputableInPolyTime fuel encIn encUnary) (hh : ComputableInPolyTime hist encIn (encList encNat)) :
    ComputableInPolyTime (fun x => codesH wit (pl x) (d x) (L x) (q x) (fuel x) (hist x)) encIn
      (encList (encOption (encPair encNat encNat))) := by
  unfold codesH segJ
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (L x).2) encIn (encList encT) by fun_prop))
  have e1 : ComputableInPolyTime (fun p : γ × ℕ => pl p.1) (encPair encIn encNat) encPL := by fun_prop
  have e2 : ComputableInPolyTime (fun p : γ × ℕ => d p.1) (encPair encIn encNat) encOut := by fun_prop
  have e3 : ComputableInPolyTime (fun p : γ × ℕ => L p.1) (encPair encIn encNat) encL := by fun_prop
  have e4 : ComputableInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encNat) encNat := by fun_prop
  have e5 : ComputableInPolyTime (fun p : γ × ℕ => fuel p.1) (encPair encIn encNat) encUnary := by fun_prop
  have e6 : ComputableInPolyTime (fun p : γ × ℕ => hist p.1) (encPair encIn encNat) (encList encNat) := by fun_prop
  have e7 : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encNat) encNat := by fun_prop
  have hD := D0' e2
  have hseg : ComputableInPolyTime (fun p : γ × ℕ => ((hist p.1).drop (p.2 * D0 (d p.1))).take (D0 (d p.1)))
      (encPair encIn encNat) (encList encNat) :=
    takeB' (dropB' e6 (ComputableInPolyTime.binary_mul' e7 hD)) hD
  have hfo := foldJ' (mkPre' e1 e2 e3 e4) e7 hseg
  have hex := extS' hwit e1 e3 e5 e7 hfo
  exact ComputableInPolyTime.mapWithInput (f := fun x j => extS wit (pl x) (L x) (fuel x) j
    (foldJ (mkPre (pl x) (d x) (L x) (q x)) j (((hist x).drop (j * D0 (d x))).take (D0 (d x))))) hr hex
end G
end CoordBoundaries.Throughput.GLOB
end

section
open Classical Turing Turing.MultiTapeTM
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP size_add)
theorem contains_dec (l : List ℕ) (a : ℕ) : l.contains a = decide (a ∈ l) := by
  by_cases h : a ∈ l <;> simp [h]
abbrev encCd : List (Option (ℕ × ℕ)) ↪ List Bool := encList (encOption (encPair encNat encNat))
section G
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop]
theorem shortL' {pl : γ → PartL} {L : γ → LInst} {q j B : γ → ℕ}
    (hpl : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hq : ComputableInPolyTime q encIn encNat) (hj : ComputableInPolyTime j encIn encNat)
    (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => shortL (pl x) (L x) (q x) (j x) (B x)) encIn encBool := by
  unfold shortL
  have hjb := job_poly' hL hj
  have e : ∀ n : ℕ, n ^ 4 = n * n * n * n := fun n => by ring
  simp only [e]
  have a1 : ComputableInPolyTime (fun x => (job (L x) (j x)).1 * (q x * q x * q x * q x)) encIn encNat := by
    fun_prop
  have a2 : ComputableInPolyTime (fun x => min (hiL (pl x) (B x)) (job (L x) (j x)).2.2 -
      max (loL (pl x) (B x)) (job (L x) (j x)).2.1) encIn encNat :=
    ComputableInPolyTime.binary_sub' (min_bin (hiL' hpl hB) (by fun_prop)) (max_bin (loL' hpl hB) (by fun_prop))
  exact ComputableInPolyTime.binary_le' a1 a2
@[fun_prop]
theorem sumP' {L : γ → LInst} {J : γ → List ℕ}
    (hL : ComputableInPolyTime L encIn encL) (hJ : ComputableInPolyTime J encIn (encList encNat)) :
    ComputableInPolyTime (fun x => sumP (L x) (J x)) encIn encNat := by
  unfold sumP
  have h1 : ComputableInPolyTime (fun p : γ × ℕ => (job (L p.1) p.2).1) (encPair encIn encNat) encNat := by
    have := job_poly' (encIn := encPair encIn encNat) (L := fun p : γ × ℕ => L p.1) (j := fun p => p.2)
      (by fun_prop) (by fun_prop)
    fun_prop
  exact sumN' (ComputableInPolyTime.mapWithInput (f := fun x k => (job (L x) k).1) hJ h1)
theorem asgdL' {pl : γ → PartL} {L : γ → LInst} {q B i : γ → ℕ} {cd : γ → List (Option (ℕ × ℕ))}
    (hpl : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hq : ComputableInPolyTime q encIn encNat) (hcd : ComputableInPolyTime cd encIn encCd)
    (hB : ComputableInPolyTime B encIn encNat) (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => asgdL (pl x) (L x) (q x) (cd x) (B x) (i x)) encIn (encList encNat) := by
  unfold asgdL
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (L x).2) encIn (encList encT) by fun_prop))
  have e1 : ComputableInPolyTime (fun p : γ × ℕ => (cd p.1).getD p.2 none) (encPair encIn encNat)
      (encOption (encPair encNat encNat)) := getD_bin _ (by fun_prop) (by fun_prop)
  have e2 : ComputableInPolyTime (fun p : γ × ℕ => some (B p.1, i p.1)) (encPair encIn encNat)
      (encOption (encPair encNat encNat)) := by fun_prop
  have e3 : ComputableInPolyTime (fun p : γ × ℕ => shortL (pl p.1) (L p.1) (q p.1) p.2 (B p.1))
      (encPair encIn encNat) encBool := shortL' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have ht := ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq e1 e2) e3
  exact ComputableInPolyTime.filterWithInput
    (test := fun x k => (cd x).getD k none == some (B x, i x) && shortL (pl x) (L x) (q x) k (B x)) hr ht
theorem bor' {a b : γ → Bool} (ha : ComputableInPolyTime a encIn encBool)
    (hb : ComputableInPolyTime b encIn encBool) : ComputableInPolyTime (fun x => a x || b x) encIn encBool :=
  ComputableInPolyTime.bool_or.comp (ha.prod hb)
theorem bnot' {a : γ → Bool} (ha : ComputableInPolyTime a encIn encBool) :
    ComputableInPolyTime (fun x => !(a x)) encIn encBool :=
  ComputableInPolyTime.bool_not.comp ha
theorem jr' {L : γ → LInst} {k : γ → ℕ} (hL : ComputableInPolyTime L encIn encL)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (job (L x) (k x)).2.1) encIn encNat := by
  have := job_poly' hL hk; fun_prop
theorem jd' {L : γ → LInst} {k : γ → ℕ} (hL : ComputableInPolyTime L encIn encL)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (job (L x) (k x)).2.2) encIn encNat := by
  have := job_poly' hL hk; fun_prop
theorem testsL' {pl : γ → PartL} {L : γ → LInst} {J : γ → List ℕ} {B j : γ → ℕ}
    (hpl : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hJ : ComputableInPolyTime J encIn (encList encNat)) (hB : ComputableInPolyTime B encIn encNat)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => testsL (pl x) (L x) (J x) (B x) (j x)) encIn encBool := by
  unfold testsL
  have lo := loL' hpl hB
  have hi := hiL' hpl hB
  have rj := jr' hL hj
  have dj := jd' hL hj
  have t1 := ComputableInPolyTime.binary_le' (sumP' hL hJ) (ComputableInPolyTime.binary_sub' hi lo)
  have c1 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' lo dj)
    (ComputableInPolyTime.binary_lt' dj hi)
  have c3 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' lo rj)
    (ComputableInPolyTime.binary_lt' rj hi)
  have hL1 : ComputableInPolyTime (fun p : γ × ℕ => L p.1) (encPair encIn encNat) encL := by fun_prop
  have hk1 : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encNat) encNat := by fun_prop
  have f1 := ComputableInPolyTime.filterWithInput
    (test := fun x k => decide ((job (L x) k).2.2 ≤ (job (L x) (j x)).2.2)) hJ
    (ComputableInPolyTime.binary_le' (jd' hL1 hk1) (dj.comp (ComputableInPolyTime.fst _ _)))
  have f3 := ComputableInPolyTime.filterWithInput
    (test := fun x k => decide ((job (L x) (j x)).2.1 ≤ (job (L x) k).2.1)) hJ
    (ComputableInPolyTime.binary_le' (rj.comp (ComputableInPolyTime.fst _ _)) (jr' hL1 hk1))
  have t2 := ComputableInPolyTime.binary_le' (sumP' hL f1) (ComputableInPolyTime.binary_sub' dj lo)
  have t3 := ComputableInPolyTime.binary_le' (sumP' hL f3) (ComputableInPolyTime.binary_sub' hi rj)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' t1 (bor' (bnot' c1) t2))
    (bor' (bnot' c3) t3)
theorem survL' {pl : γ → PartL} {L : γ → LInst} {q B i : γ → ℕ} {cd : γ → List (Option (ℕ × ℕ))}
    (hpl : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hq : ComputableInPolyTime q encIn encNat) (hcd : ComputableInPolyTime cd encIn encCd)
    (hB : ComputableInPolyTime B encIn encNat) (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => survL (pl x) (L x) (q x) (cd x) (B x) (i x)) encIn (encList encNat) := by
  unfold survL
  have ha := asgdL' hpl hL hq hcd hB hi
  have ht : ComputableInPolyTime (fun p : γ × ℕ => testsL (pl p.1) (L p.1)
      (asgdL (pl p.1) (L p.1) (q p.1) (cd p.1) (B p.1) (i p.1)) (B p.1) p.2) (encPair encIn encNat) encBool :=
    testsL' (by fun_prop) (by fun_prop) (ha.comp (ComputableInPolyTime.fst _ _)) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.filterWithInput
    (test := fun x k => testsL (pl x) (L x) (asgdL (pl x) (L x) (q x) (cd x) (B x) (i x)) (B x) k) ha ht
theorem badd' {a b : γ → ℕ} (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) : ComputableInPolyTime (fun x => a x + b x) encIn encNat :=
  ComputableInPolyTime.binary_add.comp (ha.prod hb)
theorem startL' {pl : γ → PartL} {L : γ → LInst} {J : γ → List ℕ} {B j : γ → ℕ}
    (hpl : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hJ : ComputableInPolyTime J encIn (encList encNat)) (hB : ComputableInPolyTime B encIn encNat)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => startL (pl x) (L x) (J x) (B x) (j x)) encIn encNat := by
  unfold startL
  simp only [contains_dec]
  have lo := loL' hpl hB
  have hi := hiL' hpl hB
  have rj := jr' hL hj
  have dj := jd' hL hj
  have hL1 : ComputableInPolyTime (fun p : γ × ℕ => L p.1) (encPair encIn encNat) encL := by fun_prop
  have hk1 : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encNat) encNat := by fun_prop
  have lo1 := lo.comp (ComputableInPolyTime.fst encIn encNat)
  have hi1 := hi.comp (ComputableInPolyTime.fst encIn encNat)
  have rj1 := rj.comp (ComputableInPolyTime.fst encIn encNat)
  have dj1 := dj.comp (ComputableInPolyTime.fst encIn encNat)
  have j1 := hj.comp (ComputableInPolyTime.fst encIn encNat)
  have rk := jr' hL1 hk1
  have dk := jd' hL1 hk1
  have G1 := ComputableInPolyTime.filterWithInput
    (test := fun x k => decide (loL (pl x) (B x) < (job (L x) k).2.2) && decide ((job (L x) k).2.2 < hiL (pl x) (B x)))
    hJ (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' lo1 dk) (ComputableInPolyTime.binary_lt' dk hi1))
  have G3 := ComputableInPolyTime.filterWithInput
    (test := fun x k => decide (loL (pl x) (B x) < (job (L x) k).2.1) && decide ((job (L x) k).2.1 < hiL (pl x) (B x)))
    hJ (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' lo1 rk) (ComputableInPolyTime.binary_lt' rk hi1))
  have G2 := ComputableInPolyTime.filterWithInput
    (test := fun x k => !(decide (k ∈ (J x).filter fun k => decide (loL (pl x) (B x) < (job (L x) k).2.2) &&
        decide ((job (L x) k).2.2 < hiL (pl x) (B x)))) &&
      !(decide (k ∈ (J x).filter fun k => decide (loL (pl x) (B x) < (job (L x) k).2.1) &&
        decide ((job (L x) k).2.1 < hiL (pl x) (B x))))) hJ
    (ComputableInPolyTime.bool_and'
      (bnot' (ComputableInPolyTime.decide_mem (G1.comp (ComputableInPolyTime.fst encIn encNat)) hk1))
      (bnot' (ComputableInPolyTime.decide_mem (G3.comp (ComputableInPolyTime.fst encIn encNat)) hk1)))
  have F1 := ComputableInPolyTime.filterWithInput
    (test := fun x k => decide ((job (L x) k).2.2 < (job (L x) (j x)).2.2) ||
      (decide ((job (L x) k).2.2 = (job (L x) (j x)).2.2) && decide (k < j x))) G1
    (bor' (ComputableInPolyTime.binary_lt' dk dj1) (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_eq' dk dj1) (ComputableInPolyTime.binary_lt' hk1 j1)))
  have F3 := ComputableInPolyTime.filterWithInput
    (test := fun x k => decide ((job (L x) (j x)).2.1 < (job (L x) k).2.1) ||
      (decide ((job (L x) k).2.1 = (job (L x) (j x)).2.1) && decide (j x ≤ k))) G3
    (bor' (ComputableInPolyTime.binary_lt' rj1 rk) (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_eq' rk rj1) (ComputableInPolyTime.binary_le' j1 hk1)))
  have F2 := ComputableInPolyTime.filterWithInput (test := fun x k => decide (k < j x)) G2
    (ComputableInPolyTime.binary_lt' hk1 j1)
  have v1 := badd' lo (sumP' hL F1)
  have v3 := ComputableInPolyTime.binary_sub' hi (sumP' hL F3)
  have v2 := badd' (badd' lo (sumP' hL G1)) (sumP' hL F2)
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.decide_mem G1 hj)
    v1 (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_mem G3 hj) v3 v2)
theorem filterMap_flat {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filterMap_cons, List.flatMap_cons, ← ih]; cases f a <;> rfl
theorem outS_eq2 (pl : PartL) (L : LInst) (q : ℕ) (cd : List (Option (ℕ × ℕ))) :
    outS pl L q cd = (List.range L.2.length).flatMap fun j => (cd.getD j none).elim []
      (fun bi => if decide (j ∈ survL pl L q cd bi.1 bi.2) then
        [(j, bi.2, startL pl L (survL pl L q cd bi.1 bi.2) bi.1 j)] else []) := by
  unfold outS
  rw [filterMap_flat]
  apply List.flatMap_congr; intro j _
  rcases cd.getD j none with _ | ⟨B, i⟩
  · rfl
  · simp only [Option.elim, contains_dec]
    split_ifs <;> rfl
theorem outS' {pl : γ → PartL} {L : γ → LInst} {q : γ → ℕ} {cd : γ → List (Option (ℕ × ℕ))}
    (hpl : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hq : ComputableInPolyTime q encIn encNat) (hcd : ComputableInPolyTime cd encIn encCd) :
    ComputableInPolyTime (fun x => outS (pl x) (L x) (q x) (cd x)) encIn encS := by
  simp only [outS_eq2]
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (L x).2) encIn (encList encT) by fun_prop))
  let E2 := encPair (encPair encIn encNat) (encPair encNat encNat)
  have hv : ComputableInPolyTime (fun p : γ × ℕ => (cd p.1).getD p.2 none) (encPair encIn encNat)
      (encOption (encPair encNat encNat)) := getD_bin _ (by fun_prop) (by fun_prop)
  have a1 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => pl r.1.1) E2 encPL := by fun_prop
  have a2 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => L r.1.1) E2 encL := by fun_prop
  have a3 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => q r.1.1) E2 encNat := by fun_prop
  have a4 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => cd r.1.1) E2 encCd := by fun_prop
  have a5 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => r.2.1) E2 encNat := by fun_prop
  have a6 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => r.2.2) E2 encNat := by fun_prop
  have a7 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => r.1.2) E2 encNat := by fun_prop
  have hsv := survL' a1 a2 a3 a4 a5 a6
  have hst := startL' a1 a2 hsv a5 a7
  have hc := ComputableInPolyTime.decide_mem hsv a7
  have hy : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) =>
      [(r.1.2, r.2.2, startL (pl r.1.1) (L r.1.1) (survL (pl r.1.1) (L r.1.1) (q r.1.1) (cd r.1.1) r.2.1 r.2.2)
        r.2.1 r.1.2)]) E2 encS := by fun_prop
  have hb := ComputableInPolyTime.ite' hc hy (ComputableInPolyTime.const [])
  have hel := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : γ × ℕ) (bi : ℕ × ℕ) => if decide (p.2 ∈ survL (pl p.1) (L p.1) (q p.1) (cd p.1) bi.1 bi.2) then
        [(p.2, bi.2, startL (pl p.1) (L p.1) (survL (pl p.1) (L p.1) (q p.1) (cd p.1) bi.1 bi.2) bi.1 p.2)] else [])
    hv (ComputableInPolyTime.const []) hb
  exact ComputableInPolyTime.flatMapWithInput (f := fun x j => (cd x).getD j none |>.elim []
      (fun bi => if decide (j ∈ survL (pl x) (L x) (q x) (cd x) bi.1 bi.2) then
        [(j, bi.2, startL (pl x) (L x) (survL (pl x) (L x) (q x) (cd x) bi.1 bi.2) bi.1 j)] else [])) hr hel
end G
end CoordBoundaries.Throughput.GLOB
end

section
open Classical Turing Turing.MultiTapeTM
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
open CoordBoundaries.Throughput.M1.R1.Ex (encT)
abbrev encGX : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool ↪ List Bool :=
  encPair (encPair encPL encOut) (encPair encL (encPair (encPair encNat (encPair encUnary encUnary)) encBits))
theorem glAlg_poly (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (hwit : ComputableInPolyTime wit encWitIn encS) :
    ComputableInPolyTime (glAlg wit) encGX encS := by
  have hpl : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool => x.1.1)
    encGX encPL := by fun_prop
  have hd : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool => x.1.2)
    encGX encOut := by fun_prop
  have hL : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool => x.2.1)
    encGX encL := by fun_prop
  have hq : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool => x.2.2.1.1)
    encGX encNat := by fun_prop
  have hf : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool => x.2.2.1.2.1)
    encGX encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool => x.2.2.1.2.2)
    encGX encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool => x.2.2.2)
    encGX encBits := by fun_prop
  have hT : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool =>
      x.2.1.2.length * D0 x.1.2) encGX encUnary :=
    ComputableInPolyTime.unary_mul.comp ((lenU' (show ComputableInPolyTime
      (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool => x.2.1.2) encGX (encList encT) by fun_prop)).prod
      (D0U' hd))
  have hP : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool =>
      (mkPre x.1.1 x.1.2 x.2.1 x.2.2.1.1, D0 x.1.2)) encGX encPJ :=
    (mkPre' hpl hd hL hq).prod (D0' hd)
  have hH : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool =>
      runSeq (wtP (mkPre x.1.1 x.1.2 x.2.1 x.2.2.1.1, D0 x.1.2)) x.2.2.1.2.2 (x.2.1.2.length * D0 x.1.2) []
        x.2.2.2) encGX (encList encNat) :=
    by
      have h := runP_poly.comp (hP.prod ((hb.prod hT).prod hc))
      exact h
  have hcd := codesH' hwit hpl hd hL hq hf hH
  have key := outS' hpl hL hq hcd
  exact key
theorem exists_glob' : ∀ wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched,
    ComputableInPolyTime wit encWitIn encS →
    ∃ gl : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool → LSched,
    ComputableInPolyTime gl
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encNat (encPair encUnary encUnary))
        encBits))) encS ∧
    ∀ q : ℕ, 100 ≤ q → ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (d : OutL)
      (s : ConfigSol I P K) (fuel : ℕ),
      PartOf pl P → BlkOK I P K d → s.x = xOf d → P.IsCopy K (yOf d) (xOf d) → StoreBy wit fuel s →
      (∀ α : Assign I P, s.asgLaw q α ≠ 0 → Feasible I (P.globSched q (fun j => (j : ℕ)) α)) →
      ∀ b R : ℕ, 4 * (I.n + 1) * (szOut d + 1) * b ≤ R →
        (∑ α : Assign I P, s.asgLaw q α * (P.Aglob q α : ℝ)) -
            4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ b ≤
          avgC R (fun cs => ((clean (ofInst I) (gl ((pl, d), ofInst I, (q, fuel, b), cs))).length : ℝ)) :=
  fun wit hwit => ⟨glAlg wit, glAlg_poly wit hwit, glAlg_spec wit⟩
end CoordBoundaries.Throughput.GLOB
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_glob : ∀ wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched,
    ComputableInPolyTime wit encWitIn encS →
    ∃ gl : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool → LSched,
    ComputableInPolyTime gl
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encNat (encPair encUnary encUnary))
        encBits))) encS ∧
    ∀ q : ℕ, 100 ≤ q → ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (d : OutL)
      (s : ConfigSol I P K) (fuel : ℕ),
      PartOf pl P → BlkOK I P K d → s.x = xOf d → P.IsCopy K (yOf d) (xOf d) → StoreBy wit fuel s →
      (∀ α : Assign I P, s.asgLaw q α ≠ 0 → Feasible I (P.globSched q (fun j => (j : ℕ)) α)) →
      ∀ b R : ℕ, 4 * (I.n + 1) * (szOut d + 1) * b ≤ R →
        (∑ α : Assign I P, s.asgLaw q α * (P.Aglob q α : ℝ)) -
            4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ b ≤
          avgC R (fun cs => ((clean (ofInst I) (gl ((pl, d), ofInst I, (q, fuel, b), cs))).length : ℝ)) := by
  first
  | exact @CoordBoundaries.Throughput.GLOB.exists_glob'
  | exact CoordBoundaries.Throughput.GLOB.exists_glob'
  | (apply CoordBoundaries.Throughput.GLOB.exists_glob' <;> assumption)
end CoordBoundaries.Throughput.M2
end


