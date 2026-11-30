-- Prove2me | Definitions.hex_60.hex_7e.Def_CB_81
-- name    : CB_81
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:21:59.237871+00:00
-- url     : https://prove2.me/theorems/607e819e-c17d-5a4b-b7ed-51e17988c0a3
-- title:
--   Coordinating Boundaries library, part 81
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Poly2` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_72`, `Definitions.Def_CB_80`, `Definitions.Def_CB_27`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_9d.hex_31.Def_CB_72
import Definitions.hex_58.hex_65.Def_CB_80
import Definitions.hex_8d.hex_f5.Def_CB_27

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.CC
open Alg Alg.Exact
local notation "CT" => ComputableTidilyInPolyTime
def Bst (L : LInst) : ℕ := 4 * (encL L).length + sbound L + 3
theorem okSt_size (L : LInst) (st : St) (h : okSt L st = true) :
    (encOSt (some st)).length ≤ Bst L := by
  unfold okSt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hf, hi⟩, hc⟩ := h
  have h1 := feasB_size L _ hf
  have h2 : Nat.size st.1 ≤ (encL L).length := by
    have b := enc_le_pair_left encNat (encList (encPair encNat (encPair encNat encNat))) L
    rw [len_encNat] at b
    exact le_trans (size_mono hi.le) b
  have h3 : Nat.size st.2.1 ≤ (encL L).length := le_trans (size_mono hc) (capOf_size L)
  show (true :: encSt st).length ≤ _
  simp only [List.length_cons]
  show (encPair encNat (encPair encNat encS) st).length + 1 ≤ _
  rw [length_encPair, length_encPair, len_encNat, len_encNat]
  unfold Bst
  omega
theorem candAt_okSt {L : LInst} {K : ℕ} {col : List ℕ} {tab : List (Option St)} {S j : ℕ} {st : St}
    (h : candAt L K col tab S j = some st) : okSt L st = true := by
  unfold candAt at h
  split_ifs at h
  rw [Option.filter_eq_some_iff] at h
  exact h.2
theorem candAt_size (L : LInst) (K : ℕ) (col : List ℕ) (tab : List (Option St)) (S j : ℕ) :
    (encOSt (candAt L K col tab S j)).length ≤ Bst L := by
  rcases h : candAt L K col tab S j with _ | st
  · simp [encOSt, encOption_none]
  · exact okSt_size L st (candAt_okSt h)
theorem pickB_size (b c : Option St) : (encOSt (pickB b c)).length ≤
    (encOSt b).length + (encOSt c).length := by
  rcases pickB_cases b c with h | h <;> rw [h] <;> omega
theorem valAt_size (L : LInst) (K : ℕ) (col : List ℕ) (tab : List (Option St)) (S : ℕ) :
    (encOSt (valAt L K col tab S)).length ≤ Bst L := by
  unfold valAt
  split_ifs
  · show (true :: encSt (0, 0, [])).length ≤ _
    simp [encSt, length_encPair, len_encNat, Bst]
  · simp [encOSt, encOption_none]
  · obtain ⟨h1, -, -⟩ := pick_fold (candAt L K col tab S) (List.range L.2.length) none
    rcases h1 with h | ⟨j, -, h⟩
    · rw [h]; simp [encOSt, encOption_none]
    · rw [h]; exact candAt_size L K col tab S j
abbrev encV : (LInst × ℕ × List ℕ × List (Option St) × ℕ) ↪ List Bool :=
  encPair encL (encPair encUnary (encPair (encList encNat) (encPair (encList encOSt) encNat)))
theorem len_encL_le_V (x : LInst × ℕ × List ℕ × List (Option St) × ℕ) :
    (encL x.1).length ≤ (encV x).length := enc_le_pair_left _ _ x
theorem Bst_poly : ∀ (L : LInst), Bst L ≤ 20 * ((encL L).length + 1) ^ 2 := by
  intro L
  unfold Bst sbound
  nlinarith
def valAt' (L : LInst) (K : ℕ) (col : List ℕ) (tab : List (Option St)) (S : ℕ) : Option St :=
  if S ≤ 0 then (if 0 < L.1 then some (0, 0, []) else none)
  else (List.range L.2.length).foldl (fun best j => pickB best (candAt L K col tab S j)) none
theorem valAt_eq' : valAt = valAt' := by
  funext L K col tab S
  unfold valAt valAt'
  by_cases h : S = 0
  · subst h; simp
  · rw [if_neg h, if_neg (by omega)]
theorem valAt_tidy : CT (fun x : LInst × ℕ × List ℕ × List (Option St) × ℕ =>
    valAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encV encOSt := by
  rw [valAt_eq']
  unfold valAt'
  have hid := ComputableTidilyInPolyTime.id' (encIn := encV)
  have hL := fstT hid
  have hS := sndT (sndT (sndT (sndT hid)))
  have hfold : CT (fun x : LInst × ℕ × List ℕ × List (Option St) × ℕ =>
      (List.range x.1.2.length).foldl (fun best j => pickB best
        (candAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 j)) none) encV encOSt := by
    refine ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (encA := encUnary)
      (encL := encList encUnary)
      (list := fun x : LInst × ℕ × List ℕ × List (Option St) × ℕ => List.range x.1.2.length)
      (init := fun _ => none)
      (step := fun x best j => pickB best (candAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 j))
      (ComputableTidilyInPolyTime.const _) ⟨?_, ?_, inferInstance, inferInstance⟩
      (growth := fun x => Bst x.1) ⟨?_, ?_⟩
    · exact ComputableTidilyInPolyTime.range.comp
        ((ComputableTidilyInPolyTime.length_list _).comp (sndT hL))
    · have hid2 := ComputableTidilyInPolyTime.id'
        (encIn := encPair (encPair encV encOSt) encUnary)
      have hx := fstT (fstT hid2)
      have hb := sndT (fstT hid2)
      have hj := ComputableTidilyInPolyTime.unary_to_binary.comp (sndT hid2)
      have hc := candAt_tidy.comp ((fstT hx).prod ((fstT (sndT hx)).prod ((fstT (sndT (sndT hx))).prod
        ((fstT (sndT (sndT (sndT hx)))).prod ((sndT (sndT (sndT (sndT hx)))).prod hj)))))
      exact pickB_tidy hb hc
    · refine PolyBounded.of_forall_le 20 2 (fun x => ?_)
      have := Bst_poly x.1
      have h2 := len_encL_le_V x
      calc Bst x.1 ≤ 20 * ((encL x.1).length + 1) ^ 2 := this
        _ ≤ 20 * ((encV x).length + 1) ^ 2 := by gcongr
    · intro x best j _
      have := pickB_size best (candAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 j)
      have := candAt_size x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 j
      omega
  have hinit : CT (fun x : LInst × ℕ × List ℕ × List (Option St) × ℕ =>
      if 0 < x.1.1 then some ((0, 0, []) : St) else none) encV encOSt :=
    ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.binary_lt' (ComputableTidilyInPolyTime.const 0) (fstT hL))
      (ComputableTidilyInPolyTime.const _) (ComputableTidilyInPolyTime.const _)
  exact ComputableTidilyInPolyTime.ite_decide
    (ComputableTidilyInPolyTime.binary_le' hS (ComputableTidilyInPolyTime.const 0)) hinit hfold
abbrev encTab : (LInst × ℕ × List ℕ × ℕ) ↪ List Bool :=
  encPair encL (encPair encUnary (encPair (encList encNat) encUnary))
theorem len_encL_le_Tab (x : LInst × ℕ × List ℕ × ℕ) :
    (encL x.1).length ≤ (encTab x).length := enc_le_pair_left _ _ x
theorem encList_snoc_le {α : Type} (enc : α ↪ List Bool) (l : List α) (v : α) :
    (encList enc (l ++ [v])).length = (encList enc l).length + (2 * (enc v).length + 1) := by
  rw [encList_append']
  congr 1
  rw [encList_cons, List.length_append, length_frame,
    show (encList enc ([] : List α)) = [] from rfl]
  simp
theorem tabF_tidy : CT (fun x : LInst × ℕ × List ℕ × ℕ => tabF x.1 x.2.1 x.2.2.1 x.2.2.2)
    encTab (encList encOSt) := by
  unfold tabF
  have hid := ComputableTidilyInPolyTime.id' (encIn := encTab)
  refine ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (encA := encUnary)
    (encL := encList encUnary)
    (list := fun x : LInst × ℕ × List ℕ × ℕ => List.range x.2.2.2)
    (init := fun _ => [])
    (step := fun x tab S => tab ++ [valAt x.1 x.2.1 x.2.2.1 tab S])
    (ComputableTidilyInPolyTime.const _) ⟨?_, ?_, inferInstance, inferInstance⟩
    (growth := fun x => 2 * Bst x.1 + 1) ⟨?_, ?_⟩
  · exact ComputableTidilyInPolyTime.range.comp (sndT (sndT (sndT hid)))
  · have hid2 := ComputableTidilyInPolyTime.id'
      (encIn := encPair (encPair encTab (encList encOSt)) encUnary)
    have hx := fstT (fstT hid2)
    have hb := sndT (fstT hid2)
    have hj := ComputableTidilyInPolyTime.unary_to_binary.comp (sndT hid2)
    have hv := valAt_tidy.comp ((fstT hx).prod ((fstT (sndT hx)).prod ((fstT (sndT (sndT hx))).prod
      (hb.prod hj))))
    exact appendT hb hv
  · refine PolyBounded.of_forall_le 41 2 (fun x => ?_)
    have := Bst_poly x.1
    have h2 := len_encL_le_Tab x
    calc 2 * Bst x.1 + 1 ≤ 41 * ((encL x.1).length + 1) ^ 2 := by nlinarith
      _ ≤ 41 * ((encTab x).length + 1) ^ 2 := by gcongr
  · intro x tab S _
    rw [encList_snoc_le]
    have := valAt_size x.1 x.2.1 x.2.2.1 tab S
    omega
def schOf' (o : Option St) : LSched := o.elim [] (fun st => st.2.2)
theorem solveRep_tidy : CT (fun x : LInst × ℕ × List ℕ × ℕ => solveRep x.1 x.2.1 x.2.2.1 x.2.2.2)
    encTab encS := by
  unfold solveRep
  have hid := ComputableTidilyInPolyTime.id' (encIn := encTab)
  refine ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (encA := encOSt)
    (encL := encList encOSt)
    (list := fun x : LInst × ℕ × List ℕ × ℕ => tabF x.1 x.2.1 x.2.2.1 x.2.2.2)
    (init := fun _ => [])
    (step := fun x acc o => better x.1 acc (schOf o))
    (ComputableTidilyInPolyTime.const _) ⟨tabF_tidy, ?_, inferInstance, inferInstance⟩
    (growth := fun x => sbound x.1) ⟨?_, ?_⟩
  · have hid2 := ComputableTidilyInPolyTime.id'
      (encIn := encPair (encPair encTab encS) encOSt)
    have hL := fstT (fstT (fstT hid2))
    have ha := sndT (fstT hid2)
    have ho := sndT hid2
    have hsch : CT (fun p : (( LInst × ℕ × List ℕ × ℕ) × LSched) × Option St => schOf p.2)
        (encPair (encPair encTab encS) encOSt) encS := by
      unfold schOf
      refine ComputableTidilyInPolyTime.optionElimWithInput ho (ComputableTidilyInPolyTime.const _) ?_
      exact sndT (sndT (sndT ComputableTidilyInPolyTime.id'))
    exact Alg.better_polytime'.tidy.comp (hL.prod (ha.prod hsch))
  · refine PolyBounded.of_forall_le 20 2 (fun x => ?_)
    have h2 := len_encL_le_Tab x
    have : sbound x.1 ≤ 20 * ((encL x.1).length + 1) ^ 2 := by unfold sbound; nlinarith
    calc sbound x.1 ≤ 20 * ((encL x.1).length + 1) ^ 2 := this
      _ ≤ 20 * ((encTab x).length + 1) ^ 2 := by gcongr
  · intro x acc o _
    have := feasB_size x.1 _ (Alg.Exact.feasB_better' x.1 acc (schOf o))
    omega
end CoordBoundaries.Throughput.CC
end


