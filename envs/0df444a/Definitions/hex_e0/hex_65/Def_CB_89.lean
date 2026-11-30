-- Prove2me | Definitions.hex_e0.hex_65.Def_CB_89
-- name    : CB_89
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:37:38.19515+00:00
-- url     : https://prove2.me/theorems/e065c3a5-b2d5-5295-af3d-85dd209f8665
-- title:
--   Coordinating Boundaries library, part 89
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COLWIT.WPoly1`, `Solutions.COLWIT.WPoly2` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_84`, `Definitions.Def_CB_29`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_14.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_NatLength
import Definitions.hex_72.hex_ba.Def_CB_84
import Definitions.hex_39.hex_e7.Def_CB_29

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2.CW
open Alg M1.R1
abbrev encK : Key ↪ List Bool := encPair encNat (encPair encNat (encList encNat))
abbrev encSt : St ↪ List Bool := encPair encK encS
abbrev encLay : List St ↪ List Bool := encList encSt
abbrev encW : WIn ↪ List Bool := encWitIn
section
variable {γ : Type} {enc : γ ↪ List Bool}
local notation "T" => ComputableTidilyInPolyTime
theorem fuelB {x : γ → WIn} (hx : T x enc encW) : T (fun g => (x g).1) enc encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp hx.fst'
theorem rC_t {x : γ → WIn} {j : γ → ℕ} (hx : T x enc encW) (hj : T j enc encNat) :
    T (fun g => rC (x g) (j g)) enc encNat := by
  unfold rC; exact maxT (jr_t hx.snd'.snd'.snd'.snd' hj) hx.snd'.fst'
theorem dC_t {x : γ → WIn} {j : γ → ℕ} (hx : T x enc encW) (hj : T j enc encNat) :
    T (fun g => dC (x g) (j g)) enc encNat := by
  unfold dC; exact minT (minT (jd_t hx.snd'.snd'.snd'.snd' hj) hx.snd'.snd'.fst') (fuelB hx)
theorem pJ_t {x : γ → WIn} {j : γ → ℕ} (hx : T x enc encW) (hj : T j enc encNat) :
    T (fun g => pJ (x g) (j g)) enc encNat := by
  unfold pJ; exact (job_poly hx.snd'.snd'.snd'.snd' hj).fst'
theorem startK_t {x : γ → WIn} {k : γ → Key} {j i : γ → ℕ} (hx : T x enc encW) (hk : T k enc encK)
    (hj : T j enc encNat) (hi : T i enc encNat) :
    T (fun g => startK (x g) (k g) (j g) (i g)) enc encNat := by
  unfold startK
  exact maxT (ComputableTidilyInPolyTime.ite_decide
    (ComputableTidilyInPolyTime.decide_eq' hi hk.fst') hk.snd'.fst' hx.snd'.fst') (rC_t hx hj)
theorem okK_t {x : γ → WIn} {k : γ → Key} {j i : γ → ℕ} (hx : T x enc encW) (hk : T k enc encK)
    (hj : T j enc encNat) (hi : T i enc encNat) :
    T (fun g => okK (x g) (k g) (j g) (i g)) enc encBool := by
  unfold okK
  refine ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.bool_and'
    (ComputableTidilyInPolyTime.bool_and' (notT (ComputableTidilyInPolyTime.decide_mem hk.snd'.snd' hj))
      (ComputableTidilyInPolyTime.binary_le' hk.fst' hi))
    (ComputableTidilyInPolyTime.binary_lt' hi hx.snd'.snd'.snd'.snd'.fst')) ?_
  exact ComputableTidilyInPolyTime.binary_le'
    (ComputableTidilyInPolyTime.binary_add' (startK_t hx hk hj hi) (pJ_t hx hj)) (dC_t hx hj)
theorem newS_t {x : γ → WIn} {k : γ → Key} {j : γ → ℕ} (hx : T x enc encW) (hk : T k enc encK)
    (hj : T j enc encNat) :
    T (fun g => newS (x g) (k g) (j g)) enc (encList encNat) := by
  unfold newS
  refine ComputableTidilyInPolyTime.filterWithInput hx.snd'.snd'.snd'.fst' ?_
  have hs := ComputableTidilyInPolyTime.snd enc encNat
  exact orT (ComputableTidilyInPolyTime.decide_mem (hk.comp (ComputableTidilyInPolyTime.fst _ _)).snd'.snd' hs)
    (ComputableTidilyInPolyTime.decide_eq' hs (hj.comp (ComputableTidilyInPolyTime.fst _ _)))
theorem trL_t {x : γ → WIn} {st : γ → St} {j i : γ → ℕ} (hx : T x enc encW) (hst : T st enc encSt)
    (hj : T j enc encNat) (hi : T i enc encNat) :
    T (fun g => trL (x g) (st g) (j g) (i g)) enc encLay := by
  unfold trL newK
  have hc : T (fun g => decide (okK (x g) (st g).1 (j g) (i g) = true)) enc encBool := by
    simpa only [Bool.decide_eq_true] using okK_t hx hst.fst' hj hi
  refine ComputableTidilyInPolyTime.ite_decide hc ?_ (ComputableTidilyInPolyTime.const _)
  refine ComputableTidilyInPolyTime.cons' ?_ (ComputableTidilyInPolyTime.const _)
  refine (hi.prod ((ComputableTidilyInPolyTime.binary_add' (startK_t hx hst.fst' hj hi) (pJ_t hx hj)).prod
    (newS_t hx hst.fst' hj))).prod ?_
  exact ComputableTidilyInPolyTime.listAppend' hst.snd'
    (ComputableTidilyInPolyTime.cons' (hj.prod (hi.prod (startK_t hx hst.fst' hj hi)))
      (ComputableTidilyInPolyTime.const _))
theorem succs_t {x : γ → WIn} {st : γ → St} (hx : T x enc encW) (hst : T st enc encSt) :
    T (fun g => succs (x g) (st g)) enc encLay := by
  unfold succs
  refine ComputableTidilyInPolyTime.flatMapWithInput hx.snd'.snd'.snd'.fst' ?_
  have hx1 := hx.comp (ComputableTidilyInPolyTime.fst enc encNat)
  have hst1 := hst.comp (ComputableTidilyInPolyTime.fst enc encNat)
  refine ComputableTidilyInPolyTime.flatMapWithInput (rangeB (lenU hx1.snd'.snd'.snd'.fst')) ?_
  exact trL_t (hx1.comp (ComputableTidilyInPolyTime.fst _ _)) (hst1.comp (ComputableTidilyInPolyTime.fst _ _))
    ((ComputableTidilyInPolyTime.snd enc encNat).comp (ComputableTidilyInPolyTime.fst _ _))
    (ComputableTidilyInPolyTime.snd _ _)
end
theorem stepL_p : ComputableInPolyTime (fun p : WIn × List St => stepL p.1 p.2)
    (encPair encW encLay) encLay := by
  unfold stepL
  refine ComputableInPolyTime.eraseDupsByWithInput (r := fun _ a b => keyEq a b) ?_ ?_
  · refine ComputableInPolyTime.of_tidy ?_
    exact ComputableTidilyInPolyTime.flatMapWithInput (ComputableTidilyInPolyTime.snd _ _)
      (succs_t ((ComputableTidilyInPolyTime.fst _ _).comp (ComputableTidilyInPolyTime.fst _ _))
        (ComputableTidilyInPolyTime.snd _ _))
  · unfold keyEq
    exact ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.decide_eq'
      (ComputableTidilyInPolyTime.fst (encPair (encPair encW encLay) encSt) encSt).snd'.fst'
      (ComputableTidilyInPolyTime.snd (encPair (encPair encW encLay) encSt) encSt).fst')
theorem trim_t : ComputableTidilyInPolyTime trim encW encW := by
  unfold trim
  have hx : ComputableTidilyInPolyTime (fun x : WIn => x) encW encW := ComputableTidilyInPolyTime.id'
  exact hx.fst'.prod (hx.snd'.fst'.prod (hx.snd'.snd'.fst'.prod
    ((ComputableTidilyInPolyTime.listTakeWithInput hx.snd'.snd'.snd'.fst'
      (ComputableTidilyInPolyTime.binary_log_two.comp (fuelB hx))).prod hx.snd'.snd'.snd'.snd')))
end CoordBoundaries.Throughput.M2.CW
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2.CW
open Alg
theorem encList_len_le {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ B) : (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith
theorem encList_sublist_le {α : Type} (enc : α ↪ List Bool) {l l' : List α} (h : l'.Sublist l) :
    (encList enc l').length ≤ (encList enc l).length :=
  (h.flatMap (frame ∘ enc)).length_le
theorem encNat_le {a N : ℕ} (h : a ≤ N) : (encNat a).length ≤ N + 1 :=
  le_trans (length_encNat_le_log2 h) (by have := Nat.log2_le_self N; omega)
def LInv (x : WIn) (i : ℕ) (lay : List St) : Prop :=
  (∀ st ∈ lay, Inv (trim x) i st) ∧ (lay.map (·.1)).Nodup
theorem linv_base (x : WIn) : LInv x 0 (init (trim x)) :=
  ⟨inv_init _, by simp [init]⟩
theorem linv_step (x : WIn) (i : ℕ) (lay : List St) (h : LInv x i lay) :
    LInv x (i + 1) (stepL (trim x) lay) := by
  refine ⟨inv_dedup ?_, nodup_keys _⟩
  intro st hst
  obtain ⟨a, ha, ha'⟩ := List.mem_flatMap.1 hst
  exact inv_step (h.1 a ha) ha'
section Size
variable (x : WIn)
theorem len_fuel : x.1 ≤ (encW x).length := by
  have := length_encPair (enc₁ := encUnary) (enc₂ := encPair encNat (encPair encNat
    (encPair (encList encNat) encL))) x
  simp only [encUnary_apply, List.length_replicate] at this
  show x.1 ≤ (encPair encUnary _ x).length
  omega
theorem len_lo : (encNat x.2.1).length ≤ (encW x).length :=
  le_trans (length_le_encPair_left encNat _ x.2)
    (length_le_encPair_right encUnary _ x)
theorem len_l : (encList encNat x.2.2.2.1).length ≤ (encW x).length :=
  le_trans (length_le_encPair_left (encList encNat) encL x.2.2.2)
    (le_trans (length_le_encPair_right encNat _ x.2.2)
      (le_trans (length_le_encPair_right encNat _ x.2) (length_le_encPair_right encUnary _ x)))
theorem trim_l_sub : (trim x).2.2.2.1.Sublist x.2.2.2.1 := List.take_sublist _ _
theorem trim_pow : 2 ^ (trim x).2.2.2.1.length ≤ x.1 + 1 := by
  have h1 : (trim x).2.2.2.1.length ≤ Nat.log 2 x.1 := by
    simp only [trim, List.length_take]; exact min_le_left _ _
  rcases Nat.eq_zero_or_pos x.1 with h0 | h0
  · rw [h0] at h1; simp at h1; rw [h1]; simp
  · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 h0)
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h1
    omega
theorem len_trim_l : (trim x).2.2.2.1.length ≤ (encW x).length :=
  le_trans (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _)
    (le_trans (encList_sublist_le encNat (trim_l_sub x)) (len_l x))
theorem st_size (i : ℕ) (st : St) (hst : Inv (trim x) i st) (hi : i ≤ (trim x).2.2.2.1.length) :
    (encSt st).length ≤ 20 * ((encW x).length + 1) ^ 2 := by
  set X := (encW x).length with hX
  obtain ⟨hE, -, -, hsub, hlen, hi1, ht⟩ := hst
  have hfu := len_fuel x
  have hll := len_trim_l x
  have hlo := len_lo x
  have hlenc : (encList encNat (trim x).2.2.2.1).length ≤ X :=
    le_trans (encList_sublist_le encNat (trim_l_sub x)) (len_l x)
  have hk1 : (encNat st.1.1).length ≤ X + 1 := encNat_le (le_trans hi1 hll)
  have hk2 : (encNat st.1.2.1).length ≤ X + 1 := by
    rcases ht with h | h
    · rw [h]; exact le_trans hlo (Nat.le_succ _)
    · exact encNat_le (le_trans h hfu)
  have hk3 : (encList encNat st.1.2.2).length ≤ X := le_trans (encList_sublist_le encNat hsub) hlenc
  have hkey : (encK st.1).length ≤ 5 * X + 6 := by
    simp only [encK, length_encPair]; omega
  have hent : ∀ e ∈ st.2, (encPair encNat (encPair encNat encNat) e).length ≤ 5 * X + 5 := by
    intro e he
    obtain ⟨h1, h2, -, -, h5, -⟩ := hE e he
    have a1 : (encNat e.1).length ≤ X :=
      le_trans (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) _ _ h1) hlenc
    have a2 : (encNat e.2.1).length ≤ X + 1 := encNat_le (le_trans h2 (le_trans hi1 hll))
    have a3 : (encNat e.2.2).length ≤ X + 1 := by
      refine encNat_le (le_trans ?_ hfu)
      have : dC (trim x) e.1 ≤ x.1 := min_le_right _ _
      omega
    simp only [length_encPair]; omega
  have hsch : (encS st.2).length ≤ X * (2 * (5 * X + 5) + 1) := by
    have := encList_len_le (encPair encNat (encPair encNat encNat)) st.2 (5 * X + 5) hent
    calc (encS st.2).length ≤ st.2.length * (2 * (5 * X + 5) + 1) := this
      _ ≤ X * (2 * (5 * X + 5) + 1) := Nat.mul_le_mul_right _ (by omega)
  have : (encSt st).length = 2 * (encK st.1).length + 1 + (encS st.2).length := length_encPair st
  rw [this]
  nlinarith
theorem lay_card (i : ℕ) (lay : List St) (h : LInv x i lay) :
    lay.length ≤ ((trim x).2.2.2.1.length + 1) * ((x.1 + 2) * (x.1 + 1)) := by
  obtain ⟨hinv, hnd⟩ := h
  set l' := (trim x).2.2.2.1
  let F : Finset Key := (Finset.range (l'.length + 1)) ×ˢ
    ((insert x.2.1 (Finset.range (x.1 + 1))) ×ˢ l'.sublists.toFinset)
  have hsub : (lay.map (·.1)).toFinset ⊆ F := by
    intro k hk
    rw [List.mem_toFinset] at hk
    obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hk
    obtain ⟨-, -, -, hsl, -, hi1, ht⟩ := hinv st hst
    simp only [F, Finset.mem_product, Finset.mem_range, Finset.mem_insert, List.mem_toFinset,
      List.mem_sublists]
    have hl : l'.length = (trim x).2.2.2.1.length := rfl
    refine ⟨by omega, ?_, hsl⟩
    rcases ht with h | h
    · left; simpa [trim] using h
    · right; simp only [trim] at h; omega
  have h1 : lay.length = (lay.map (·.1)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have h2 : F.card ≤ (l'.length + 1) * ((x.1 + 2) * 2 ^ l'.length) := by
    simp only [F, Finset.card_product, Finset.card_range]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
    · exact le_trans (List.toFinset_card_le _) (by simp)
  have h3 := trim_pow x
  calc lay.length ≤ F.card := h1 ▸ Finset.card_le_card hsub
    _ ≤ (l'.length + 1) * ((x.1 + 2) * 2 ^ l'.length) := h2
    _ ≤ (l'.length + 1) * ((x.1 + 2) * (x.1 + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
theorem lay_size (i : ℕ) (lay : List St) (h : LInv x i lay) (hi : i ≤ (trim x).2.2.2.1.length) :
    (encLay lay).length ≤ 1000 * ((encW x).length + 1) ^ 5 := by
  set X := (encW x).length
  have hc := lay_card x i lay h
  have hll := len_trim_l x
  have hfu := len_fuel x
  have hs := encList_len_le encSt lay (20 * (X + 1) ^ 2) (fun st hst => st_size x i st (h.1 st hst) hi)
  have hc' : lay.length ≤ (X + 1) * ((X + 2) * (X + 1)) :=
    le_trans hc (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  calc (encLay lay).length ≤ lay.length * (2 * (20 * (X + 1) ^ 2) + 1) := hs
    _ ≤ ((X + 1) * ((X + 2) * (X + 1))) * (2 * (20 * (X + 1) ^ 2) + 1) := Nat.mul_le_mul_right _ hc'
    _ ≤ ((X + 1) * ((2 * (X + 1)) * (X + 1))) * (41 * (X + 1) ^ 2) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) ?_
        have : 1 ≤ (X + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
    _ = 82 * (X + 1) ^ 5 := by ring
    _ ≤ 1000 * (X + 1) ^ 5 := Nat.mul_le_mul_right _ (by norm_num)
end Size
theorem wit_eq (x : WIn) : wit x =
    (((stepL (trim x))^[(trim x).2.2.2.1.length] (init (trim x))).headD dflt).2 := rfl
theorem init_t : ComputableTidilyInPolyTime (fun x => init (trim x)) encW encLay := by
  unfold init
  refine ComputableTidilyInPolyTime.cons' ?_ (ComputableTidilyInPolyTime.const [])
  refine ComputableTidilyInPolyTime.prod ?_ (ComputableTidilyInPolyTime.const [])
  exact (ComputableTidilyInPolyTime.const 0).prod (trim_t.snd'.fst'.prod
    (ComputableTidilyInPolyTime.const []))
theorem wit_tidy : ComputableTidilyInPolyTime wit encW encS := by
  have hloop := (ComputableTidilyInPolyTime.iterateWith_spec (encIn := encW) (encState := encLay)
    (par := trim) (count := fun x => (trim x).2.2.2.1.length) (init := fun x => init (trim x))
    (step := stepL) trim_t (M1.R1.lenU trim_t.snd'.snd'.snd'.fst') init_t
    stepL_p.tidy LInv linv_base (fun x i st _ h => linv_step x i st h)
    (PolyBounded.of_forall_le 1000 5 (fun _ => le_rfl))
    (fun x i st hi h => lay_size x i st h hi)).1
  have h2 := (ComputableTidilyInPolyTime.listHeadDWithInput dflt hloop).snd'
  simpa only [← wit_eq] using h2
theorem wit_poly : ComputableInPolyTime wit encWitIn encS :=
  ComputableInPolyTime.of_tidy wit_tidy
end CoordBoundaries.Throughput.M2.CW
end


