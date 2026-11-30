-- Prove2me | Definitions.hex_69.hex_dc.Def_CB_14
-- name    : CB_14
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:05:22.458377+00:00
-- url     : https://prove2.me/theorems/69dcb8ff-4007-51a2-8f93-57ec370cc586
-- title:
--   Coordinating Boundaries library, part 14
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.BR.Dec`, `Solutions.BR.Enc`, `Solutions.BR.Tail`, `Solutions.BR.Top` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_13`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_02.hex_8c.Def_KCF_RAM_Emit
import Definitions.hex_a6.hex_b0.Def_CB_13

section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def bval : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bval l
theorem bval_append_single : ∀ (l : List Bool) (b : Bool),
    bval (l ++ [b]) = bval l + (if b then 2 ^ l.length else 0)
  | [], b => by cases b <;> simp [bval]
  | c :: l, b => by
    simp only [List.cons_append, bval, bval_append_single l b, List.length_cons, pow_succ]
    cases b <;> simp <;> ring
theorem bval_lt : ∀ l : List Bool, bval l < 2 ^ l.length
  | [] => by simp [bval]
  | b :: l => by
    have := bval_lt l
    simp only [bval, List.length_cons, pow_succ]
    split <;> omega
theorem bits_pos (n : ℕ) (h : 0 < n) : n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.bit0_bits m (by omega)]; congr 1
    · simp
    · congr 1; omega
  · rw [Nat.bit1_bits]; congr 1
    · simp [Nat.add_mod]
    · congr 1; omega
theorem bval_bits (n : ℕ) : bval n.bits = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bval]
    · rw [bits_pos n hn, bval, ih (n / 2) (by omega)]
      by_cases h : n % 2 = 1 <;> simp [h] <;> omega
def WordAt (σ : ℕ → ℤ) (A : ℕ) (u : List Bool) : Prop :=
  ∀ j (h : j < u.length), σ (A + j) = sc (some u[j])
theorem wordAt_append {σ : ℕ → ℤ} {A : ℕ} {u v : List Bool} :
    WordAt σ A (u ++ v) ↔ WordAt σ A u ∧ WordAt σ (A + u.length) v := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega); rwa [List.getElem_append_left hj] at this
    · have := h (u.length + j) (by simp; omega)
      rw [← Nat.add_assoc] at this
      rw [this]; congr 2; simp [List.getElem_append_right]
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < u.length
    · rw [List.getElem_append_left hj']; exact h1 j hj'
    · have := h2 (j - u.length) (by simp at hj; omega)
      rw [show A + u.length + (j - u.length) = A + j by omega] at this
      rw [this]; congr 2; rw [List.getElem_append_right (by omega)]
theorem wordAt_cons {σ : ℕ → ℤ} {A : ℕ} {b : Bool} {u : List Bool} :
    WordAt σ A (b :: u) ↔ σ A = sc (some b) ∧ WordAt σ (A + 1) u := by
  rw [show b :: u = [b] ++ u from rfl, wordAt_append]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1 0 (by simp), by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun j hj => by simp at hj; subst hj; simpa using h1, by simpa using h2⟩
theorem wordAt_upd {σ : ℕ → ℤ} {A : ℕ} {u : List Bool} (h : WordAt σ A u) (a : ℕ) (v : ℤ)
    (ha : a < A ∨ A + u.length ≤ a) : WordAt (Function.update σ a v) A u := by
  intro j hj
  rw [Function.update_of_ne (by omega)]; exact h j hj
theorem length_frame (u : List Bool) : (frame u).length = 2 * u.length + 1 := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [frame_cons]; simp [ih]; ring
theorem length_encList_cons (z : ℤ) (l : List ℤ) :
    (encList encIntBin (z :: l)).length = (encList encIntBin l).length + 2 * z.natAbs.size + 3 := by
  rw [encList_cons, List.length_append, length_frame, length_encIntBin]; ring
theorem length_le_encList (l : List ℤ) : l.length ≤ (encList encIntBin l).length := by
  induction l with
  | nil => simp
  | cons z l ih => rw [length_encList_cons]; simp; omega
def vRP : ℕ := 33
def vEND : ℕ := 34
def vCNT : ℕ := 35
def vSG : ℕ := 36
def vV : ℕ := 37
def vP2 : ℕ := 38
def vB : ℕ := 19
def bitSt : St := sq [.asg vV (.add (.v vV) (.mul (.sub (.rd (.add (.v vRP) (.c 1))) (.c 1)) (.v vP2))),
  .asg vP2 (.add (.v vP2) (.v vP2)), .asg vRP (.add (.v vRP) (.c 2))]
def innerLoop : St := .loop (.c 2) (.rd (.v vRP)) bitSt
def framePre : St := sq [.asg vSG (.rd (.add (.v vRP) (.c 1))), .asg vRP (.add (.v vRP) (.c 2)),
  .asg vV (.c 0), .asg vP2 (.c 1)]
def framePost : St := sq [.asg vRP (.add (.v vRP) (.c 1)),
  St.ifLe (.c 2) (.v vSG) (.asg vV (.sub (.c 0) (.v vV))), .asg vCNT (.add (.v vCNT) (.c 1)),
  .wr (.add (.v vB) (.v vCNT)) (.v vV)]
def frameSt : St := .seq framePre (.seq innerLoop framePost)
def decInit : St := sq [.asg vRP (.v vOB), .asg vEND (.add (.v vOB) (.v vOC)),
  .asg vB (.add (.v vEND) (.c 1)), .asg vCNT (.c 0)]
def decSt : St := .seq decInit (.seq (.loop (.add (.v vRP) (.c 1)) (.v vEND) frameSt)
  (.wr (.v vB) (.v vCNT)))
def Buf (σ : ℕ → ℤ) (DB : ℕ) (pre : List ℤ) : Prop :=
  ∀ i (h : i < pre.length), σ (DB + 1 + i) = pre[i]
def IInv (E S : ℕ) (pre : List ℤ) (sg : ℕ) (bz : List Bool) (rest : List ℤ) (j : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  ∃ done rem : List Bool, ∃ rp : ℕ, bz = done ++ rem ∧ rem.length = j ∧ σ vRP = rp ∧ 40 ≤ rp ∧
    rp + (frame rem ++ encList encIntBin rest).length = E ∧
    WordAt σ rp (frame rem ++ encList encIntBin rest) ∧ σ vV = bval done ∧
    σ vP2 = ((2 ^ done.length : ℕ) : ℤ) ∧ σ vEND = E ∧ σ vB = E + 1 ∧ σ vCNT = pre.length ∧
    Buf σ (E + 1) pre ∧ σ vSG = sg ∧ bz.length ≤ E ∧ bz.length ≤ S
theorem bitSt_wp {W E S : ℕ} (pre : List ℤ) (sg : ℕ) (bz : List Bool) (rest : List ℤ) (j : ℕ)
    (σ : ℕ → ℤ) (hW : 4 * 2 ^ S + 4 * E + 64 < 2 ^ W) (h : IInv E S pre sg bz rest (j + 1) σ) :
    wp W bitSt (IInv E S pre sg bz rest j) σ := by
  obtain ⟨done, rem, rp, hbz, hlen, hrp, h40, hE, hw, hv, hp2, hend, hb, hcnt, hbuf, hsg, hbzE, hbzS⟩ := h
  obtain ⟨b, rem', rfl⟩ : ∃ b rem', rem = b :: rem' := by
    cases rem with
    | nil => simp at hlen
    | cons b rem' => exact ⟨b, rem', rfl⟩
  rw [frame_cons, List.cons_append, List.cons_append, wordAt_cons, wordAt_cons] at hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  simp only [frame_cons, List.cons_append, List.length_cons, List.length_append] at hE
  have hdl : done.length + 1 ≤ E := by
    have := length_frame rem'
    have : bz.length = done.length + (rem'.length + 1) := by rw [hbz]; simp
    omega
  have hdS : done.length + 1 ≤ S := by
    have : bz.length = done.length + (rem'.length + 1) := by rw [hbz]; simp
    omega
  have hpow : 2 ^ done.length ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (by omega)
  have hbv := bval_lt done
  have hscb := sc_le (some b)
  have hsc1 : 1 ≤ sc (some b) := by cases b <;> simp [sc]
  have hcell : σ (rp + 1) = sc (some b) := hw2
  have hval : ((bval done : ℕ) : ℤ) + ((sc (some b) : ℤ) - 1) * ((2 ^ done.length : ℕ) : ℤ) =
      ((bval (done ++ [b]) : ℕ) : ℤ) := by
    rw [bval_append_single]; cases b <;> simp [sc]
  have hb2 : bval (done ++ [b]) < 2 ^ (done.length + 1) := by
    have := bval_lt (done ++ [b]); simpa using this
  have hpow2 : 2 ^ (done.length + 1) ≤ 2 * 2 ^ S := by
    rw [pow_succ]; omega
  have hmul : (((sc (some b) : ℤ) - 1) * ((2 ^ done.length : ℕ) : ℤ)).natAbs ≤ 2 ^ done.length := by
    cases b <;> simp [sc]
  simp only [vV, vP2, vRP, vEND, vB, vCNT, vSG] at hrp hv hp2 hend hb hcnt hsg
  simp only [bitSt, sq, wp, Ex.ok, Ex.eval, vV, vP2, vRP, Function.update_apply, hrp, hv, hp2,
    show ((rp : ℤ) + 1).toNat = rp + 1 by omega, hcell, hval]
  simp only [Nat.reduceEqDiff, ite_false]
  constructorm* _ ∧ _
  all_goals first
    | omega
    | (norm_num; done)
    | (simp only [Int.natAbs_natCast]; omega)
    | (rw [← Nat.cast_add, Int.natAbs_natCast]; omega)
    | (simp; omega)
    | skip
  have VS : ∀ x, x = vRP ∨ x = vV ∨ x = vP2 ∨ x = vEND ∨ x = vB ∨ x = vCNT ∨ x = vSG → True :=
    fun _ _ => trivial
  clear VS
  refine ⟨done ++ [b], rem', rp + 2, by simp [hbz], by simpa using hlen, by simp [vRP], by omega, ?_, ?_,
    by simp [vV], ?_, by simp [Function.update_apply, vEND, hend], by simp [Function.update_apply, vB, hb],
    by simp [Function.update_apply, vCNT, hcnt], ?_, by simp [Function.update_apply, vSG, hsg], hbzE, hbzS⟩
  · rw [List.length_append]; omega
  · refine wordAt_upd (wordAt_upd (wordAt_upd ?_ _ _ (by omega)) _ _ (by omega)) _ _ (by omega)
    rw [show rp + 2 = rp + 1 + 1 by omega]; exact hw3
  · simp [vP2]; push_cast; ring
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hbuf i hi
def OInv (E : ℕ) (L : List ℤ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ pre rest : List ℤ, ∃ rp : ℕ, L = pre ++ rest ∧ rest.length = j ∧ σ vRP = rp ∧ 40 ≤ rp ∧
    rp + (encList encIntBin rest).length = E ∧ WordAt σ rp (encList encIntBin rest) ∧
    σ vEND = E ∧ σ vB = E + 1 ∧ σ vCNT = pre.length ∧ Buf σ (E + 1) pre
def OSpec (E : ℕ) (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (rp : ℕ) (σ : ℕ → ℤ) : Prop :=
  L = pre ++ z :: rest ∧ σ vRP = rp ∧ 40 ≤ rp ∧ rp + (encList encIntBin (z :: rest)).length = E ∧
    WordAt σ rp (encList encIntBin (z :: rest)) ∧ σ vEND = E ∧ σ vB = E + 1 ∧
    σ vCNT = pre.length ∧ Buf σ (E + 1) pre
theorem framePre_wp {W E S : ℕ} (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (rp : ℕ) (σ : ℕ → ℤ)
    (hW : 4 * 2 ^ S + 4 * E + 64 < 2 ^ W) (hzS : z.natAbs.size ≤ S) (h : OSpec E L pre z rest rp σ) :
    wp W framePre (IInv E S pre (sc (some (decide (z < 0)))) z.natAbs.bits rest z.natAbs.bits.length) σ := by
  obtain ⟨hL, hrp, h40, hE, hw, hend, hb, hcnt, hbuf⟩ := h
  rw [encList_cons, encIntBin_apply, frame_cons] at hw hE
  simp only [List.cons_append, List.length_cons] at hE
  rw [List.cons_append, List.cons_append, wordAt_cons, wordAt_cons] at hw
  obtain ⟨_, hw2, hw3⟩ := hw
  have hfl := length_frame z.natAbs.bits
  simp only [List.length_append] at hE
  simp only [vV, vP2, vRP, vEND, vB, vCNT, vSG] at hrp hend hb hcnt
  have hsc := sc_le (some (decide (z < 0)))
  simp only [framePre, sq, wp, Ex.ok, Ex.eval, vV, vP2, vRP, vSG, Function.update_apply, hrp,
    show ((rp : ℤ) + 1).toNat = rp + 1 by omega, hw2]
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  constructorm* _ ∧ _
  all_goals first
    | omega
    | (norm_num; done)
    | (simp only [Int.natAbs_natCast]; omega)
    | (simp; omega)
    | skip
  refine ⟨[], z.natAbs.bits, rp + 2, by simp, rfl, by simp [vRP], by omega, ?_, ?_,
    by simp [vV, bval], by simp [vP2], by simp [Function.update_apply, vEND, hend],
    by simp [Function.update_apply, vB, hb], by simp [Function.update_apply, vCNT, hcnt], ?_,
    by simp [vSG], by omega, by rw [Nat.size_eq_bits_len]; exact hzS⟩
  · rw [List.length_append]; omega
  · refine wordAt_upd (wordAt_upd (wordAt_upd (wordAt_upd ?_ _ _ (by omega)) _ _ (by omega)) _ _
      (by omega)) _ _ (by omega)
    rw [show rp + 2 = rp + 1 + 1 by omega]; exact hw3
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hbuf i hi
theorem post_oinv {E : ℕ} (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (rp : ℕ) (σ1 : ℕ → ℤ)
    (hL : L = pre ++ z :: rest) (h40 : 40 ≤ rp) (hE : rp + 1 + (encList encIntBin rest).length = E)
    (h33 : σ1 33 = rp + 1) (h34 : σ1 34 = E) (h19 : σ1 19 = E + 1) (h35 : σ1 35 = pre.length + 1)
    (hw : WordAt σ1 (rp + 1) (encList encIntBin rest)) (hbuf : Buf σ1 (E + 1) pre) (v : ℤ)
    (hv : v = z) :
    OInv E L rest.length (Function.update σ1 (((E : ℤ) + 1 + ((pre.length : ℤ) + 1)).toNat) v) := by
  have hA : (((E : ℤ) + 1 + ((pre.length : ℤ) + 1)).toNat) = E + 1 + 1 + pre.length := by omega
  rw [hA]
  refine ⟨pre ++ [z], rest, rp + 1, by simp [hL], rfl, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vRP]; rw [Function.update_of_ne (by omega)]; exact_mod_cast h33
  · exact wordAt_upd hw _ _ (by omega)
  · simp only [vEND]; rw [Function.update_of_ne (by omega)]; exact h34
  · simp only [vB]; rw [Function.update_of_ne (by omega)]; exact h19
  · simp only [vCNT]; rw [Function.update_of_ne (by omega)]; simp [h35]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hip : i < pre.length
    · rw [Function.update_of_ne (by omega), hbuf i hip, List.getElem_append_left hip]
    · have : i = pre.length := by omega
      subst this
      rw [show E + 1 + 1 + pre.length = E + 1 + 1 + pre.length from rfl, Function.update_self]
      simp [hv]
theorem framePost_wp {W E S : ℕ} (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (σ : ℕ → ℤ)
    (hW : 4 * 2 ^ S + 4 * E + 64 < 2 ^ W) (hL : L = pre ++ z :: rest) (hLE : L.length ≤ E)
    (h : IInv E S pre (sc (some (decide (z < 0)))) z.natAbs.bits rest 0 σ) :
    wp W framePost (OInv E L rest.length) σ := by
  obtain ⟨done, rem, rp, hbz, hlen, hrp, h40, hE, hw, hv, hp2, hend, hb, hcnt, hbuf, hsg, hbzE, hbzS⟩ := h
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  rw [List.append_nil] at hbz
  rw [← hbz, bval_bits] at hv
  rw [frame_nil, List.singleton_append, wordAt_cons] at hw
  obtain ⟨_, hw2⟩ := hw
  simp only [frame_nil, List.singleton_append, List.length_cons] at hE
  have hzE : z.natAbs ≤ 2 ^ S := by
    have := Nat.lt_two_pow_self (n := z.natAbs)
    have h1 : z.natAbs.size ≤ S := by rw [← Nat.size_eq_bits_len]; exact hbzS
    have := Nat.lt_size_self z.natAbs
    have : 2 ^ z.natAbs.size ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) h1
    omega
  have hpl : pre.length + 1 ≤ E := by
    rw [hL] at hLE; simp at hLE; omega
  simp only [vV, vP2, vRP, vEND, vB, vCNT, vSG] at hrp hend hb hcnt hsg hv
  by_cases hz : z < 0
  · have hsg2 : σ 36 = 2 := by rw [hsg]; simp [hz, sc]
    simp only [framePost, sq, St.ifLe, wp, Ex.ok, Ex.eval, vV, vP2, vRP, vSG, vCNT, vB,
      Function.update_apply, hrp, hsg2, hv, hcnt, hb]
    simp only [Nat.reduceEqDiff, ite_false, ite_true, le_refl, true_implies, not_true_eq_false,
      false_implies, and_true]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (norm_num; done)
      | (simp only [Int.natAbs_natCast]; omega)
      | (simp; omega)
      | skip
    refine post_oinv L pre z rest rp _ hL h40 (by omega) (by simp) (by simp [hend]) (by simp [hb])
      (by simp) ?_ ?_ _ (by omega)
    · refine wordAt_upd (wordAt_upd (wordAt_upd hw2 _ _ (by omega)) _ _ (by omega)) _ _ (by omega)
    · intro i hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hbuf i hi
  · have hsg1 : σ 36 = 1 := by rw [hsg]; simp [hz, sc]
    simp only [framePost, sq, St.ifLe, wp, Ex.ok, Ex.eval, vV, vRP, vSG, vCNT, vB,
      Function.update_apply, hrp, hsg1, hv, hcnt, hb]
    simp only [Nat.reduceEqDiff, ite_false, ite_true, le_refl, true_implies, not_true_eq_false,
      false_implies, and_true, show ¬ ((2 : ℤ) ≤ 1) by norm_num, true_and, not_false_eq_true]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (norm_num; done)
      | (simp only [Int.natAbs_natCast]; omega)
      | (simp; omega)
      | skip
    refine post_oinv L pre z rest rp _ hL h40 (by omega) (by simp) (by simp [hend]) (by simp [hb])
      (by simp) ?_ ?_ _ (by omega)
    · refine wordAt_upd (wordAt_upd hw2 _ _ (by omega)) _ _ (by omega)
    · intro i hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hbuf i hi
theorem SHT_exists_pre {W : ℕ} {α : Type*} {s : St} {P : α → (ℕ → ℤ) → Prop}
    {Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : ∀ x, SHT W s (P x) Q T) : SHT W s (fun σ => ∃ x, P x σ) Q T :=
  fun σ ⟨x, hx⟩ => h x σ hx
theorem SHT_false {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : ∀ σ, ¬ P σ) :
    SHT W s P Q T := fun σ hσ => absurd hσ (h σ)
def frameCost (E : ℕ) : ℕ :=
  framePre.cost + ((Ex.c 2).size + (Ex.rd (.v vRP)).size +
    (E * (bitSt.cost + ((Ex.c 2).size + (Ex.rd (.v vRP)).size) + 2) + 2) + framePost.cost)
theorem dok_bitSt : bitSt.dok = true := by decide
theorem dok_framePre : framePre.dok = true := by decide
theorem dok_framePost : framePost.dok = true := by decide
theorem frame_sht {W E S : ℕ} (L : List ℤ) (hW : 4 * 2 ^ S + 4 * E + 64 < 2 ^ W)
    (hSL : ∀ z ∈ L, z.natAbs.size ≤ S) (hLE : L.length ≤ E) (j : ℕ) :
    SHT W frameSt (OInv E L (j + 1)) (OInv E L j) (frameCost E) := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have h2W : 2 < 2 ^ W := by omega
  have key : ∀ x : List ℤ × ℤ × List ℤ × ℕ, x.2.2.1.length = j →
      SHT W frameSt (OSpec E L x.1 x.2.1 x.2.2.1 x.2.2.2) (OInv E L j) (frameCost E) := by
    rintro ⟨pre, z, rest, rp⟩ hj
    simp only at hj ⊢
    by_cases hEq : rp + (encList encIntBin (z :: rest)).length = E
    swap
    · exact SHT_false (fun σ h => hEq h.2.2.2.1)
    by_cases hLeq : L = pre ++ z :: rest
    swap
    · exact SHT_false (fun σ h => hLeq h.1)
    have hbzE : z.natAbs.bits.length ≤ E := by
      rw [encList_cons, List.length_append, length_frame, length_encIntBin] at hEq
      rw [Nat.size_eq_bits_len]; omega
    have h1 : SHT W framePre (OSpec E L pre z rest rp)
        (IInv E S pre (sc (some (decide (z < 0)))) z.natAbs.bits rest z.natAbs.bits.length)
        framePre.cost := SHT.of_wp dok_framePre (fun σ h => framePre_wp L pre z rest rp σ hW (hSL z (by rw [hLeq]; simp)) h) le_rfl
    have h2 := SHT.loop (W := W) (a := .c 2) (b := .rd (.v vRP)) (s := bitSt)
      (IInv E S pre (sc (some (decide (z < 0)))) z.natAbs.bits rest) (Tb := bitSt.cost)
      (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun k σ h => by
        obtain ⟨_, _, rp', _, _, hrp, h40, _⟩ := h
        exact ⟨by simp only [Ex.ok]; simpa using h2W, by simp only [Ex.ok, Ex.eval, hrp]; simp [vRP]; omega⟩)
      (fun σ h => by
        obtain ⟨done, rem, rp', _, hlen, hrp, h40, _, hw, _⟩ := h
        rw [List.length_eq_zero_iff] at hlen; subst hlen
        rw [frame_nil, List.singleton_append, wordAt_cons] at hw
        simp only [Ex.eval, hrp, Int.toNat_natCast, hw.1]; simp [sc])
      (fun k σ h => by
        obtain ⟨done, rem, rp', _, hlen, hrp, h40, _, hw, _⟩ := h
        obtain ⟨b, rem', rfl⟩ : ∃ b rem', rem = b :: rem' := by
          cases rem with
          | nil => simp at hlen
          | cons b rem' => exact ⟨b, rem', rfl⟩
        rw [frame_cons, List.cons_append, wordAt_cons] at hw
        simp only [Ex.eval, hrp, Int.toNat_natCast, hw.1]; simp [sc])
      (fun k => SHT.of_wp dok_bitSt (fun σ h => bitSt_wp pre _ _ rest k σ hW h) le_rfl)
      z.natAbs.bits.length
    have h3 : SHT W framePost (IInv E S pre (sc (some (decide (z < 0)))) z.natAbs.bits rest 0)
        (OInv E L j) framePost.cost := SHT.of_wp dok_framePost (fun σ h => by
          rw [← hj]
          exact framePost_wp L pre z rest σ hW hLeq hLE h) le_rfl
    refine (h1.seq (h2.seq h3)).mono (fun _ h => h) (fun _ h => h) ?_
    unfold frameCost
    have := Nat.mul_le_mul_right (bitSt.cost + ((Ex.c 2).size + (Ex.rd (.v vRP)).size) + 2) hbzE
    omega
  refine (SHT_exists_pre (P := fun (x : List ℤ × ℤ × List ℤ × ℕ) σ => x.2.2.1.length = j ∧
    OSpec E L x.1 x.2.1 x.2.2.1 x.2.2.2 σ) (fun x => ?_)).mono ?_ (fun _ h => h) le_rfl
  · by_cases hx : x.2.2.1.length = j
    · exact (key x hx).mono (fun σ h => h.2) (fun _ h => h) le_rfl
    · exact SHT_false (fun σ h => hx h.1)
  · rintro σ ⟨pre, rest, rp, hL, hlen, hrp, h40, hE, hw, hend, hb, hcnt, hbuf⟩
    obtain ⟨z, rest', rfl⟩ : ∃ z rest', rest = z :: rest' := by
      cases rest with
      | nil => simp at hlen
      | cons z rest' => exact ⟨z, rest', rfl⟩
    exact ⟨(pre, z, rest', rp), by simpa using hlen, hL, hrp, h40, hE, hw, hend, hb, hcnt, hbuf⟩
def PostB (W : ℕ) (out : List ℤ) (σ : ℕ → ℤ) : Prop :=
  ∃ B : ℕ, σ 19 = B ∧ out.length < B ∧ 16 ≤ B ∧ 2 * B + 16 < 2 ^ W ∧ σ B = out.length ∧
    ∀ i, i < out.length → σ (B + 1 + i) = out.getD i 0
def DecPre (OB : ℕ) (out : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ vOB = OB ∧ σ vOC = out.length ∧ WordAt σ OB out ∧ 40 ≤ OB
def decLoop : St := .loop (.add (.v vRP) (.c 1)) (.v vEND) frameSt
def decCost (E n : ℕ) : ℕ :=
  decInit.cost + ((Ex.add (.v vRP) (.c 1)).size + (Ex.v vEND).size +
    (n * (frameCost E + ((Ex.add (.v vRP) (.c 1)).size + (Ex.v vEND).size) + 2) + 2) +
    ((Ex.v vB).size + (Ex.v vCNT).size + 1))
theorem dok_decInit : decInit.dok = true := by decide
theorem decSt_shtS {W S : ℕ} (L : List ℤ) (OB : ℕ) (hSL : ∀ z ∈ L, z.natAbs.size ≤ S)
    (hW : 4 * 2 ^ S + 4 * (OB + (encList encIntBin L).length) + 64
      < 2 ^ W) :
    SHT W decSt (DecPre OB (encList encIntBin L)) (PostB W L)
      (decCost (OB + (encList encIntBin L).length) L.length) := by
  set E := OB + (encList encIntBin L).length with hEdef
  have hLE : L.length ≤ E := by have := length_le_encList L; omega
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have h1 : SHT W decInit (DecPre OB (encList encIntBin L)) (OInv E L L.length) decInit.cost := by
    refine SHT.of_wp dok_decInit (fun σ h => ?_) le_rfl
    obtain ⟨hob, hoc, hw, h40⟩ := h
    simp only [vOB, vOC] at hob hoc
    simp only [decInit, sq, wp, Ex.ok, Ex.eval, vRP, vEND, vB, vCNT, vOB, vOC,
      Function.update_apply, hob, hoc]
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (norm_num; done)
      | (simp only [Int.natAbs_natCast]; omega)
      | (simp; omega)
      | skip
    refine ⟨[], L, OB, by simp, rfl, by simp [vRP], h40, by omega, ?_, by simp [vEND, hEdef],
      by simp [vB, hEdef],
      by simp [vCNT], fun i hi => by simp at hi⟩
    refine wordAt_upd (wordAt_upd (wordAt_upd (wordAt_upd hw _ _ (by omega)) _ _ (by omega)) _ _
      (by omega)) _ _ (by omega)
  have h2 := SHT.loop (W := W) (a := .add (.v vRP) (.c 1)) (b := .v vEND) (s := frameSt)
    (OInv E L) (Tb := frameCost E) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun k σ h => by
      obtain ⟨_, _, rp, _, _, hrp, h40, hE, _⟩ := h
      exact ⟨⟨by simp [Ex.ok, vRP], by simp only [Ex.ok]; simpa using hW0, by
        simp only [Ex.eval, hrp]; omega⟩, by simp [Ex.ok, vEND]⟩)
    (fun σ h => by
      obtain ⟨_, rest, rp, _, hlen, hrp, h40, hE, _, hend, _⟩ := h
      rw [List.length_eq_zero_iff] at hlen; subst hlen
      simp only [Ex.eval, hrp, hend]; simp at hE; omega)
    (fun k σ h => by
      obtain ⟨_, rest, rp, _, hlen, hrp, h40, hE, _, hend, _⟩ := h
      obtain ⟨z, rest', rfl⟩ : ∃ z rest', rest = z :: rest' := by
        cases rest with
        | nil => simp at hlen
        | cons z rest' => exact ⟨z, rest', rfl⟩
      rw [length_encList_cons] at hE
      simp only [Ex.eval, hrp, hend]; omega)
    (fun k => frame_sht L (by omega) hSL hLE k) L.length
  have h3 : SHT W (.wr (.v vB) (.v vCNT)) (OInv E L 0) (PostB W L)
      ((Ex.v vB).size + (Ex.v vCNT).size + 1) := by
    refine SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ h => ?_)
    obtain ⟨pre, rest, rp, hL, hlen, hrp, h40, hE, _, hend, hb, hcnt, hbuf⟩ := h
    rw [List.length_eq_zero_iff] at hlen; subst hlen
    rw [List.append_nil] at hL; subst hL
    simp only [Ex.ok, Ex.eval, hb, hcnt]
    refine ⟨by simp [vB], by simp [vCNT], by omega, ⟨E + 1, ?_, by omega, by omega, by omega, ?_, ?_⟩⟩
    · rw [Function.update_of_ne (by omega)]; have : σ 19 = (E : ℤ) + 1 := hb
      rw [this]; push_cast; ring
    · rw [show ((E : ℤ) + 1).toNat = E + 1 by omega, Function.update_self]
    · intro i hi
      rw [show ((E : ℤ) + 1).toNat = E + 1 by omega, Function.update_of_ne (by omega), hbuf i hi,
        List.getD_eq_getElem _ _ hi]
  exact (h1.seq (h2.seq h3)).mono (fun _ h => h) (fun _ h => h) (by unfold decCost; omega)
theorem size_le_encList_of_mem : ∀ (L : List ℤ) (z : ℤ), z ∈ L →
    z.natAbs.size ≤ (encList encIntBin L).length
  | [], _, h => by simp at h
  | a :: l, z, h => by
    rw [length_encList_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := size_le_encList_of_mem l z h; omega
theorem decSt_sht {W : ℕ} (L : List ℤ) (OB : ℕ)
    (hW : 4 * 2 ^ (OB + (encList encIntBin L).length) + 4 * (OB + (encList encIntBin L).length) + 64
      < 2 ^ W) :
    SHT W decSt (DecPre OB (encList encIntBin L)) (PostB W L)
      (decCost (OB + (encList encIntBin L).length) L.length) :=
  decSt_shtS L OB (fun z hz => by have := size_le_encList_of_mem L z hz; omega) hW
end TM2RAM
end
section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def vJ : ℕ := 40
def vP : ℕ := 41
def vZv : ℕ := 42
def vA : ℕ := 43
def WD (fr : Bool) (w : List Bool) : List Bool := if fr then w.flatMap (fun b => [true, b]) else w
@[simp] theorem WD_nil (fr : Bool) : WD fr [] = [] := by cases fr <;> rfl
theorem WD_append (fr : Bool) (u v : List Bool) : WD fr (u ++ v) = WD fr u ++ WD fr v := by
  cases fr <;> simp [WD]
theorem WD_cons (fr : Bool) (b : Bool) (u : List Bool) : WD fr (b :: u) = WD fr [b] ++ WD fr u := by
  rw [← WD_append]; rfl
theorem length_WD (fr : Bool) (w : List Bool) : (WD fr w).length ≤ 2 * w.length := by
  cases fr
  · simp [WD]; omega
  · simp only [WD, if_true]
    induction w with
    | nil => simp
    | cons b w ih => simp at ih ⊢; omega
def emit1 (e : Ex) : St := .seq (.wr (.v vP) e) (.asg vP (.add (.v vP) (.c 1)))
def emitS (fr : Bool) (e : Ex) : St := if fr then .seq (emit1 (.c 2)) (emit1 e) else emit1 e
def WS (IW : ℕ) (acc : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ vIW = IW ∧ σ vP = IW + 1 + acc.length ∧ σ IW = 0 ∧ WordAt σ (IW + 1) acc ∧
    ∀ a, IW + 1 + acc.length ≤ a → σ a = 0
theorem emit1_wp {W IW : ℕ} {acc : List Bool} {σ : ℕ → ℤ} (e : Ex) (b : Bool)
    (hWS : WS IW acc σ) (hIW : 50 ≤ IW) (hok : e.ok W σ) (hev : e.eval σ = sc (some b))
    (hW : IW + 2 + acc.length < 2 ^ W) (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', WS IW (acc ++ [b]) σ' → (∀ a, a < IW → a ≠ vP → σ' a = σ a) → R σ') :
    wp W (emit1 e) R σ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hWS
  simp only [emit1, wp, Ex.ok, Ex.eval, h2, hev]
  have hA : ((IW : ℤ) + 1 + (acc.length : ℤ)).toNat = IW + 1 + acc.length := by omega
  rw [hA]
  refine ⟨by simp [vP], hok, by omega, ?_⟩
  rw [Function.update_of_ne (show vP ≠ IW + 1 + acc.length by simp [vP]; omega), h2]
  refine ⟨by simp [vP], ⟨by simp [vP], by simp only [Int.natAbs_one]; omega, by omega⟩, ?_⟩
  apply hR
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by simp [vP, vIW]), Function.update_of_ne (by simp [vIW]; omega)]
      exact h1
    · simp; ring
    · rw [Function.update_of_ne (by simp [vP]; omega), Function.update_of_ne (by omega)]; exact h3
    · rw [wordAt_append]
      refine ⟨?_, ?_⟩
      · refine wordAt_upd (wordAt_upd h4 _ _ (by omega)) _ _ (by simp [vP]; omega)
      · intro j hj
        simp at hj; subst hj
        rw [Function.update_of_ne (by simp [vP]; omega)]; simp
    · intro a ha
      simp at ha
      rw [Function.update_of_ne (by simp [vP]; omega), Function.update_of_ne (by omega)]
      exact h5 a (by omega)
  · intro a ha hne
    rw [Function.update_of_ne hne, Function.update_of_ne (by omega)]
theorem emitS_wp {W IW : ℕ} {acc : List Bool} {σ : ℕ → ℤ} (fr : Bool) (e : Ex) (b : Bool)
    (hWS : WS IW acc σ) (hIW : 50 ≤ IW) (hok : e.ok W σ) (hev : e.eval σ = sc (some b))
    (he : ∀ σ', (∀ a, a < IW → a ≠ vP → σ' a = σ a) → e.ok W σ' ∧ e.eval σ' = e.eval σ)
    (hW : IW + 3 + acc.length < 2 ^ W) (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', WS IW (acc ++ WD fr [b]) σ' → (∀ a, a < IW → a ≠ vP → σ' a = σ a) → R σ') :
    wp W (emitS fr e) R σ := by
  cases fr
  · simp only [emitS, Bool.false_eq_true, if_false]
    exact emit1_wp e b hWS hIW hok hev (by omega) R (fun σ' h1 h2 => hR σ' (by simpa [WD] using h1) h2)
  · simp only [emitS, if_true, wp]
    refine emit1_wp (.c 2) true hWS hIW (by simp [Ex.ok]; omega) (by simp [Ex.eval, sc]) (by omega) _
      (fun σ1 h1 h1' => ?_)
    obtain ⟨hok', hev'⟩ := he σ1 h1'
    refine emit1_wp e b h1 hIW hok' (by rw [hev', hev]) (by simp; omega) R (fun σ2 h2 h2' => ?_)
    refine hR σ2 (by simpa [WD] using h2) (fun a ha hne => by rw [h2' a ha hne, h1' a ha hne])
def bitEmit (fr : Bool) : St :=
  sq [emitS fr (.c 2), emitS fr (.add (.mod (.v vA) (.c 2)) (.c 1)), .asg vA (.div (.v vA) (.c 2))]
def BInv (fr : Bool) (IW : ℕ) (T : List Bool) (σ0 : ℕ → ℤ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ a : ℕ, ∃ acc : List Bool, a.bits.length = j ∧ σ vA = a ∧ WS IW acc σ ∧
    acc ++ WD fr (a.bits.flatMap (fun b => [true, b])) = T ∧
    ∀ x, x < IW → x ≠ vP → x ≠ vA → σ x = σ0 x
theorem bitEmit_wp {W IW : ℕ} (fr : Bool) (T : List Bool) (σ0 : ℕ → ℤ) (j : ℕ) (σ : ℕ → ℤ)
    (hIW : 50 ≤ IW) (hW : IW + 3 + T.length + 2 ^ (j + 1) < 2 ^ W) (h : BInv fr IW T σ0 (j + 1) σ) :
    wp W (bitEmit fr) (BInv fr IW T σ0 j) σ := by
  obtain ⟨a, acc, hlen, hA, hWS, hT, hag⟩ := h
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hlen
    · exact h
  have hbits := bits_pos a ha
  have hlen' : (a / 2).bits.length = j := by rw [hbits] at hlen; simpa using hlen
  have ha2 : a < 2 ^ (j + 1) := by
    have := Nat.lt_size_self a; rw [Nat.size_eq_bits_len] at hlen; rw [hlen] at this; exact this
  have hTlen : acc.length + 3 ≤ T.length + 3 := by rw [← hT]; simp
  simp only [bitEmit, sq, wp]
  have hW2 : a < 2 ^ W := by omega
  refine emitS_wp fr (.c 2) true hWS hIW (by simp [Ex.ok]; omega) (by simp [Ex.eval, sc])
    (fun σ' _ => ⟨by simp [Ex.ok]; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have hA1 : σ1 vA = a := by rw [h1' vA (by simp [vA]; omega) (by simp [vA, vP]), hA]
  have hmod : a % 2 + 1 = sc (some (decide (a % 2 = 1))) := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, sc]
  have hacc1 : (acc ++ WD fr [true]).length + 3 ≤ T.length + 3 := by
    rw [← hT, hbits]; simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_append]
    rw [show (true :: decide (a % 2 = 1) :: (a / 2).bits.flatMap fun b => [true, b]) =
      [true] ++ ([decide (a % 2 = 1)] ++ (a / 2).bits.flatMap fun b => [true, b]) by rfl,
      WD_append, WD_append]; simp <;> omega
  refine emitS_wp fr _ (decide (a % 2 = 1)) h1 hIW ?_ ?_ ?_ (by omega) _ (fun σ2 h2 h2' => ?_)
  · simp only [Ex.ok, Ex.eval, hA1]
    refine ⟨⟨by simp [vA], by show 2 < 2 ^ W; omega, ?_⟩, by show 1 < 2 ^ W; omega, ?_⟩
    · have : ((a : ℤ) % 2).natAbs ≤ 1 := by omega
      omega
    · omega
  · simp only [Ex.eval, hA1]; rw [← hmod]; push_cast; omega
  · intro σ' h'
    have : σ' vA = σ1 vA := h' vA (by simp [vA]; omega) (by simp [vA, vP])
    simp only [Ex.ok, Ex.eval, this]
    simp only [hA1]
    exact ⟨⟨⟨by simp [vA], by show 2 < 2 ^ W; omega, by omega⟩, by show 1 < 2 ^ W; omega, by omega⟩, trivial⟩
  have hA2 : σ2 vA = a := by rw [h2' vA (by simp [vA]; omega) (by simp [vA, vP]), hA1]
  simp only [Ex.ok, Ex.eval, hA2]
  refine ⟨by simp [vA], ⟨by simp [vA], by show 2 < 2 ^ W; omega, by omega⟩, ?_⟩
  refine ⟨a / 2, acc ++ WD fr [true] ++ WD fr [decide (a % 2 = 1)], hlen', ?_, ?_, ?_, ?_⟩
  · rw [Function.update_self]; push_cast; omega
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by simp [vA, vIW])]; exact g1
    · rw [Function.update_of_ne (by simp [vA, vP])]; exact g2
    · rw [Function.update_of_ne (by simp [vA]; omega)]; exact g3
    · exact wordAt_upd g4 _ _ (by simp [vA]; omega)
    · intro x hx; rw [Function.update_of_ne (by simp [vA]; omega)]; exact g5 x hx
  · rw [← hT, hbits]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]
    rw [show (true :: decide (a % 2 = 1) :: (a / 2).bits.flatMap fun b => [true, b]) =
      [true] ++ ([decide (a % 2 = 1)] ++ (a / 2).bits.flatMap fun b => [true, b]) by rfl,
      WD_append, WD_append]
  · intro x hx h1x h2x
    rw [Function.update_of_ne h2x, h2' x hx h1x, h1' x hx h1x]
    exact hag x hx h1x h2x
theorem WS_upd {IW : ℕ} {acc : List Bool} {σ : ℕ → ℤ} (h : WS IW acc σ) (x : ℕ) (v : ℤ)
    (hx : x < IW) (h1 : x ≠ vIW) (h2 : x ≠ vP) : WS IW acc (Function.update σ x v) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  refine ⟨?_, ?_, ?_, wordAt_upd g4 _ _ (by omega), ?_⟩
  · rw [Function.update_of_ne (Ne.symm h1)]; exact g1
  · rw [Function.update_of_ne (Ne.symm h2)]; exact g2
  · rw [Function.update_of_ne (by omega)]; exact g3
  · intro a ha; rw [Function.update_of_ne (by omega)]; exact g5 a ha
theorem encList_append (u v : List ℤ) :
    encList encIntBin (u ++ v) = encList encIntBin u ++ encList encIntBin v := by
  induction u with
  | nil => simp
  | cons z u ih => rw [List.cons_append, encList_cons, encList_cons, ih, List.append_assoc]
theorem encList_take_succ (I : List ℤ) (m : ℕ) (h : m < I.length) :
    encList encIntBin (I.take (m + 1)) =
      encList encIntBin (I.take m) ++ frame (encIntBin (I.getD m 0)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, encList_append,
    encList_cons, encList_nil, List.append_nil, List.getD_eq_getElem _ _ h]
theorem length_encList_take (I : List ℤ) (m : ℕ) :
    (encList encIntBin (I.take m)).length ≤ (encList encIntBin I).length := by
  conv_rhs => rw [← List.take_append_drop m I]
  rw [encList_append, List.length_append]; omega
theorem getD_mem (I : List ℤ) (m : ℕ) (h : m < I.length) : I.getD m 0 ∈ I := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem natAbs_lt_bitSize (I : List ℤ) (z : ℤ) (hz : z ∈ I) : z.natAbs < 2 ^ bitSize I :=
  lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num)
    (size_le_bitSize_of_mem I z hz))
def Tm (fr : Bool) (I : List ℤ) (m : ℕ) : List Bool :=
  WD fr (encList encIntBin (I.take m)) ++ WD fr [true] ++ WD fr [decide (I.getD m 0 < 0)] ++
    WD fr ((I.getD m 0).natAbs.bits.flatMap fun b => [true, b])
theorem Tm_false (fr : Bool) (I : List ℤ) (m : ℕ) (h : m < I.length) :
    Tm fr I m ++ WD fr [false] = WD fr (encList encIntBin (I.take (m + 1))) := by
  rw [encList_take_succ I m h, Tm]
  cases fr <;> simp [WD, frame]
theorem length_Tm (fr : Bool) (I : List ℤ) (m : ℕ) (h : m < I.length) :
    (Tm fr I m).length + 1 ≤ 2 * (encList encIntBin I).length := by
  have h1 := congrArg List.length (Tm_false fr I m h)
  have h2 := length_WD fr (encList encIntBin (I.take (m + 1)))
  have h3 := length_encList_take I (m + 1)
  have h4 : 1 ≤ (WD fr [false]).length := by cases fr <;> simp [WD]
  rw [List.length_append] at h1; omega
variable {S : ℕ}
def ECtx (W S : ℕ) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ) : Prop :=
  σ0 16 = I.length ∧ σ0 17 = inB ∧ (∀ j, j < I.length → σ0 (inB + j) = I.getD j 0) ∧
    50 ≤ inB ∧ inB + I.length ≤ IW ∧
    IW + 8 + 2 * (encList encIntBin I).length + 2 ^ (S + 1) < 2 ^ W ∧ ∀ z ∈ I, z.natAbs.size ≤ S
def Agr (IW : ℕ) (σ0 σ : ℕ → ℤ) : Prop :=
  ∀ x, x < IW → x ≠ vP → x ≠ vJ → x ≠ vZv → x ≠ vA → x ≠ vIW → σ x = σ0 x
def EInv (fr : Bool) (IW : ℕ) (I : List ℤ) (σ0 : ℕ → ℤ) (k : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ m, m + k = I.length ∧ σ vJ = m ∧ WS IW (WD fr (encList encIntBin (I.take m))) σ ∧ Agr IW σ0 σ
def intHead (fr : Bool) : St :=
  sq [.asg vZv (.rd (.add (.v 17) (.v vJ))), emitS fr (.c 2),
    .ite (.v vZv) (.c (-1)) (emitS fr (.c 2)) (emitS fr (.c 1)),
    .ite (.v vZv) (.c (-1)) (.asg vA (.sub (.c 0) (.v vZv))) (.asg vA (.v vZv))]
def bitLoop (fr : Bool) : St := .loop (.c 1) (.v vA) (bitEmit fr)
def intTail (fr : Bool) : St := sq [emitS fr (.c 1), .asg vJ (.add (.v vJ) (.c 1))]
def intSt (fr : Bool) : St := .seq (intHead fr) (.seq (bitLoop fr) (intTail fr))
def HMid (IW : ℕ) (I : List ℤ) (σ0 : ℕ → ℤ) (k m : ℕ) (σh : ℕ → ℤ) : Prop :=
  m + (k + 1) = I.length ∧ σh vJ = m ∧ Agr IW σ0 σh
theorem intHead_wp {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W S I inB IW σ0) (k : ℕ) (σ : ℕ → ℤ) (h : EInv fr IW I σ0 (k + 1) σ) :
    wp W (intHead fr) (fun σ' => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
      BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ') σ := by
  obtain ⟨h16, h17, hin, hinB, hIB, hW, hS⟩ := hC
  obtain ⟨m, hmk, hJ, hWS, hag⟩ := h
  have hm : m < I.length := by omega
  obtain ⟨z, hz⟩ : ∃ z, z = I.getD m 0 := ⟨_, rfl⟩
  have hzI : z.natAbs < 2 ^ S := lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (hS z (hz ▸ getD_mem I m hm)))
  have hpow : 2 ^ S ≤ 2 ^ (S + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTl := length_Tm fr I m hm
  have hIW : 50 ≤ IW := by omega
  have h17' : σ 17 = inB := by rw [hag 17 (by omega) (by simp [vP]) (by simp [vJ]) (by simp [vZv])
    (by simp [vA]) (by simp [vIW]), h17]
  have hinm : σ (inB + m) = z := by
    rw [hag (inB + m) (by omega) (by simp [vP]; omega) (by simp [vJ]; omega) (by simp [vZv]; omega)
      (by simp [vA]; omega) (by simp [vIW]; omega), hin m hm, hz]
  simp only [intHead, sq, wp]
  refine ⟨by simp [vZv], ?_, ?_⟩
  · simp only [Ex.ok, Ex.eval, h17', hJ]
    refine ⟨⟨by norm_num, by simp [vJ], by omega⟩, by omega⟩
  have hev : Ex.eval σ (.rd (.add (.v 17) (.v vJ))) = z := by
    simp only [Ex.eval, h17', hJ]
    rw [show ((inB : ℤ) + m).toNat = inB + m by omega]; exact hinm
  rw [hev]
  set acc0 := WD fr (encList encIntBin (I.take m)) with hacc0
  have hWSa := WS_upd hWS vZv z (by simp [vZv]; omega) (by simp [vZv, vIW]) (by simp [vZv, vP])
  have hl0 : acc0.length + (WD fr [true]).length + (WD fr [decide (z < 0)]).length ≤ (Tm fr I m).length := by
    simp only [Tm, List.length_append, ← hz, hacc0]; omega
  refine emitS_wp fr (.c 2) true hWSa hIW (by simp [Ex.ok]; omega) (by simp [Ex.eval, sc])
    (fun _ _ => ⟨by simp [Ex.ok]; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have hZ1 : σ1 vZv = z := by
    rw [h1' vZv (by simp [vZv]; omega) (by simp [vZv, vP])]; simp
  have K : ∀ σ2 : ℕ → ℤ, WS IW (acc0 ++ WD fr [true] ++ WD fr [decide (z < 0)]) σ2 →
      (∀ a, a < IW → a ≠ vP → σ2 a = σ1 a) →
      wp W (.ite (.v vZv) (.c (-1)) (.asg vA (.sub (.c 0) (.v vZv))) (.asg vA (.v vZv)))
        (fun σ' => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
          BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ') σ2 := by
    intro σ2 h2 h2'
    have hZ2 : σ2 vZv = z := by rw [h2' vZv (by simp [vZv]; omega) (by simp [vZv, vP]), hZ1]
    have F : ∀ v : ℤ, v = z.natAbs →
        (fun σ' => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
          BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ')
          (Function.update σ2 vA v) := by
      intro v hv
      refine ⟨(m, Function.update σ2 vA v), ⟨hmk, ?_, ?_⟩, ?_⟩
      · show Function.update σ2 vA v vJ = m
        rw [Function.update_of_ne (by simp [vA, vJ]), h2' vJ (by simp [vJ]; omega) (by simp [vJ, vP]),
          h1' vJ (by simp [vJ]; omega) (by simp [vJ, vP]), Function.update_of_ne (by simp [vZv, vJ]), hJ]
      · intro x hx p1 p2 p3 p4 p5
        show Function.update σ2 vA v x = σ0 x
        rw [Function.update_of_ne p4, h2' x hx p1, h1' x hx p1, Function.update_of_ne p3]
        exact hag x hx p1 p2 p3 p4 p5
      · refine ⟨z.natAbs, acc0 ++ WD fr [true] ++ WD fr [decide (z < 0)], by rw [hz], ?_, ?_, ?_, ?_⟩
        · show Function.update σ2 vA v vA = _; rw [Function.update_self, hv]
        · exact WS_upd h2 vA v (by simp [vA]; omega) (by simp [vA, vIW]) (by simp [vA, vP])
        · simp only [Tm, hacc0, hz]
        · intro _ _ _ _; rfl
    refine ⟨by simp [Ex.ok, vZv], by show 1 < 2 ^ W; omega, fun hneg => ?_, fun hpos => ?_⟩
    · simp only [Ex.eval, hZ2] at hneg
      refine ⟨by simp [vA], ?_, F _ ?_⟩
      · simp only [Ex.ok, Ex.eval, hZ2]; refine ⟨by norm_num, by simp [vZv], by omega⟩
      · simp only [Ex.eval, hZ2]; omega
    · simp only [Ex.eval, hZ2] at hpos
      refine ⟨by simp [vA], by simp [Ex.ok, vZv], F _ ?_⟩
      simp only [Ex.eval, hZ2]; omega
  refine ⟨by simp [Ex.ok, vZv], by show 1 < 2 ^ W; omega, fun hneg => ?_, fun hpos => ?_⟩
  · simp only [Ex.eval, hZ1] at hneg
    have hd : decide (z < 0) = true := decide_eq_true (by omega)
    refine emitS_wp fr (.c 2) (decide (z < 0)) h1 hIW (by show 2 < 2 ^ W; omega)
      (by rw [hd]; rfl) (fun _ _ => ⟨by show 2 < 2 ^ W; omega, rfl⟩)
      (by rw [List.length_append]; omega) _
      (fun σ2 h2 h2' => K σ2 (by simpa only [List.append_assoc] using h2) h2')
  · simp only [Ex.eval, hZ1] at hpos
    have hd : decide (z < 0) = false := decide_eq_false (by omega)
    refine emitS_wp fr (.c 1) (decide (z < 0)) h1 hIW (by show 1 < 2 ^ W; omega)
      (by rw [hd]; rfl) (fun _ _ => ⟨by show 1 < 2 ^ W; omega, rfl⟩)
      (by rw [List.length_append]; omega) _
      (fun σ2 h2 h2' => K σ2 (by simpa only [List.append_assoc] using h2) h2')
theorem dok_bitEmit (fr : Bool) : (bitEmit fr).dok = true := by cases fr <;> rfl
theorem dok_intHead (fr : Bool) : (intHead fr).dok = true := by cases fr <;> rfl
theorem dok_intTail (fr : Bool) : (intTail fr).dok = true := by cases fr <;> rfl
theorem bits_len_eq_zero {a : ℕ} (h : a.bits.length = 0) : a = 0 :=
  Nat.size_eq_zero.1 (by rw [← Nat.size_eq_bits_len]; exact h)
def loopCost (fr : Bool) (K : ℕ) : ℕ :=
  (Ex.c 1).size + (Ex.v vA).size + (K * ((bitEmit fr).cost + ((Ex.c 1).size + (Ex.v vA).size) + 2) + 2)
theorem bitLoop_sht {W IW : ℕ} (fr : Bool) (T : List Bool) (σ0 : ℕ → ℤ) (K k : ℕ) (hk : k ≤ K)
    (hIW : 50 ≤ IW) (hW : IW + 3 + T.length + 2 ^ K < 2 ^ W) :
    SHT W (bitLoop fr) (BInv fr IW T σ0 k) (BInv fr IW T σ0 0) (loopCost fr K) := by
  have := Nat.one_le_two_pow (n := K)
  have H := SHT.loop (W := W) (a := .c 1) (b := .v vA) (s := bitEmit fr)
    (fun j σ => j ≤ K ∧ BInv fr IW T σ0 j σ) (Tb := (bitEmit fr).cost) (by decide) (by decide)
    (fun _ _ _ => ⟨by show 1 < 2 ^ W; omega, by simp [Ex.ok, vA]⟩)
    (fun σ ⟨_, a, acc, hl, hA, _⟩ => by
      have := bits_len_eq_zero hl; subst this
      simp only [Ex.eval, hA]; norm_num)
    (fun j σ ⟨_, a, acc, hl, hA, _⟩ => by
      have : a ≠ 0 := by rintro rfl; simp at hl
      simp only [Ex.eval, hA]; omega)
    (fun j => SHT.of_wp (dok_bitEmit fr) (fun σ ⟨hj, h⟩ => wp_mono _ (fun σ' h' => ⟨by omega, h'⟩) σ
      (bitEmit_wp fr T σ0 j σ hIW (by
        have : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hj
        omega) h)) le_rfl) k
  exact H.mono (fun σ h => ⟨hk, h⟩) (fun σ h => h.2) (by unfold loopCost; gcongr)
theorem intTail_wp {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W S I inB IW σ0) (k m : ℕ) (σh σ : ℕ → ℤ) (hM : HMid IW I σ0 k m σh)
    (h : BInv fr IW (Tm fr I m) σh 0 σ) : wp W (intTail fr) (EInv fr IW I σ0 k) σ := by
  obtain ⟨_, _, _, hinB, hIB, hW, hS⟩ := hC
  have := Nat.one_le_two_pow (n := S)
  obtain ⟨hmk, hJ, hag⟩ := hM
  obtain ⟨a, acc, hl, hA, hWS, hT, hag2⟩ := h
  have := bits_len_eq_zero hl; subst this
  have hT' : acc = Tm fr I m := by
    rw [← hT]; cases fr <;> simp [WD]
  subst hT'
  have hm : m < I.length := by omega
  have hTl := length_Tm fr I m hm
  have hLe := length_le_encList I
  have hIW : 50 ≤ IW := by omega
  simp only [intTail, sq, wp]
  refine emitS_wp fr (.c 1) false hWS hIW (by show 1 < 2 ^ W; omega) rfl
    (fun _ _ => ⟨by show 1 < 2 ^ W; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have hJ1 : σ1 vJ = m := by
    rw [h1' vJ (by simp [vJ]; omega) (by simp [vJ, vP]), hag2 vJ (by simp [vJ]; omega)
      (by simp [vJ, vP]) (by simp [vJ, vA]), hJ]
  simp only [Ex.ok, Ex.eval, hJ1]
  refine ⟨by simp [vJ], ⟨by simp [vJ], by show 1 < 2 ^ W; omega, by omega⟩, m + 1, by omega,
    by simp, ?_, ?_⟩
  · rw [← Tm_false fr I m hm]
    exact WS_upd h1 vJ _ (by simp [vJ]; omega) (by simp [vJ, vIW]) (by simp [vJ, vP])
  · intro x hx p1 p2 p3 p4 p5
    rw [Function.update_of_ne p2, h1' x hx p1, hag2 x hx p1 p4, hag x hx p1 p2 p3 p4 p5]
def intCost (fr : Bool) (K : ℕ) : ℕ := (intHead fr).cost + (loopCost fr K + (intTail fr).cost)
theorem intSt_sht {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W S I inB IW σ0) (k : ℕ) :
    SHT W (intSt fr) (EInv fr IW I σ0 (k + 1)) (EInv fr IW I σ0 k) (intCost fr (S)) := by
  have hC' := hC
  obtain ⟨_, _, _, hinB, hIB, hW, hS⟩ := hC'
  have H1 : SHT W (intHead fr) (EInv fr IW I σ0 (k + 1))
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
        BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ) (intHead fr).cost :=
    SHT.of_wp (dok_intHead fr) (fun σ h => intHead_wp fr I inB IW σ0 hC k σ h) le_rfl
  have H3 : SHT W (intTail fr)
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧ BInv fr IW (Tm fr I p.1) p.2 0 σ)
      (EInv fr IW I σ0 k) (intTail fr).cost :=
    SHT.of_wp (dok_intTail fr) (fun σ ⟨p, hM, hB⟩ =>
      intTail_wp fr I inB IW σ0 hC k p.1 p.2 σ hM hB) le_rfl
  have H2 : SHT W (bitLoop fr)
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
        BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ)
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧ BInv fr IW (Tm fr I p.1) p.2 0 σ)
      (loopCost fr (S)) := by
    apply SHT_exists_pre; intro p
    by_cases hp : HMid IW I σ0 k p.1 p.2
    · have hm : p.1 < I.length := by obtain ⟨h1, _⟩ := hp; omega
      have hk : (I.getD p.1 0).natAbs.bits.length ≤ S := by
        rw [Nat.size_eq_bits_len]; exact hS _ (getD_mem I _ hm)
      have hTl := length_Tm fr I p.1 hm
      have hpow : 2 ^ S ≤ 2 ^ (S + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (bitLoop_sht fr (Tm fr I p.1) p.2 (S) _ hk (by omega) (by omega)).mono
        (fun σ h => h.2) (fun σ h => ⟨p, hp, h⟩) le_rfl
    · exact SHT_false (fun σ h => hp h.1)
  exact H1.seq (H2.seq H3)
def encLoop (fr : Bool) : St := .loop (.add (.v vJ) (.c 1)) (.v 16) (intSt fr)
def encLoopCost (fr : Bool) (K L : ℕ) : ℕ :=
  (Ex.add (.v vJ) (.c 1)).size + (Ex.v 16).size +
    (L * (intCost fr K + ((Ex.add (.v vJ) (.c 1)).size + (Ex.v 16).size) + 2) + 2)
theorem encLoop_sht {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W S I inB IW σ0) :
    SHT W (encLoop fr) (EInv fr IW I σ0 I.length) (EInv fr IW I σ0 0)
      (encLoopCost fr (S) I.length) := by
  have hC' := hC
  obtain ⟨h16, _, _, hinB, hIB, hW, hS⟩ := hC'
  have := Nat.one_le_two_pow (n := S)
  have hLe := length_le_encList I
  have h16' : ∀ σ, Agr IW σ0 σ → σ 16 = I.length := fun σ hag => by
    rw [hag 16 (by omega) (by simp [vP]) (by simp [vJ]) (by simp [vZv]) (by simp [vA])
      (by simp [vIW]), h16]
  exact SHT.loop (EInv fr IW I σ0) (by decide) (by decide)
    (fun k σ ⟨m, hmk, hJ, _, _⟩ => ⟨by
      simp only [Ex.ok, Ex.eval, hJ]
      exact ⟨by simp [vJ], by show 1 < 2 ^ W; omega, by omega⟩, by simp [Ex.ok]⟩)
    (fun σ ⟨m, hmk, hJ, _, hag⟩ => by simp only [Ex.eval, hJ, h16' σ hag]; omega)
    (fun k σ ⟨m, hmk, hJ, _, hag⟩ => by simp only [Ex.eval, hJ, h16' σ hag]; omega)
    (fun k => intSt_sht fr I inB IW σ0 hC k) I.length
def PreE (I : List ℤ) (inB : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ 16 = I.length ∧ σ 17 = inB ∧ σ 18 = inB + I.length ∧
    (∀ j, j < I.length → σ (inB + j) = I.getD j 0) ∧ ∀ a, inB + I.length ≤ a → σ a = 0
def encHead (VB : ℕ) : St :=
  sq [.asg vIW (.add (.v 18) (.c VB)), .asg vP (.add (.v vIW) (.c 1)), .asg vJ (.c 0)]
def encSt (fr : Bool) (VB : ℕ) : St := .seq (encHead VB) (encLoop fr)
def encCost (fr : Bool) (VB K L : ℕ) : ℕ := (encHead VB).cost + encLoopCost fr K L
theorem encSt_shtS {W : ℕ} (fr : Bool) (I : List ℤ) (inB VB : ℕ) (hinB : 50 ≤ inB)
    (hS : ∀ z ∈ I, z.natAbs.size ≤ S)
    (hW : inB + I.length + VB + 8 + 2 * (encList encIntBin I).length + 2 ^ (S + 1) < 2 ^ W) :
    SHT W (encSt fr VB) (PreE I inB)
      (fun σ => ∃ σ0, PreE I inB σ0 ∧ EInv fr (inB + I.length + VB) I σ0 0 σ)
      (encCost fr VB (S) I.length) := by
  set IW := inB + I.length + VB with hIWd
  have := Nat.one_le_two_pow (n := S)
  have hd : (encHead VB).dok = true := rfl
  refine SHT.mono (P := fun σ => ∃ σ0, PreE I inB σ0 ∧ σ = σ0) ?_ (fun σ h => ⟨σ, h, rfl⟩)
    (fun σ h => h) le_rfl
  apply SHT_exists_pre; intro σ0
  by_cases hP : PreE I inB σ0
  · have hC : ECtx W S I inB IW σ0 := ⟨hP.1, hP.2.1, hP.2.2.2.1, hinB, by omega, by omega, hS⟩
    obtain ⟨h16, h17, h18, hin, hz⟩ := hP
    refine SHT.seq (R := EInv fr IW I σ0 I.length)
      (SHT.of_wp hd (fun σ ⟨_, hσ⟩ => ?_) le_rfl)
      ((encLoop_sht fr I inB IW σ0 hC).mono (fun σ h => h) (fun σ h => ⟨σ0, ⟨h16, h17, h18, hin, hz⟩, h⟩) le_rfl)
    subst hσ
    simp only [encHead, sq, wp, Ex.ok, Ex.eval, h18]
    refine ⟨by simp [vIW], ⟨by simp, by simp only [Int.natAbs_natCast]; omega, by omega⟩, ?_⟩
    simp only [Function.update_self]
    refine ⟨by simp [vP], ⟨by simp [vIW], by simp only [Int.natAbs_one]; omega, by omega⟩, ?_⟩
    refine ⟨by simp [vJ], by simp, 0, by simp, by simp, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [vIW, vJ, vP, hIWd]
      · simp [vJ, vP, hIWd]
      · rw [Function.update_of_ne (by simp [vJ]; omega), Function.update_of_ne (by simp [vP]; omega),
          Function.update_of_ne (by simp [vIW]; omega)]
        exact hz _ (by omega)
      · intro j hj; simp at hj
      · intro a ha
        rw [Function.update_of_ne (by simp [vJ]; omega), Function.update_of_ne (by simp [vP]; omega),
          Function.update_of_ne (by simp [vIW]; omega)]
        exact hz _ (by omega)
    · intro x _ p1 p2 _ _ p5
      rw [Function.update_of_ne p2, Function.update_of_ne p1, Function.update_of_ne p5]
  · exact SHT_false (fun σ h => hP h.1)
theorem encSt_sht {W : ℕ} (fr : Bool) (I : List ℤ) (inB VB : ℕ) (hinB : 50 ≤ inB)
    (hW : inB + I.length + VB + 8 + 2 * (encList encIntBin I).length + 2 ^ (bitSize I + 1) < 2 ^ W) :
    SHT W (encSt fr VB) (PreE I inB)
      (fun σ => ∃ σ0, PreE I inB σ0 ∧ EInv fr (inB + I.length + VB) I σ0 0 σ)
      (encCost fr VB (bitSize I) I.length) :=
  encSt_shtS fr I inB VB hinB (fun z hz => size_le_bitSize_of_mem I z hz) hW
end TM2RAM
end
section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def WS0 (IW : ℕ) (w : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ IW = 0 ∧ WordAt σ (IW + 1) w ∧ ∀ a, IW + 1 + w.length ≤ a → σ a = 0
section simtail
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
noncomputable def simTail (c d : ℕ) : St :=
  .seq (initSt k c d (qc e (some tm.q₀))) (.seq (mainLoop e tm) decSt)
def tailE (k c d n IW : ℕ) : ℕ :=
  (IW + n + 2) + 2 * (k * (c * (n + 1) ^ d + 2)) + c * (n + 1) ^ d
noncomputable def tailCost (c d n IW : ℕ) : ℕ :=
  (initSt k c d (qc e (some tm.q₀))).cost +
    ((1 + 1 + (c * (n + 1) ^ d * ((stepSt e tm).cost + (1 + 1) + 2) + 2)) +
      decCost (tailE k c d n IW) (c * (n + 1) ^ d))
theorem init_linv (c d : ℕ) (w : List Bool) (IW u0 : ℕ) (R : (ℕ → ℤ) → Prop) (hIW : 102 + 2 * k ≤ IW)
    (σ : ℕ → ℤ)
    (h : ∃ σ0, σ0 vN = (w.length : ℤ) ∧ σ0 vIW = (IW : ℤ) ∧ (WS0 IW w σ0 ∧ R σ0) ∧
      InitPost k c d (qc e (some tm.q₀)) σ0 σ) :
    LInv e tm w IW (IW + w.length + 2) (c * (w.length + 1) ^ d + 2) u0 u0 σ := by
  obtain ⟨σ0, hn, hiw, ⟨⟨z1, z2, z3⟩, _⟩, hP⟩ := h
  have hn' : (σ0 vN).toNat = w.length := by rw [hn]; simp
  have hiw' : (σ0 vIW).toNat = IW := by rw [hiw]; simp
  simp only [InitPost, hn', hiw'] at hP
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hP
  set M := c * (w.length + 1) ^ d + 2
  set Z := IW + w.length + 2
  refine ⟨le_rfl, ?_, ?_⟩
  · simp only [Nat.sub_self, MultiTapeTM.runFrom, Function.iterate_zero, id, MultiTapeNTM.initCfg,
      Cfg.init]
    refine ⟨f4, ?_, by rw [f8, hn], by rw [f9, hiw], f3, by rw [f6]; simp, ?_, ?_, ?_, ?_⟩
    · rw [f5]; simp
    · rw [f10 IW hIW]; exact z1
    · rw [f10 _ (by omega)]; exact z3 _ (by omega)
    · intro j hj; rw [f10 _ (by omega)]; exact z2 j hj
    · intro j hj; simp at hj
  · intro i
    simp only [Nat.sub_self, MultiTapeTM.runFrom, Function.iterate_zero, id, MultiTapeNTM.initCfg,
      Cfg.init]
    refine ⟨by rw [f7 i]; simp, fun p hp1 hp2 => ?_⟩
    have hlo := cellA_lo (Z := Z) (M := M) (i := i.val) hp1
    rw [f10 _ (by omega), z3 _ (by omega)]; rfl
theorem simTail_sht {W : ℕ} (c d : ℕ) (w : List Bool) (IW : ℕ) (out : List ℤ)
    (R : (ℕ → ℤ) → Prop) (hIW : 102 + 2 * k ≤ IW)
    (hcomp : tm.Computes w (encList encIntBin out))
    (ht : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none)
    (hW : 4 * 2 ^ tailE k c d w.length IW + 4 * tailE k c d w.length IW + 64 + (w.length + 1) ^ d +
      c + m < 2 ^ W) :
    SHT W (simTail e tm c d)
      (fun σ => σ vN = (w.length : ℤ) ∧ σ vIW = (IW : ℤ) ∧ WS0 IW w σ ∧ R σ)
      (PostB W out) (tailCost e tm c d w.length IW) := by
  set n := w.length with hn
  set U := c * (n + 1) ^ d with hU
  set M := U + 2 with hM
  set Z := IW + n + 2 with hZ
  set E := tailE k c d n IW with hE
  have hE' : E = Z + 2 * (k * M) + U := rfl
  have hE2 : E < 2 ^ E := Nat.lt_two_pow_self
  have hkM : (2 * k + 2) * M = 2 * (k * M) + 2 * M := by ring
  have hq0 : qc e (some tm.q₀) ≤ m := qc_le e _
  have hL : Lay k m n IW Z M W := ⟨hIW, rfl, by omega, by omega⟩
  have hex : ∃ u, (tm.runFrom (tm.initCfg w) u).state = none := by
    obtain ⟨u, _, hu⟩ := ht; exact ⟨u, hu⟩
  set u0 := Nat.find hex with hu0d
  have hu0 : (tm.runFrom (tm.initCfg w) u0).state = none := Nat.find_spec hex
  have hlive : ∀ u < u0, (tm.runFrom (tm.initCfg w) u).state ≠ none := fun u hu => Nat.find_min hex hu
  have hu0U : u0 ≤ U := by
    obtain ⟨u, hu1, hu2⟩ := ht; exact le_trans (Nat.find_min' hex hu2) hu1
  have hout : (tm.runFrom (tm.initCfg w) u0).output = encList encIntBin out := by
    obtain ⟨u, hu1, hu2⟩ := hcomp
    rw [← hu2, MultiTapeTM.runFrom_eq_of_halt tm _ (Nat.find_min' hex hu1) hu0]
  have hlenout : (encList encIntBin out).length ≤ U := by
    rw [← hout]; exact le_trans (runFrom_bounds tm w u0).2 hu0U
  have H1 := initSt_sht (W := W) k c d (qc e (some tm.q₀)) n IW (fun σ => WS0 IW w σ ∧ R σ)
    (by omega) (by
      have h1 : (2 * k + 2) * (c * (n + 1) ^ d + 2) = 2 * (k * M) + 2 * M := by rw [hM, hU]; ring
      have h2 : 2 * (k * (c * (n + 1) ^ d + 2)) = 2 * (k * M) := by rw [hM, hU]
      have h3 : tailE k c d n IW = Z + 2 * (k * M) + U := rfl
      omega)
  have H2 := mainLoop_sht e tm w u0 hu0 hlive hL (by omega)
  have H3 := decSt_sht (W := W) out (Z + 2 * (k * M)) (by
    have h1 : Z + 2 * (k * M) + (encList encIntBin out).length ≤ E := by omega
    have h2 : 2 ^ (Z + 2 * (k * M) + (encList encIntBin out).length) ≤ 2 ^ E :=
      Nat.pow_le_pow_right (by norm_num) h1
    omega)
  refine ((H1.mono (fun σ h => ⟨h.1, h.2.1, h.2.2⟩)
    (fun σ h => init_linv e tm c d w IW u0 R hIW σ h) le_rfl).seq
    ((H2.mono (fun σ h => h) (fun σ h => ?_) le_rfl).seq H3)).mono (fun σ h => h) (fun σ h => h) ?_
  · obtain ⟨_, ho, _⟩ := h
    simp only [Nat.sub_zero, hout] at ho
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := ho
    exact ⟨o5, o6, fun j hj => o10 j hj, by omega⟩
  · unfold tailCost
    have : u0 * ((stepSt e tm).cost + (1 + 1) + 2) ≤ U * ((stepSt e tm).cost + (1 + 1) + 2) :=
      Nat.mul_le_mul_right _ hu0U
    have h2 : decCost (Z + 2 * (k * M) + (encList encIntBin out).length) out.length ≤ decCost E U := by
      have := length_le_encList out
      unfold decCost frameCost
      gcongr
      · omega
      · omega
    rw [← hU, ← hE]
    omega
theorem simTail_shtS {W S : ℕ} (c d : ℕ) (w : List Bool) (IW : ℕ) (out : List ℤ)
    (R : (ℕ → ℤ) → Prop) (hIW : 102 + 2 * k ≤ IW) (hSL : ∀ z ∈ out, z.natAbs.size ≤ S)
    (hcomp : tm.Computes w (encList encIntBin out))
    (ht : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none)
    (hW : 4 * 2 ^ S + 4 * tailE k c d w.length IW + 64 + (w.length + 1) ^ d +
      c + m < 2 ^ W) :
    SHT W (simTail e tm c d)
      (fun σ => σ vN = (w.length : ℤ) ∧ σ vIW = (IW : ℤ) ∧ WS0 IW w σ ∧ R σ)
      (PostB W out) (tailCost e tm c d w.length IW) := by
  set n := w.length with hn
  set U := c * (n + 1) ^ d with hU
  set M := U + 2 with hM
  set Z := IW + n + 2 with hZ
  set E := tailE k c d n IW with hE
  have hE' : E = Z + 2 * (k * M) + U := rfl
  have hE2 : E < 2 ^ E := Nat.lt_two_pow_self
  have hkM : (2 * k + 2) * M = 2 * (k * M) + 2 * M := by ring
  have hq0 : qc e (some tm.q₀) ≤ m := qc_le e _
  have hL : Lay k m n IW Z M W := ⟨hIW, rfl, by omega, by omega⟩
  have hex : ∃ u, (tm.runFrom (tm.initCfg w) u).state = none := by
    obtain ⟨u, _, hu⟩ := ht; exact ⟨u, hu⟩
  set u0 := Nat.find hex with hu0d
  have hu0 : (tm.runFrom (tm.initCfg w) u0).state = none := Nat.find_spec hex
  have hlive : ∀ u < u0, (tm.runFrom (tm.initCfg w) u).state ≠ none := fun u hu => Nat.find_min hex hu
  have hu0U : u0 ≤ U := by
    obtain ⟨u, hu1, hu2⟩ := ht; exact le_trans (Nat.find_min' hex hu2) hu1
  have hout : (tm.runFrom (tm.initCfg w) u0).output = encList encIntBin out := by
    obtain ⟨u, hu1, hu2⟩ := hcomp
    rw [← hu2, MultiTapeTM.runFrom_eq_of_halt tm _ (Nat.find_min' hex hu1) hu0]
  have hlenout : (encList encIntBin out).length ≤ U := by
    rw [← hout]; exact le_trans (runFrom_bounds tm w u0).2 hu0U
  have H1 := initSt_sht (W := W) k c d (qc e (some tm.q₀)) n IW (fun σ => WS0 IW w σ ∧ R σ)
    (by omega) (by
      have h1 : (2 * k + 2) * (c * (n + 1) ^ d + 2) = 2 * (k * M) + 2 * M := by rw [hM, hU]; ring
      have h2 : 2 * (k * (c * (n + 1) ^ d + 2)) = 2 * (k * M) := by rw [hM, hU]
      have h3 : tailE k c d n IW = Z + 2 * (k * M) + U := rfl
      omega)
  have H2 := mainLoop_sht e tm w u0 hu0 hlive hL (by omega)
  have H3 := decSt_shtS (W := W) out (Z + 2 * (k * M)) hSL (by
    have h1 : Z + 2 * (k * M) + (encList encIntBin out).length ≤ E := by omega
    omega)
  refine ((H1.mono (fun σ h => ⟨h.1, h.2.1, h.2.2⟩)
    (fun σ h => init_linv e tm c d w IW u0 R hIW σ h) le_rfl).seq
    ((H2.mono (fun σ h => h) (fun σ h => ?_) le_rfl).seq H3)).mono (fun σ h => h) (fun σ h => h) ?_
  · obtain ⟨_, ho, _⟩ := h
    simp only [Nat.sub_zero, hout] at ho
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := ho
    exact ⟨o5, o6, fun j hj => o10 j hj, by omega⟩
  · unfold tailCost
    have : u0 * ((stepSt e tm).cost + (1 + 1) + 2) ≤ U * ((stepSt e tm).cost + (1 + 1) + 2) :=
      Nat.mul_le_mul_right _ hu0U
    have h2 : decCost (Z + 2 * (k * M) + (encList encIntBin out).length) out.length ≤ decCost E U := by
      have := length_le_encList out
      unfold decCost frameCost
      gcongr
      · omega
      · omega
    rw [← hU, ← hE]
    omega
end simtail
end TM2RAM
end
section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM
theorem pre_vals : regOps proPre (fun _ => 0) 1 = 5 ∧ regOps proPre (fun _ => 0) 4 = 1 ∧
    regOps proPre (fun _ => 0) 5 = -1 ∧ regOps proPre (fun _ => 0) 2 = 64 ∧
    ∀ a, 16 ≤ a → regOps proPre (fun _ => 0) a = 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_⟩
  all_goals try simp [regOps, proPre, proSegA, proSegB, proSegC, HT.regOp, Function.update_apply]
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  have h2 : a ≠ 2 := by omega
  have h3 : a ≠ 3 := by omega
  have h4 : a ≠ 4 := by omega
  have h5 : a ≠ 5 := by omega
  simp [regOps, proPre, proSegA, proSegB, proSegC, HT.regOp, Function.update_apply, h0, h1, h2, h3,
    h4, h5]
theorem inputAt_nil {r : ℕ → ℤ} (h : InputAt [] r) : r = fun _ => 0 := by
  funext a
  obtain ⟨h0, _, h2⟩ := h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using h0
  · exact h2 a (by simpa using ha)
theorem prologue_nil_ht (M W : ℕ) (hM : 128 ≤ M) (hW : growL proPre M < 2 ^ W) :
    HT W prologue (fun r => InputAt [] r ∧ AbsLe M r) (ProDone []) (proCost 0) := by
  obtain ⟨v1, v4, v5, v2, vz⟩ := pre_vals
  set R := regOps proPre (fun _ => 0) with hR
  have hpre : HT W (Code.ofList proPre) (fun r => InputAt [] r ∧ AbsLe M r) (fun r => r = R) 55 := by
    apply HT.of_forall
    rintro r0 ⟨hin, hab⟩
    have h0 := inputAt_nil hin
    subst h0
    have hb := HT.ops W proPre (fun _ => 0) (by simp [proPre, proSegA, proSegB, proSegC, HT.isDet, isBasic])
      (stepsOK_of_absLe W proPre M _ (by omega) (proPre_consts M (by omega)) hab hW)
    rwa [length_proPre] at hb
  have hloop := HT.loop (W := W) (x := 1) (y := 5) (body := Code.ofList proBody)
    (fun j r => j = 0 ∧ r = R) (Tb := 0)
    (fun r ⟨_, hr⟩ => by rw [hr, v1, v5]; omega)
    (fun k r ⟨hk, _⟩ => absurd hk (by omega))
    (fun k c m hm => absurd hm.1 (by omega)) 0
  have hpost : HT W (Code.ofList proPost) (fun r => 0 = 0 ∧ r = R) (ProDone []) 3 := by
    apply HT.of_forall
    rintro r0 ⟨_, rfl⟩
    have hb := HT.ops W proPost R (by simp [proPost, HT.isDet, isBasic]) ?_
    · refine hb.post ?_
      rintro r rfl
      refine ⟨?_, ?_, ?_, fun j hj => absurd hj (by simp), fun a ha => ?_⟩
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, v4, v5]
        simp
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, v2]
        rfl
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, v2,
          v4, v5]
        rfl
      · simp only [List.length_nil, add_zero, inBase] at ha
        simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
        exact vz a (by omega)
    · simp only [proPost, stepsOK_cons, stepsOK_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        exact StepsOK.val' W _ _ _ 64 (lt_of_le_of_lt (by omega) (lt_of_le_of_lt (le_growL _ _) hW))
          (by rw [v4, v5]; omega) (by rw [v4, v5]; omega) h
      · exact StepsOK.auto W _ _ (by simp)
      · intro h
        refine StepsOK.val' W _ _ _ 128 (lt_of_le_of_lt (by omega) (lt_of_le_of_lt (le_growL _ _) hW))
          ?_ ?_ h <;>
        simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, v2, v4, v5] <;> omega
  exact ((hpre.seq ((hloop.pre (fun r hr => ⟨rfl, hr⟩)).seq hpost))).cost (by simp [proCost])
theorem bound_M' (x : List ℤ) : 32 * x.length + 128 ≤ 2 ^ (bitSize x + 8) := by
  have h1 := length_le_bitSize x
  have h2 : bitSize x < 2 ^ bitSize x := Nat.lt_two_pow_self
  rw [pow_add]; norm_num; omega
theorem prologue_any (I : List ℤ) (W : ℕ) (hM : growL proPre (2 ^ (bitSize I + 8)) < 2 ^ W) :
    HT W prologue (fun r => InputAt I r ∧ AbsLe (2 ^ (bitSize I + 8)) r) (ProDone I)
      (proCost I.length) := by
  rcases I with _ | ⟨z, I'⟩
  · exact prologue_nil_ht _ W (by have := bound_M' []; simp at this ⊢; omega) hM
  · exact prologue_ht _ _ W (by simp) (bound_M' _) hM
def xferB : List Instr := [.copy 16 10, .copy 17 11, .copy 18 12]
def mainCodeB (S : St) : Code := .seq prologue (.seq (Code.ofList xferB) (.seq S.code emit))
theorem main_ht' (S : St) (x : List ℤ) (W T : ℕ) (out : List ℤ)
    (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hS : SHT W S (PreE x (inBase x.length)) (PostB W out) T) :
    HT W (mainCodeB S) (fun r => InputAt x r ∧ AbsLe (2 ^ (bitSize x + 8)) r) (EmPost out)
      (proCost x.length + 3 + T + emCost out.length) := by
  have hp := prologue_any x W hM
  have hxf : HT W (Code.ofList xferB) (ProDone x) (PreE x (inBase x.length)) 3 := by
    apply HT.of_forall
    rintro r0 ⟨h10, h11, h12, hin, hz⟩
    have hb := HT.ops W xferB r0 (by simp [xferB, HT.isDet, isBasic])
      (by simp only [xferB, stepsOK_cons, stepsOK_nil, and_true]
          exact ⟨StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp),
            StepsOK.auto W _ _ (by simp)⟩)
    refine hb.post ?_
    rintro r rfl
    have hinB : inBase x.length = 16 * x.length + 64 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h10]
    · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h11]
    · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h12]
    · intro j hj
      simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hin j hj
    · intro a ha
      simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hz a ha
  have hmain : HT W S.code (PreE x (inBase x.length)) (fun r => ∃ σ', PostB W out σ' ∧ A16 σ' r) T := by
    apply HT.of_forall
    intro r0 hr0
    exact (hS r0 hr0).pre (fun r e j _ => by rw [e])
  have hem : HT W emit (fun r => ∃ σ', PostB W out σ' ∧ A16 σ' r) (EmPost out) (emCost out.length) := by
    refine (emit_ht out W).pre ?_
    rintro r ⟨σ', ⟨B, h19, hB, h16, hW, hBl, hbuf⟩, hA⟩
    refine ⟨B, by rw [← hA 19 (by omega), h19], hB, h16, hW, by rw [← hA B h16, hBl], fun i hi => ?_⟩
    rw [← hA (B + 1 + i) (by omega), hbuf i hi]
  exact (hp.seq (hxf.seq (hmain.seq hem))).cost (by omega)
theorem readBlock_of_emPost' (out : List ℤ) (r : ℕ → ℤ) (h : EmPost out r) :
    readBlock r 0 (r 0).toNat = out := by
  obtain ⟨h0, h1⟩ := h
  rw [h0]; simp only [Int.toNat_natCast, readBlock]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  rw [show 0 + 1 + i = i + 1 by omega, h1 i hi2, List.getD_eq_getElem _ _ hi2]
theorem run_of_SHT (S : St) (x : List ℤ) (W T : ℕ) (out : List ℤ) (c : ℕ → Bool) (B extra : ℕ)
    (q : Polynomial ℕ) (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hWq : W ≤ q.eval (bitSize x + extra))
    (hS : SHT W S (PreE x (inBase x.length)) (PostB W out) T)
    (hB : proCost x.length + 3 + T + emCost out.length ≤ B) :
    RunBounded ((mainCodeB S).compile 0) noOracle c x B q extra ∧
      outputAfter ((mainCodeB S).compile 0) noOracle c x B = out := by
  have hm := main_ht' S x W T out hM hS
  have hpre : InputAt x (initMS x).reg ∧ AbsLe (2 ^ (bitSize x + 8)) (initMS x).reg := by
    refine ⟨inputAt_init x, ?_⟩
    refine (absLe_of_allBnd (initMS_bnd x)).mono ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m', e, hpost, hcost, _⟩ := hm c (initMS x) hpre
  have hσW : bitSize x ≤ W := by
    have h2 : 2 ^ (bitSize x + 8) ≤ growL proPre (2 ^ (bitSize x + 8)) := le_growL _ _
    have h3 : 2 ^ (bitSize x + 8) < 2 ^ W := lt_of_le_of_lt h2 hM
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hc : m'.cost ≤ B := by
    have h0 : (initMS x).cost = 0 := rfl
    rw [h0] at hcost; omega
  obtain ⟨hrun, hout⟩ := exec_top e noOracle B q extra hσW hWq hc
  refine ⟨hrun, ?_⟩
  rw [hout]
  simp only [outputOf, MS.toSt]
  exact readBlock_of_emPost' _ _ hpost
end TM2RAM
end


