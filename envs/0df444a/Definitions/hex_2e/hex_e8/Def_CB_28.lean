-- Prove2me | Definitions.hex_2e.hex_e8.Def_CB_28
-- name    : CB_28
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:46:39.369237+00:00
-- url     : https://prove2.me/theorems/2ee88614-a704-5de2-bb26-15fbc6ed0d9d
-- title:
--   Coordinating Boundaries library, part 28
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R1.Ex`, `Solutions.R1.Defs`, `Solutions.R1.Blk`, `Solutions.R1.Sound`, `Solutions.R1.Compl`, `Solutions.R1.Correct`, `Solutions.R1.PolyEx` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_d9.hex_3e.Def_Complexitylib_0ebd467_Foundations_Data_List_EraseDupsBy
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_53.hex_1d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeLoops
import Definitions.hex_16.hex_59.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeNatFrontends
import Definitions.hex_10.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeBinaryPrimitives
import Definitions.hex_2c.hex_01.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeListLookup
import Definitions.hex_47.hex_b0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeListPrimitives
import Definitions.hex_12.hex_ae.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimePrimitives
import Definitions.hex_fe.hex_f0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeListBinaryLookup
import Definitions.hex_d8.hex_5d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_ResourceBounds_Polynomial
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1.R1.Ex
open CoordBoundaries.Throughput.Alg
def capOf (L : LInst) : ℕ := L.2.foldl (fun c t => max c t.2.2) 0
def endOn (L : LInst) (acc : LSched) (i : ℕ) : ℕ :=
  acc.foldl (fun e t => if t.2.1 = i then max e (t.2.2 + (job L t.1).1) else e) 0
def gstep (L : LInst) (cap : ℕ) (acc : LSched) (ji : ℕ × ℕ) : LSched :=
  acc ++ [(ji.1, ji.2, min cap (max (endOn L acc ji.2) (job L ji.1).2.1))]
def greedy (L : LInst) (ps : List (ℕ × ℕ)) : LSched := ps.foldl (gstep L (capOf L)) []
def dstep (n : ℕ) (st : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  (st.1 / (n * n + 1),
    if st.1 % (n * n + 1) = 0 then st.2
    else st.2 ++ [((st.1 % (n * n + 1) - 1) / n, (st.1 % (n * n + 1) - 1) % n)])
def decode (n fuel t : ℕ) : List (ℕ × ℕ) := ((dstep n)^[fuel] (t, [])).2
def cand (L : LInst) (fuel t : ℕ) : LSched := greedy L (decode L.2.length fuel t)
def exAlg (x : ℕ × ℕ × LInst) : LSched :=
  (List.range x.2.1).foldl (fun best t => better x.2.2 best (cand x.2.2 x.2.1 t)) []
theorem feasB_nil' (L : LInst) : feasB L [] = true := by simp [feasB]
theorem clean_eq (L : LInst) (s : LSched) (h : feasB L s = true) : clean L s = s := by
  simp [clean, h]
theorem feasB_clean (L : LInst) (s : LSched) : feasB L (clean L s) = true := by
  unfold clean; split_ifs with h
  · exact h
  · exact feasB_nil' L
theorem feasB_better' (L : LInst) (s t : LSched) : feasB L (better L s t) = true := by
  unfold better; split_ifs <;> exact feasB_clean _ _
theorem better_ge_left' (L : LInst) (s t : LSched) :
    (clean L s).length ≤ (better L s t).length := by
  unfold better; split_ifs with h
  · omega
  · exact le_rfl
theorem better_ge_right' (L : LInst) (s t : LSched) :
    (clean L t).length ≤ (better L s t).length := by
  unfold better; split_ifs with h
  · exact le_rfl
  · omega
def code (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: ps => (x.1 * n + x.2 + 1) + (n * n + 1) * code n ps
theorem dstep_zero (n : ℕ) (acc : List (ℕ × ℕ)) : dstep n (0, acc) = (0, acc) := by
  simp [dstep]
theorem iterate_dstep_zero (n k : ℕ) (acc : List (ℕ × ℕ)) :
    (dstep n)^[k] (0, acc) = (0, acc) :=
  Function.iterate_fixed (dstep_zero n acc) k
theorem digit_lt {n : ℕ} {x : ℕ × ℕ} (hx : x.1 < n ∧ x.2 < n) :
    x.1 * n + x.2 + 1 < n * n + 1 := by
  obtain ⟨h1, h2⟩ := hx
  have : x.1 * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show x.1 + 1 ≤ n by omega)
    simpa [Nat.add_mul] using this
  omega
theorem decode_code (n : ℕ) (hn : 1 ≤ n) : ∀ (ps : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)) (k : ℕ),
    (∀ x ∈ ps, x.1 < n ∧ x.2 < n) → ps.length ≤ k →
    (dstep n)^[k] (code n ps, acc) = (0, acc ++ ps)
  | [], acc, k, _, _ => by simp [code, iterate_dstep_zero]
  | x :: ps, acc, k, h, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have hx := h x (by simp)
    have hc := digit_lt hx
    have hB : 0 < n * n + 1 := by omega
    have hmod : (x.1 * n + x.2 + 1 + (n * n + 1) * code n ps) % (n * n + 1) =
        x.1 * n + x.2 + 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have hdiv : (x.1 * n + x.2 + 1 + (n * n + 1) * code n ps) / (n * n + 1) = code n ps := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, zero_add]
    have hj : (x.1 * n + x.2 + 1 - 1) / n = x.1 := by
      rw [Nat.add_sub_cancel, show x.1 * n + x.2 = x.2 + x.1 * n by ring,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx.2, zero_add]
    have hi : (x.1 * n + x.2 + 1 - 1) % n = x.2 := by
      rw [Nat.add_sub_cancel, show x.1 * n + x.2 = x.2 + x.1 * n by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.2]
    have hstep : dstep n (code n (x :: ps), acc) = (code n ps, acc ++ [x]) := by
      simp only [code, dstep, hmod, hdiv, hj, hi]
      simp
    rw [hstep, decode_code n hn ps (acc ++ [x]) k (fun y hy => h y (by simp [hy]))
      (by simp at hk; omega)]
    simp
theorem code_lt (n : ℕ) : ∀ (ps : List (ℕ × ℕ)), (∀ x ∈ ps, x.1 < n ∧ x.2 < n) →
    code n ps < (n * n + 1) ^ ps.length
  | [], _ => by simp [code]
  | x :: ps, h => by
    have hc := digit_lt (h x (by simp))
    have ih := code_lt n ps (fun y hy => h y (by simp [hy]))
    simp only [code, List.length_cons, pow_succ]
    have : (n * n + 1) * (code n ps + 1) ≤ (n * n + 1) * (n * n + 1) ^ ps.length :=
      Nat.mul_le_mul_left _ ih
    nlinarith
theorem decode_eq (n fuel : ℕ) (hn : 1 ≤ n) (ps : List (ℕ × ℕ)) (h : ∀ x ∈ ps, x.1 < n ∧ x.2 < n)
    (hk : ps.length ≤ fuel) : decode n fuel (code n ps) = ps := by
  unfold decode
  rw [decode_code n hn ps [] fuel h hk]
  simp
theorem endOn_aux (L : LInst) (i : ℕ) : ∀ (acc : LSched) (e : ℕ),
    e ≤ acc.foldl (fun e t => if t.2.1 = i then max e (t.2.2 + (job L t.1).1) else e) e ∧
    ∀ t ∈ acc, t.2.1 = i →
      t.2.2 + (job L t.1).1 ≤
        acc.foldl (fun e t => if t.2.1 = i then max e (t.2.2 + (job L t.1).1) else e) e
  | [], e => by simp
  | t :: acc, e => by
    simp only [List.foldl_cons, List.mem_cons]
    set e' := (if t.2.1 = i then max e (t.2.2 + (job L t.1).1) else e)
    obtain ⟨h1, h2⟩ := endOn_aux L i acc e'
    refine ⟨le_trans ?_ h1, ?_⟩
    · simp only [e']; split_ifs <;> simp
    · rintro u (rfl | hu) hui
      · refine le_trans ?_ h1
        simp only [e', hui, if_true]; exact le_max_right _ _
      · exact h2 u hu hui
theorem le_endOn (L : LInst) (acc : LSched) (i : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ acc)
    (hi : t.2.1 = i) : t.2.2 + (job L t.1).1 ≤ endOn L acc i :=
  (endOn_aux L i acc 0).2 t ht hi
theorem endOn_cases_aux (L : LInst) (i : ℕ) : ∀ (acc : LSched) (e : ℕ),
    acc.foldl (fun e t => if t.2.1 = i then max e (t.2.2 + (job L t.1).1) else e) e = e ∨
    ∃ t ∈ acc, t.2.1 = i ∧
      acc.foldl (fun e t => if t.2.1 = i then max e (t.2.2 + (job L t.1).1) else e) e =
        t.2.2 + (job L t.1).1
  | [], e => by simp
  | t :: acc, e => by
    simp only [List.foldl_cons, List.mem_cons]
    rcases endOn_cases_aux L i acc
        (if t.2.1 = i then max e (t.2.2 + (job L t.1).1) else e) with h | ⟨u, hu, hui, h⟩
    · rw [h]
      split_ifs with hti
      · rcases le_total e (t.2.2 + (job L t.1).1) with hle | hle
        · right; exact ⟨t, Or.inl rfl, hti, max_eq_right hle⟩
        · left; exact max_eq_left hle
      · left; rfl
    · right; exact ⟨u, Or.inr hu, hui, h⟩
theorem endOn_cases (L : LInst) (acc : LSched) (i : ℕ) :
    endOn L acc i = 0 ∨ ∃ t ∈ acc, t.2.1 = i ∧ endOn L acc i = t.2.2 + (job L t.1).1 :=
  endOn_cases_aux L i acc 0
theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ t ∈ l₁, ∃ b ∈ l₂, R t b
  | _, _, List.Forall₂.nil => by simp
  | _, _, List.Forall₂.cons (a := a) (b := b) h hs => by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨b, by simp, h⟩
    · obtain ⟨c, hc, hR⟩ := forall₂_mem hs t ht
      exact ⟨c, by simp [hc], hR⟩
theorem forall₂_map_fst {α β : Type} {R : (ℕ × α) → (ℕ × β) → Prop}
    (hR : ∀ t b, R t b → t.1 = b.1) :
    ∀ {l₁ : List (ℕ × α)} {l₂ : List (ℕ × β)}, List.Forall₂ R l₁ l₂ →
      l₁.map (·.1) = l₂.map (·.1)
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h hs => by
    simp only [List.map_cons, hR _ _ h, forall₂_map_fst hR hs]
theorem pairwise_either {α : Type} {Q : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise Q → ∀ t ∈ l, ∀ u ∈ l, t ≠ u → Q t u ∨ Q u t
  | [], _ => by simp
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    intro t ht u hu htu
    rcases List.mem_cons.1 ht with h1 | h1 <;> rcases List.mem_cons.1 hu with h2 | h2
    · exact absurd (h1.trans h2.symm) htu
    · subst h1; exact Or.inl (h.1 u h2)
    · subst h2; exact Or.inr (h.1 t h1)
    · exact pairwise_either h.2 t h1 u h2 htu
def Rg (L : LInst) (t : ℕ × ℕ × ℕ) (a : ℕ × ℕ × ℝ) : Prop :=
  t.1 = a.1 ∧ t.2.1 = a.2.1 ∧ (t.2.2 : ℝ) ≤ a.2.2 ∧ (job L t.1).2.1 ≤ t.2.2
def Qg (L : LInst) (t u : ℕ × ℕ × ℕ) : Prop :=
  t.2.1 = u.2.1 → t.2.2 + (job L t.1).1 ≤ u.2.2
def RealOK (L : LInst) (l : List (ℕ × ℕ × ℝ)) : Prop :=
  (∀ a ∈ l, ((job L a.1).2.1 : ℝ) ≤ a.2.2 ∧ a.2.2 + ((job L a.1).1 : ℝ) ≤ ((job L a.1).2.2 : ℝ) ∧
      (job L a.1).2.2 ≤ capOf L) ∧
    l.Pairwise (fun a b : ℕ × ℕ × ℝ => a.2.1 = b.2.1 → a.2.2 + ((job L a.1).1 : ℝ) ≤ b.2.2)
def pr (a : ℕ × ℕ × ℝ) : ℕ × ℕ := (a.1, a.2.1)
theorem greedy_snoc (L : LInst) (ps : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    greedy L (ps ++ [x]) = gstep L (capOf L) (greedy L ps) x := by
  simp [greedy, List.foldl_append]
theorem greedy_inv (L : LInst) (l : List (ℕ × ℕ × ℝ)) (hl : RealOK L l) :
    List.Forall₂ (Rg L) (greedy L (l.map pr)) l ∧ (greedy L (l.map pr)).Pairwise (Qg L) := by
  induction l using List.reverseRecOn with
  | nil => simp [greedy]
  | append_singleton l a ih =>
    obtain ⟨hb, hpw⟩ := hl
    rw [List.pairwise_append] at hpw
    obtain ⟨hpwl, -, hcross⟩ := hpw
    obtain ⟨hF, hP⟩ := ih ⟨fun b hb' => hb b (by simp [hb']), hpwl⟩
    have ha := hb a (by simp)
    rw [List.map_append, List.map_singleton, greedy_snoc]
    set acc := greedy L (l.map pr)
    set E := endOn L acc a.2.1 with hEdef
    have hE : (E : ℝ) ≤ a.2.2 := by
      rcases endOn_cases L acc a.2.1 with h0 | ⟨t, ht, hti, hEt⟩
      · rw [show E = 0 from h0]; simp only [Nat.cast_zero]
        exact le_trans (Nat.cast_nonneg _) ha.1
      · obtain ⟨b, hbl, hR⟩ := forall₂_mem hF t ht
        obtain ⟨h1, h2, h3, -⟩ := hR
        have hc := hcross b hbl a (by simp) (by rw [← h2, hti])
        rw [show E = t.2.2 + (job L t.1).1 from hEt]
        push_cast
        rw [h1]; linarith
    have hmaxR : ((max E (job L a.1).2.1 : ℕ) : ℝ) ≤ a.2.2 := by
      push_cast; exact max_le hE ha.1
    have hmaxcap : max E (job L a.1).2.1 ≤ capOf L := by
      have : ((max E (job L a.1).2.1 : ℕ) : ℝ) ≤ (capOf L : ℝ) := by
        have h1 := ha.2.1; have h2 : ((job L a.1).2.2 : ℝ) ≤ capOf L := by exact_mod_cast ha.2.2
        have h3 : (0 : ℝ) ≤ (job L a.1).1 := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    have hmin : min (capOf L) (max E (job L a.1).2.1) = max E (job L a.1).2.1 :=
      min_eq_right hmaxcap
    unfold gstep
    simp only [pr]
    rw [← hEdef, hmin]
    refine ⟨List.rel_append hF (List.Forall₂.cons ⟨rfl, rfl, hmaxR, le_max_right _ _⟩
      List.Forall₂.nil), ?_⟩
    rw [List.pairwise_append]
    refine ⟨hP, List.pairwise_singleton _ _, ?_⟩
    intro t ht u hu hq
    rw [List.mem_singleton] at hu
    subst hu
    exact le_trans (le_endOn L acc a.2.1 t ht hq) (le_max_left _ _)
theorem greedy_feas (L : LInst) (l : List (ℕ × ℕ × ℝ)) (hl : RealOK L l)
    (hnd : (l.map (·.1)).Nodup) (hlt : ∀ a ∈ l, a.1 < L.2.length ∧ a.2.1 < L.1) :
    feasB L (greedy L (l.map pr)) = true ∧ (greedy L (l.map pr)).length = l.length := by
  obtain ⟨hF, hP⟩ := greedy_inv L l hl
  refine ⟨?_, hF.length_eq⟩
  set acc := greedy L (l.map pr)
  have hfst : acc.map (·.1) = l.map (·.1) :=
    forall₂_map_fst (R := Rg L) (fun t b h => h.1) hF
  have hmem : ∀ t ∈ acc, t.1 < L.2.length ∧ t.2.1 < L.1 ∧ (job L t.1).2.1 ≤ t.2.2 ∧
      t.2.2 + (job L t.1).1 ≤ (job L t.1).2.2 := by
    intro t ht
    obtain ⟨b, hbl, h1, h2, h3, h4⟩ := forall₂_mem hF t ht
    have hb := hl.1 b hbl
    obtain ⟨hb1, hb2⟩ := hlt b hbl
    refine ⟨h1 ▸ hb1, h2 ▸ hb2, h4, ?_⟩
    have : ((t.2.2 + (job L t.1).1 : ℕ) : ℝ) ≤ ((job L t.1).2.2 : ℕ) := by
      push_cast; (try rw [h1]); (try rw [h1] at h3); linarith [hb.2.1]
    exact_mod_cast this
  unfold feasB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨hfst ▸ hnd, fun t ht => ?_⟩, fun t ht u hu => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hmem t ht
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · by_cases htu : t.1 = u.1
    · exact Or.inl (Or.inl (Or.inl htu))
    · by_cases hm : t.2.1 = u.2.1
      · have hne : t ≠ u := fun h => htu (h ▸ rfl)
        rcases pairwise_either hP t ht u hu hne with h | h
        · exact Or.inl (Or.inr (h hm))
        · exact Or.inr (h hm.symm)
      · exact Or.inl (Or.inl (Or.inr hm))
end CoordBoundaries.Throughput.M1.R1.Ex
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1.R1
open Alg
def loB (pl : PartL) (k : ℕ) : ℕ := pl.1.getD k 0
def hiB (pl : PartL) (k : ℕ) : ℕ := pl.1.getD (k + 1) 0
def blL (pl : PartL) (L : LInst) (j : ℕ) : ℕ :=
  ((List.range pl.2.length).filter fun k => decide (hiB pl k ≤ (job L j).2.1)).length
def brL (pl : PartL) (L : LInst) (j : ℕ) : ℕ :=
  ((List.range pl.2.length).filter fun k => decide (hiB pl k < (job L j).2.2)).length
def spansB (pl : PartL) (L : LInst) (j k : ℕ) : Bool :=
  (List.range pl.2.length).all fun k' => !(decide (pl.2.getD k' 0 = pl.2.getD k 0)) ||
    (decide ((job L j).2.1 ≤ loB pl k') && decide (hiB pl k' ≤ (job L j).2.2))
def eligB (pl : PartL) (L : LInst) (j k : ℕ) : Bool :=
  (decide (blL pl L j = brL pl L j) && decide (k = blL pl L j)) ||
  (!(decide (blL pl L j = brL pl L j)) &&
    (decide (k = blL pl L j) || decide (k = brL pl L j) || spansB pl L j k))
def clipL (pl : PartL) (k : ℕ) (L : LInst) : LInst :=
  (L.1, L.2.map fun t => (t.1, max t.2.1 (loB pl k), min t.2.2 (hiB pl k)))
def candW (pl : PartL) (L : LInst) (fuel k t : ℕ) : LSched :=
  Ex.greedy (clipL pl k L) (Ex.decode L.2.length fuel t)
def accept (K : ℕ) (pl : PartL) (L : LInst) (k : ℕ) (w : LSched) : Bool :=
  feasB (clipL pl k L) w && decide (w.length ≤ K) && w.all (fun x => eligB pl L x.1 k)
def keyOf (n : ℕ) (w : LSched) : List ℕ := (List.range n).filter fun j => decide (j ∈ w.map (·.1))
def entriesB (K fuel : ℕ) (pl : PartL) (L : LInst) (k : ℕ) : List CfgEntry :=
  (((List.range fuel).map (candW pl L fuel k)).filter (accept K pl L k)).map
    fun w => (keyOf L.2.length w, w)
def cfgB (K fuel : ℕ) (pl : PartL) (L : LInst) (k : ℕ) : List CfgEntry :=
  (entriesB K fuel pl L k).eraseDupsBy fun a b => decide (a.1 = b.1)
def cfgF (x : ℕ × ℕ × PartL × LInst) : CfgL :=
  (List.range x.2.2.1.2.length).map fun k => cfgB x.1 x.2.1 x.2.2.1 x.2.2.2 k
end CoordBoundaries.Throughput.M1.R1
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1.R1
open Alg
theorem job_ofInst (I : Instance) (j : Fin I.n) : job (ofInst I) j = (I.p j, I.r j, I.d j) := by
  unfold job ofInst
  simp [List.getD_eq_getElem?_getD]
theorem len_ofInst (I : Instance) : (ofInst I).2.length = I.n := by simp [ofInst]
theorem card_filter_fin (n : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (Finset.univ.filter fun k : Fin n => f k).card = ((List.range n).filter fun k => decide (f k)).length := by
  have h1 : (Finset.univ.filter fun k : Fin n => f k).card =
      ((Finset.range n).filter f).card := by
    refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ha ⊢; exact ⟨a.2, ha⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb; simp at hb; exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  rw [h1]
  have : (Finset.range n).filter f = ((List.range n).filter fun k => decide (f k)).toFinset := by
    ext x; simp
  rw [this, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
section
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hP : PartOf pl P)
include hP
theorem loB_eq (k : Fin P.len) : loB pl k = P.lo k := by
  unfold loB Partition.lo
  have := hP.2.2.1 k.castSucc
  simpa using this
theorem hiB_eq (k : Fin P.len) : hiB pl k = P.hi k := by
  unfold hiB Partition.hi
  have := hP.2.2.1 k.succ
  simpa using this
theorem sb_eq (k : Fin P.len) : pl.2.getD k 0 = P.sb k := hP.2.2.2 k
theorem blL_eq (j : Fin I.n) : blL pl (ofInst I) j = P.BL j := by
  unfold blL Partition.BL
  rw [hP.1, job_ofInst, ← card_filter_fin P.len (fun k => hiB pl k ≤ I.r j)]
  congr 1; ext k; simp [hiB_eq hP]
theorem brL_eq (j : Fin I.n) : brL pl (ofInst I) j = P.BR j := by
  unfold brL Partition.BR
  rw [hP.1, job_ofInst, ← card_filter_fin P.len (fun k => hiB pl k < I.d j)]
  congr 1; ext k; simp [hiB_eq hP]
theorem spansB_iff (j : Fin I.n) (k : Fin P.len) :
    spansB pl (ofInst I) j k = true ↔ P.SpansSuperOf j k := by
  unfold spansB Partition.SpansSuperOf Partition.BlockInWindow
  rw [hP.1]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq, job_ofInst]
  constructor
  · intro h k' hk'
    rcases h k' k'.2 with h1 | h1
    · exact absurd (by rw [sb_eq hP, sb_eq hP]; exact hk') h1
    · rw [← loB_eq hP, ← hiB_eq hP]; exact h1
  · intro h k' hk'
    by_cases hs : pl.2.getD k' 0 = pl.2.getD k 0
    · right
      have := h ⟨k', hk'⟩ (by rw [← sb_eq hP, ← sb_eq hP]; exact hs)
      rw [← loB_eq hP, ← hiB_eq hP] at this; exact this
    · left; exact hs
theorem eligB_iff (j : Fin I.n) (k : Fin P.len) :
    eligB pl (ofInst I) j k = true ↔ P.Eligible j k := by
  unfold eligB Partition.Eligible Partition.IsLocal Partition.IsGlobal
  rw [blL_eq hP, brL_eq hP]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, spansB_iff hP, or_assoc, ne_eq]
end
end CoordBoundaries.Throughput.M1.R1
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1.R1
open Alg
theorem clip_fst (pl : PartL) (k : ℕ) (L : LInst) : (clipL pl k L).1 = L.1 := rfl
theorem clip_len (pl : PartL) (k : ℕ) (L : LInst) : (clipL pl k L).2.length = L.2.length := by
  simp [clipL]
theorem job_clip (pl : PartL) (k : ℕ) (L : LInst) (j : ℕ) (hj : j < L.2.length) :
    job (clipL pl k L) j = ((job L j).1, max (job L j).2.1 (loB pl k), min (job L j).2.2 (hiB pl k)) := by
  unfold job clipL
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
theorem feasB_unpack {L : LInst} {w : LSched} (h : feasB L w = true) :
    (w.map (·.1)).Nodup ∧
    (∀ t ∈ w, t.1 < L.2.length ∧ t.2.1 < L.1 ∧ (job L t.1).2.1 ≤ t.2.2 ∧
      t.2.2 + (job L t.1).1 ≤ (job L t.1).2.2) ∧
    (∀ t ∈ w, ∀ u ∈ w, t.1 = u.1 ∨ t.2.1 ≠ u.2.1 ∨ t.2.2 + (job L t.1).1 ≤ u.2.2 ∨
      u.2.2 + (job L u.1).1 ≤ t.2.2) := by
  unfold feasB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun t ht => ?_, fun t ht u hu => ?_⟩
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h2 t ht; exact ⟨a, b, c, d⟩
  · rcases h3 t ht u hu with ((a | a) | a) | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr a))
theorem eq_of_key {w : LSched} (hnd : (w.map (·.1)).Nodup) {t u : ℕ × ℕ × ℕ}
    (ht : t ∈ w) (hu : u ∈ w) (h : t.1 = u.1) : t = u :=
  List.inj_on_of_nodup_map hnd ht hu h
theorem mem_jobsF (n : ℕ) (l : List ℕ) (j : Fin n) : j ∈ jobsF n l ↔ (j : ℕ) ∈ l := by
  unfold jobsF
  simp only [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with hh
    · cases h; exact ha
  · intro h; exact ⟨j, h, by simp⟩
theorem card_jobsF (n : ℕ) (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ j ∈ l, j < n) :
    (jobsF n l).card = l.length := by
  unfold jobsF
  have hmap : (l.filterMap fun j => if h : j < n then some (⟨j, h⟩ : Fin n) else none).map Fin.val = l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha := hlt a (by simp)
      simp only [List.filterMap_cons, dif_pos ha, List.map_cons]
      rw [ih hnd.of_cons (fun j hj => hlt j (by simp [hj]))]
  have hnd' : (l.filterMap fun j => if h : j < n then some (⟨j, h⟩ : Fin n) else none).Nodup := by
    rw [← hmap] at hnd; exact List.Nodup.of_map _ hnd
  rw [List.toFinset_card_of_nodup hnd']
  conv_rhs => rw [← hmap]
  simp
theorem mem_keyOf (n : ℕ) (w : LSched) (x : ℕ) : x ∈ keyOf n w ↔ x < n ∧ x ∈ w.map (·.1) := by
  unfold keyOf; simp
theorem keyOf_nodup (n : ℕ) (w : LSched) : (keyOf n w).Nodup := List.nodup_range.filter _
theorem keyOf_length (n : ℕ) (w : LSched) (hnd : (w.map (·.1)).Nodup) (hlt : ∀ t ∈ w, t.1 < n) :
    (keyOf n w).length = w.length := by
  have : (keyOf n w).Perm (w.map (·.1)) := by
    rw [List.perm_ext_iff_of_nodup (keyOf_nodup n w) hnd]
    intro x; rw [mem_keyOf]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h; exact hlt t ht
  rw [this.length_eq, List.length_map]
theorem schedOf_some {I : Instance} {w : LSched} (hnd : (w.map (·.1)).Nodup)
    (hm : ∀ t ∈ w, t.2.1 < I.m) (j : Fin I.n) (i : Fin I.m) (S : ℝ) :
    schedOf I w j = some (i, S) ↔ ∃ t ∈ w, t.1 = j ∧ t.2.1 = i ∧ (t.2.2 : ℝ) = S := by
  unfold schedOf
  constructor
  · intro h
    split at h
    · cases h
    · rename_i t ht
      have htw := List.mem_of_find?_eq_some ht
      have hk := List.find?_some ht
      simp only [decide_eq_true_eq] at hk
      split_ifs at h with hh
      cases h
      exact ⟨t, htw, hk, rfl, rfl⟩
  · rintro ⟨t, ht, h1, h2, h3⟩
    have hf : (w.find? fun t => decide (t.1 = (j : ℕ))).isSome := by
      rw [List.find?_isSome]; exact ⟨t, ht, by simp [h1]⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hf
    have huw := List.mem_of_find?_eq_some hu
    have hk := List.find?_some hu
    simp only [decide_eq_true_eq] at hk
    have := eq_of_key hnd huw ht (by rw [hk, h1])
    subst this
    simp only [hu]
    rw [dif_pos (hm u huw)]
    exact congrArg some (Prod.ext (Fin.ext h2) h3)
theorem schedOf_isSome {I : Instance} {w : LSched} (hnd : (w.map (·.1)).Nodup)
    (hm : ∀ t ∈ w, t.2.1 < I.m) (j : Fin I.n) :
    (schedOf I w j).isSome ↔ (j : ℕ) ∈ w.map (·.1) := by
  constructor
  · intro h
    obtain ⟨⟨i, S⟩, hs⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, ht, h1, -⟩ := (schedOf_some hnd hm j i S).1 hs
    exact List.mem_map.2 ⟨t, ht, h1⟩
  · intro h
    obtain ⟨t, ht, h1⟩ := List.mem_map.1 h
    have hs := (schedOf_some hnd hm j ⟨t.2.1, hm t ht⟩ t.2.2).2 ⟨t, ht, h1, rfl, rfl⟩
    rw [hs]; rfl
section
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hP : PartOf pl P)
include hP
theorem accept_sound (hI : I.Valid) (K : ℕ) (k : Fin P.len) (w : LSched)
    (ha : accept K pl (ofInst I) k w = true) :
    (keyOf I.n w).Nodup ∧ (∀ j ∈ keyOf I.n w, j < I.n) ∧
    P.WitnessIn k (jobsF I.n (keyOf I.n w)) (schedOf I w) ∧ (∀ t ∈ w, t.1 ∈ keyOf I.n w) ∧
    P.IsConfig K k (jobsF I.n (keyOf I.n w)) := by
  unfold accept at ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
  obtain ⟨⟨hf, hK⟩, hel⟩ := ha
  obtain ⟨hnd, hw, hov⟩ := feasB_unpack hf
  rw [clip_len, len_ofInst, clip_fst] at *
  have hw' : ∀ t ∈ w, t.1 < I.n ∧ t.2.1 < I.m := fun t ht => by
    have := hw t ht; exact ⟨this.1, this.2.1⟩
  have hjob : ∀ t ∈ w, ∃ j : Fin I.n, (j : ℕ) = t.1 ∧ job (clipL pl k (ofInst I)) t.1 =
      (I.p j, max (I.r j) (P.lo k), min (I.d j) (P.hi k)) := by
    intro t ht
    refine ⟨⟨t.1, (hw' t ht).1⟩, rfl, ?_⟩
    rw [job_clip _ _ _ _ (by rw [len_ofInst]; exact (hw' t ht).1)]
    have e := job_ofInst I ⟨t.1, (hw' t ht).1⟩
    simp only [Fin.val_mk] at e
    rw [e, loB_eq hP, hiB_eq hP]
  have hm : ∀ t ∈ w, t.2.1 < I.m := fun t ht => (hw' t ht).2
  have hkey : ∀ x, x ∈ keyOf I.n w ↔ x ∈ w.map (·.1) := by
    intro x; rw [mem_keyOf]
    constructor
    · exact fun h => h.2
    · intro h; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h; exact ⟨(hw' t ht).1, h⟩
  have hsch : scheduled (schedOf I w) = jobsF I.n (keyOf I.n w) := by
    ext j
    simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and, mem_jobsF, hkey]
    exact schedOf_isSome hnd hm j
  have hwin : P.WitnessIn k (jobsF I.n (keyOf I.n w)) (schedOf I w) := by
    refine ⟨⟨?_, ?_⟩, hsch, ?_⟩
    · intro j i S hs
      obtain ⟨t, ht, h1, h2, h3⟩ := (schedOf_some hnd hm j i S).1 hs
      obtain ⟨j', hj', hjt⟩ := hjob t ht
      have hjj : j' = j := Fin.ext (hj'.trans h1)
      subst hjj
      have := hw t ht
      rw [hjt] at this
      simp only at this
      rw [← h3]
      constructor
      · have : (I.r j' : ℝ) ≤ t.2.2 := by exact_mod_cast le_trans (le_max_left _ _) this.2.2.1
        exact this
      · have : t.2.2 + I.p j' ≤ I.d j' := le_trans this.2.2.2 (min_le_left _ _)
        exact_mod_cast this
    · intro j j2 i S S' hne hs hs'
      obtain ⟨t, ht, h1, h2, h3⟩ := (schedOf_some hnd hm j i S).1 hs
      obtain ⟨u, hu, g1, g2, g3⟩ := (schedOf_some hnd hm j2 i S').1 hs'
      obtain ⟨j', hj', hjt⟩ := hjob t ht
      obtain ⟨j2', hj2', hj2t⟩ := hjob u hu
      have e1 : j' = j := Fin.ext (hj'.trans h1)
      have e2 : j2' = j2 := Fin.ext (hj2'.trans g1)
      subst e1 e2
      rcases hov t ht u hu with h | h | h | h
      · exact absurd (Fin.ext (hj'.trans (h.trans hj2'.symm))) hne
      · exact absurd (h2.trans g2.symm) h
      · left; rw [hjt] at h; simp only at h; rw [← h3, ← g3]; exact_mod_cast h
      · right; rw [hj2t] at h; simp only at h; rw [← h3, ← g3]; exact_mod_cast h
    · intro j i S hs
      obtain ⟨t, ht, h1, h2, h3⟩ := (schedOf_some hnd hm j i S).1 hs
      obtain ⟨j', hj', hjt⟩ := hjob t ht
      have e1 : j' = j := Fin.ext (hj'.trans h1)
      subst e1
      have := hw t ht
      rw [hjt] at this
      simp only at this
      rw [← h3]
      constructor
      · exact_mod_cast le_trans (le_max_right _ _) this.2.2.1
      · have : t.2.2 + I.p j' ≤ P.hi k := le_trans this.2.2.2 (min_le_right _ _)
        exact_mod_cast this
  have hlt : ∀ j ∈ keyOf I.n w, j < I.n := fun j hj => ((mem_keyOf _ _ _).1 hj).1
  refine ⟨keyOf_nodup _ _, hlt, hwin, fun t ht => (hkey _).2 (List.mem_map.2 ⟨t, ht, rfl⟩), ?_, ?_, ⟨_, hwin⟩⟩
  · rw [card_jobsF _ _ (keyOf_nodup _ _) hlt, keyOf_length _ _ hnd (fun t ht => (hw' t ht).1)]
    exact hK
  · intro j hj
    rw [mem_jobsF, hkey] at hj
    obtain ⟨t, ht, h1⟩ := List.mem_map.1 hj
    have := hel t ht
    rw [h1] at this
    exact (eligB_iff hP j k).1 this
end
end CoordBoundaries.Throughput.M1.R1
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1.R1
open Alg
theorem capOf_ge_aux (l : List (ℕ × ℕ × ℕ)) (c : ℕ) :
    c ≤ l.foldl (fun c t => max c t.2.2) c ∧ ∀ t ∈ l, t.2.2 ≤ l.foldl (fun c t => max c t.2.2) c := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max c a.2.2)
    refine ⟨le_trans (le_max_left _ _) h1, fun t ht => ?_⟩
    rcases ht with rfl | ht
    · exact le_trans (le_max_right _ _) h1
    · exact h2 t ht
theorem capOf_ge (L : LInst) (j : ℕ) (hj : j < L.2.length) : (job L j).2.2 ≤ Ex.capOf L := by
  unfold job Ex.capOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact (capOf_ge_aux L.2 0).2 _ (List.getElem_mem hj)
def relS (a b : ℕ × ℕ × ℝ) : Prop := a.2.2 ≤ b.2.2
instance : Std.Total relS := ⟨fun a b => le_total a.2.2 b.2.2⟩
instance : IsTrans (ℕ × ℕ × ℝ) relS := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
section
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hP : PartOf pl P)
include hP
theorem config_found (hI : I.Valid) (K fuel : ℕ) (hfuel : (I.n + 2) ^ (2 * K) ≤ fuel)
    (k : Fin P.len) (C : Finset (Fin I.n)) (hC : P.IsConfig K k C) :
    ∃ t < fuel, accept K pl (ofInst I) k (candW pl (ofInst I) fuel k t) = true ∧
      jobsF I.n (keyOf I.n (candW pl (ofInst I) fuel k t)) = C := by
  obtain ⟨hcard, hel, w0, ⟨hw0win, hw0ov⟩, hsch, hexec⟩ := hC
  set Lc := clipL pl k (ofInst I) with hLc
  let f : Fin I.n → ℕ × ℝ := fun j => match w0 j with
    | some (i, S) => ((i : ℕ), S)
    | none => (0, 0)
  have hf : ∀ j ∈ C, ∃ i : Fin I.m, w0 j = some (i, (f j).2) ∧ (f j).1 = i := by
    intro j hj
    rw [← hsch] at hj
    simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨⟨i, S⟩, hs⟩ := Option.isSome_iff_exists.1 hj
    refine ⟨i, ?_, ?_⟩ <;> simp [f, hs]
  let Mset : Finset ℕ := C.image fun j => (f j).1
  let rank : ℕ → ℕ := fun i => (Mset.filter (· < i)).card
  have hrank_lt : ∀ i ∈ Mset, rank i < Mset.card := by
    intro i hi
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hi; simp at this
  have hrank_le : ∀ i, rank i ≤ i := by
    intro i
    calc rank i ≤ (Finset.range i).card :=
          Finset.card_le_card (fun x hx => by simp at hx ⊢; exact hx.2)
      _ = i := Finset.card_range i
  have hrank_inj : ∀ i ∈ Mset, ∀ i' ∈ Mset, rank i = rank i' → i = i' := by
    intro i hi i' hi' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : rank i < rank i' := by
        apply Finset.card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩
        · have := hsub (show i ∈ Mset.filter (· < i') by simp [hi, hlt]); simp at this
      omega
    · have : rank i' < rank i := by
        apply Finset.card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩
        · have := hsub (show i' ∈ Mset.filter (· < i) by simp [hi', hlt]); simp at this
      omega
  have hMcard : Mset.card ≤ C.card := Finset.card_image_le
  let a : Fin I.n → ℕ × ℕ × ℝ := fun j => ((j : ℕ), rank (f j).1, (f j).2)
  let l0 := C.toList.map a
  let l := l0.insertionSort relS
  have hperm : l.Perm l0 := List.perm_insertionSort _ _
  have hmemC : ∀ x ∈ l, ∃ j ∈ C, x = a j := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (hperm.subset hx)
    exact ⟨j, Finset.mem_toList.1 hj, rfl⟩
  have hjobs : l.map (·.1) |>.Perm (C.toList.map Fin.val) := by
    have := hperm.map (·.1)
    simpa [l0, a, List.map_map, Function.comp_def] using this
  have hnd : (l.map (·.1)).Nodup := hjobs.nodup_iff.2 (C.nodup_toList.map Fin.val_injective)
  have hlen : l.length = C.card := by
    rw [hperm.length_eq]; simp [l0]
  have hjobc : ∀ j : Fin I.n, job Lc j = (I.p j, max (I.r j) (P.lo k), min (I.d j) (P.hi k)) := by
    intro j
    rw [hLc, job_clip _ _ _ _ (by rw [len_ofInst]; exact j.2), job_ofInst, loB_eq hP, hiB_eq hP]
  have hreal : Ex.RealOK Lc l := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := hmemC x hx
      obtain ⟨i, hw, -⟩ := hf j hj
      have hwin := hw0win j i _ hw
      have hex := hexec j i _ hw
      simp only [a, hjobc]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; exact max_le hwin.1 hex.1
      · push_cast; exact le_min hwin.2 hex.2
      · have := capOf_ge Lc j (by rw [hLc, clip_len, len_ofInst]; exact j.2)
        rw [hjobc] at this; exact this
    · have h1 : l.Pairwise relS := List.pairwise_insertionSort relS l0
      have h2 : l.Pairwise (fun x y : ℕ × ℕ × ℝ => x.1 ≠ y.1) := List.pairwise_map.1 hnd
      refine (h1.and h2).imp_of_mem fun {x y} hx hy ⟨hxy, hne⟩ hm => ?_
      obtain ⟨j, hj, rfl⟩ := hmemC x hx
      obtain ⟨j', hj', rfl⟩ := hmemC y hy
      obtain ⟨i, hw, hfi⟩ := hf j hj
      obtain ⟨i', hw', hfi'⟩ := hf j' hj'
      simp only [a, relS] at hxy hne hm ⊢
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      have hii : i = i' := by
        have := hrank_inj _ (Finset.mem_image_of_mem _ hj) _ (Finset.mem_image_of_mem _ hj') hm
        exact Fin.ext (hfi.symm.trans (this.trans hfi'))
      subst hii
      rw [hjobc]
      rcases hw0ov j j' i _ _ hjj hw hw' with h | h
      · exact h
      · have hp : (1 : ℝ) ≤ I.p j' := by exact_mod_cast (hI j').1
        linarith
  have hlt : ∀ x ∈ l, x.1 < Lc.2.length ∧ x.2.1 < Lc.1 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := hmemC x hx
    obtain ⟨i, _, hfi⟩ := hf j hj
    refine ⟨by rw [hLc, clip_len, len_ofInst]; exact j.2, ?_⟩
    show rank (f j).1 < I.m
    exact lt_of_le_of_lt (hrank_le _) (hfi ▸ i.2)
  obtain ⟨hfeas, hglen⟩ := Ex.greedy_feas Lc l hreal hnd hlt
  have hgmap : (Ex.greedy Lc (l.map Ex.pr)).map (·.1) = l.map (·.1) :=
    Ex.forall₂_map_fst (R := Ex.Rg Lc) (fun t b h => h.1) (Ex.greedy_inv Lc l hreal).1
  set ps := l.map Ex.pr with hps
  have hps_lt : ∀ x ∈ ps, x.1 < I.n ∧ x.2 < I.n := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := hmemC y hy
    refine ⟨j.2, ?_⟩
    show rank (f j).1 < I.n
    exact lt_of_lt_of_le (hrank_lt _ (Finset.mem_image_of_mem _ hj))
      (le_trans hMcard (by simpa using C.card_le_univ))
  have hpslen : ps.length = C.card := by rw [hps, List.length_map, hlen]
  have hdec : Ex.decode I.n fuel (Ex.code I.n ps) = ps := by
    by_cases hnil : ps = []
    · rw [hnil]; unfold Ex.decode; simp [Ex.code, Ex.iterate_dstep_zero]
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ps hnil
      apply Ex.decode_eq I.n fuel (by have := (hps_lt x hx).1; omega) ps hps_lt
      rw [hpslen]
      calc C.card ≤ K := hcard
        _ ≤ 2 ^ (2 * K) := le_of_lt (lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        _ ≤ (I.n + 2) ^ (2 * K) := Nat.pow_le_pow_left (by omega) _
        _ ≤ fuel := hfuel
  have hcode : Ex.code I.n ps < fuel := by
    have h1 := Ex.code_lt I.n ps hps_lt
    calc Ex.code I.n ps < (I.n * I.n + 1) ^ ps.length := h1
      _ ≤ (I.n * I.n + 1) ^ K := Nat.pow_le_pow_right (by omega) (by rw [hpslen]; exact hcard)
      _ ≤ ((I.n + 2) ^ 2) ^ K := Nat.pow_le_pow_left (by nlinarith) _
      _ = (I.n + 2) ^ (2 * K) := by rw [← pow_mul]
      _ ≤ fuel := hfuel
  have hcand : candW pl (ofInst I) fuel k (Ex.code I.n ps) = Ex.greedy Lc ps := by
    unfold candW; rw [len_ofInst, hdec]
  refine ⟨Ex.code I.n ps, hcode, ?_, ?_⟩
  · rw [hcand]
    unfold accept
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hfeas, by rw [hglen, hlen]; exact hcard⟩, fun x hx => ?_⟩
    have hx1 : x.1 ∈ l.map (·.1) := hgmap ▸ List.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hx1
    obtain ⟨j, hj, rfl⟩ := hmemC y hy
    rw [← hyx]
    exact (eligB_iff hP j k).2 (hel j hj)
  · rw [hcand]
    ext j
    rw [mem_jobsF, mem_keyOf, hgmap]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨y, hy, hyj⟩ := List.mem_map.1 h
      obtain ⟨j', hj', rfl⟩ := hmemC y hy
      have : j' = j := Fin.ext hyj
      exact this ▸ hj'
    · intro hj
      refine ⟨j.2, ?_⟩
      exact hjobs.symm.subset (List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩)
end
end CoordBoundaries.Throughput.M1.R1
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1.R1
open Alg
theorem mem_entriesB {K fuel : ℕ} {pl : PartL} {L : LInst} {k : ℕ} {c : CfgEntry} :
    c ∈ entriesB K fuel pl L k ↔ ∃ t < fuel, accept K pl L k (candW pl L fuel k t) = true ∧
      c = (keyOf L.2.length (candW pl L fuel k t), candW pl L fuel k t) := by
  unfold entriesB
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨w, ⟨⟨t, ht, rfl⟩, ha⟩, rfl⟩; exact ⟨t, ht, ha, rfl⟩
  · rintro ⟨t, ht, ha, rfl⟩; exact ⟨_, ⟨⟨t, ht, rfl⟩, ha⟩, rfl⟩
theorem keyOf_eq_of_jobsF {n : ℕ} {w w' : LSched}
    (h : jobsF n (keyOf n w) = jobsF n (keyOf n w')) : keyOf n w = keyOf n w' := by
  unfold keyOf
  apply List.filter_congr
  intro x hx
  rw [List.mem_range] at hx
  have h1 := mem_jobsF n (keyOf n w) ⟨x, hx⟩
  have h2 := mem_jobsF n (keyOf n w') ⟨x, hx⟩
  rw [h] at h1
  have h3 := h1.symm.trans h2
  simp only [mem_keyOf, hx, true_and] at h3
  simp only [h3]
section
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hP : PartOf pl P)
include hP
theorem cfgF_correct (hI : I.Valid) (K fuel : ℕ) (hfuel : (I.n + 2) ^ (2 * K) ≤ fuel) :
    CfgOK I P K (cfgF (K, fuel, pl, ofInst I)) := by
  refine ⟨by simp [cfgF, hP.1], fun k => ?_⟩
  have hget : (cfgF (K, fuel, pl, ofInst I)).getD k [] = cfgB K fuel pl (ofInst I) k := by
    unfold cfgF
    have hk : (k : ℕ) < pl.2.length := by rw [hP.1]; exact k.2
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hget]
  have hsub : ∀ c ∈ cfgB K fuel pl (ofInst I) k, c ∈ entriesB K fuel pl (ofInst I) k :=
    fun c hc => (List.eraseDupsBy_sublist _).subset hc
  have hsound : ∀ c ∈ cfgB K fuel pl (ofInst I) k, ∃ w, accept K pl (ofInst I) k w = true ∧
      c = (keyOf I.n w, w) := by
    intro c hc
    obtain ⟨t, -, ha, rfl⟩ := mem_entriesB.1 (hsub c hc)
    exact ⟨_, ha, by rw [len_ofInst]⟩
  refine ⟨?_, fun C => ?_, fun c hc => ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]  
    refine (List.pairwise_eraseDupsBy (r := fun a b : CfgEntry => decide (a.1 = b.1)) _).imp_of_mem
      fun {a b} ha hb hab heq => ?_
    obtain ⟨w, -, rfl⟩ := hsound a ha
    obtain ⟨w', -, rfl⟩ := hsound b hb
    have := keyOf_eq_of_jobsF heq
    simp [this] at hab
  · constructor
    · intro hC
      have hC' : P.IsConfig K k C := by
        simpa [Partition.configs] using hC
      obtain ⟨t, ht, ha, hj⟩ := config_found hP hI K fuel hfuel k C hC'
      have he : (keyOf I.n (candW pl (ofInst I) fuel k t), candW pl (ofInst I) fuel k t) ∈
          entriesB K fuel pl (ofInst I) k :=
        mem_entriesB.2 ⟨t, ht, ha, by rw [len_ofInst]⟩
      obtain ⟨b, hb, hrel⟩ := List.exists_mem_eraseDupsBy
        (r := fun a b : CfgEntry => decide (a.1 = b.1)) he
      refine ⟨b, hb, ?_⟩
      rcases hrel with h | h
      · rw [← h]; exact hj
      · simp only [decide_eq_true_eq] at h
        rw [← h]; exact hj
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨w, ha, rfl⟩ := hsound c hc
      have := (accept_sound hP hI K k w ha).2.2.2.2
      simpa [Partition.configs] using this
  · obtain ⟨w, ha, rfl⟩ := hsound c hc
    obtain ⟨h1, h2, h3, h4, -⟩ := accept_sound hP hI K k w ha
    exact ⟨h1, h2, h3, h4⟩
end
end CoordBoundaries.Throughput.M1.R1
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1.R1.Ex
open CoordBoundaries.Throughput.Alg
abbrev encT : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
abbrev encP2 : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
abbrev encPP : List (ℕ × ℕ) ↪ List Bool := encList encP2
@[fun_prop]
theorem getD_bin {γ α : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {i : γ → ℕ} (d : α)
    (hl : ComputableInPolyTime l encIn (encList encA)) (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => (l x).getD (i x) d) encIn encA :=
  ComputableInPolyTime.listGetD_binary d hl hi
@[fun_prop]
theorem max_bin {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => max (a x) (b x)) encIn encNat := by
  have : (fun x => max (a x) (b x)) = fun x => if a x ≤ b x then b x else a x := by
    funext x; exact max_def _ _
  rw [this]; fun_prop
@[fun_prop]
theorem min_bin {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => min (a x) (b x)) encIn encNat := by
  have : (fun x => min (a x) (b x)) = fun x => if a x ≤ b x then a x else b x := by
    funext x; exact min_def _ _
  rw [this]; fun_prop
theorem len_encNat (a : ℕ) : (encNat a).length = Nat.size a := by
  simp [Nat.size_eq_bits_len]
theorem size_mono {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h
theorem size_max (a b : ℕ) : Nat.size (max a b) ≤ Nat.size a + Nat.size b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega
theorem size_add (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ (Nat.size a) ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ (Nat.size b) ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_succ]; omega
theorem elem_le {α : Type} (enc : α ↪ List Bool) (l : List α) (a : α) (h : a ∈ l) :
    (enc a).length ≤ (encList enc l).length :=
  SizedListEncoding.length_elem_le l a h
theorem len_le_enc {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length :=
  SizedListEncoding.length_le (encA := enc) (encL := encList enc) l
theorem encList_append' {α : Type} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  induction l₁ with
  | nil => rw [List.nil_append, show encList enc ([] : List α) = [] from rfl]; simp
  | cons a l ih => simp only [List.cons_append, encList_cons, List.length_append, ih]; omega
theorem job_poly : ComputableInPolyTime (fun x : LInst × ℕ => job x.1 x.2) (encPair encL encNat) encT := by
  unfold job
  exact getD_bin (0, 0, 0) (by fun_prop) (by fun_prop)
@[fun_prop]
theorem job_poly' {γ : Type} {encIn : γ ↪ List Bool} {L : γ → LInst} {j : γ → ℕ}
    (hL : ComputableInPolyTime L encIn encL) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => job (L x) (j x)) encIn encT := by
  have h := job_poly.comp (hL.prod hj)
  exact h
theorem job_size (L : LInst) (j : ℕ) : (encT (job L j)).length ≤ (encL L).length + 5 := by
  unfold job
  by_cases h : j < L.2.length
  · rw [List.getD_eq_getElem _ _ h]
    have := elem_le encT L.2 _ (List.getElem_mem h)
    have h2 := length_le_encPair_right encNat (encList encT) L
    change _ ≤ (encPair encNat (encList encT) L).length + 5
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp
theorem enc_le_pair_left {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) (p : α × β) :
    (e1 p.1).length ≤ (encPair e1 e2 p).length := length_le_encPair_left e1 e2 p
theorem enc_le_pair_right {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) (p : α × β) :
    (e2 p.2).length ≤ (encPair e1 e2 p).length := length_le_encPair_right e1 e2 p
theorem capOf_poly : ComputableInPolyTime capOf encL encNat := by
  unfold capOf
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encT) (encL := encList encT)
    (list := fun L : LInst => L.2) (init := fun _ => 0) (step := fun _ c t => max c t.2.2)
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun L => (encL L).length) ⟨PolyBounded.of_forall_le 1 1 (fun L => by nlinarith), ?_⟩
  intro L c t ht
  simp only [len_encNat]
  have h1 := size_max c t.2.2
  have h2 := elem_le encT L.2 t ht
  have h3 := enc_le_pair_right encNat (encList encT) L
  have h4 : (encNat t.2.2).length ≤ (encT t).length := by
    have a := enc_le_pair_right encNat (encPair encNat encNat) t
    have b := enc_le_pair_right encNat encNat t.2
    change (encNat t.2.2).length ≤ (encPair encNat (encPair encNat encNat) t).length
    omega
  rw [len_encNat] at h4
  change _ ≤ _ + (encPair encNat (encList encT) L).length
  omega
@[fun_prop]
theorem capOf_poly' {γ : Type} {encIn : γ ↪ List Bool} {L : γ → LInst}
    (hL : ComputableInPolyTime L encIn encL) :
    ComputableInPolyTime (fun x => capOf (L x)) encIn encNat := by
  have h := capOf_poly.comp hL
  exact h
abbrev encEIn : (LInst × LSched × ℕ) ↪ List Bool := encPair encL (encPair encS encNat)
theorem endOn_poly : ComputableInPolyTime (fun x : LInst × LSched × ℕ => endOn x.1 x.2.1 x.2.2)
    encEIn encNat := by
  unfold endOn
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encT) (encL := encList encT)
    (list := fun x : LInst × LSched × ℕ => x.2.1) (init := fun _ => 0)
    (step := fun x e t => if t.2.1 = x.2.2 then max e (t.2.2 + (job x.1 t.1).1) else e)
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun x => 3 * (encEIn x).length + 6)
    ⟨PolyBounded.of_forall_le 9 1 (fun L => by nlinarith), ?_⟩
  intro x e t ht
  split_ifs
  · simp only [len_encNat]
    have h1 := size_max e (t.2.2 + (job x.1 t.1).1)
    have h1' := size_add t.2.2 (job x.1 t.1).1
    have h2 := elem_le encT x.2.1 t ht
    have h3 : (encList encT x.2.1).length ≤ (encEIn x).length := by
      have a := enc_le_pair_right encL (encPair encS encNat) x
      have b := enc_le_pair_left encS encNat x.2
      change (encS x.2.1).length ≤ (encPair encL (encPair encS encNat) x).length
      omega
    have h4 : (encNat t.2.2).length ≤ (encT t).length := by
      have a := enc_le_pair_right encNat (encPair encNat encNat) t
      have b := enc_le_pair_right encNat encNat t.2
      change (encNat t.2.2).length ≤ (encPair encNat (encPair encNat encNat) t).length
      omega
    have h5 := job_size x.1 t.1
    have h6 : (encNat (job x.1 t.1).1).length ≤ (encT (job x.1 t.1)).length :=
      enc_le_pair_left encNat (encPair encNat encNat) _
    have h7 : (encL x.1).length ≤ (encEIn x).length := enc_le_pair_left encL (encPair encS encNat) x
    rw [len_encNat] at h4 h6
    omega
  · omega
@[fun_prop]
theorem endOn_poly' {γ : Type} {encIn : γ ↪ List Bool} {L : γ → LInst} {acc : γ → LSched}
    {i : γ → ℕ} (hL : ComputableInPolyTime L encIn encL) (ha : ComputableInPolyTime acc encIn encS)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => endOn (L x) (acc x) (i x)) encIn encNat := by
  have h := endOn_poly.comp (hL.prod (ha.prod hi))
  exact h
theorem capOf_cases_aux : ∀ (l : List (ℕ × ℕ × ℕ)) (c : ℕ),
    l.foldl (fun c t => max c t.2.2) c = c ∨ ∃ t ∈ l, l.foldl (fun c t => max c t.2.2) c = t.2.2
  | [], c => by simp
  | t :: l, c => by
    simp only [List.foldl_cons, List.mem_cons]
    rcases capOf_cases_aux l (max c t.2.2) with h | ⟨u, hu, h⟩
    · rw [h]
      rcases le_total c t.2.2 with hle | hle
      · right; exact ⟨t, Or.inl rfl, max_eq_right hle⟩
      · left; exact max_eq_left hle
    · right; exact ⟨u, Or.inr hu, h⟩
theorem capOf_size (L : LInst) : Nat.size (capOf L) ≤ (encL L).length := by
  rcases capOf_cases_aux L.2 0 with h | ⟨t, ht, h⟩
  · unfold capOf; rw [h]; simp
  · unfold capOf; rw [h]
    have h2 := elem_le encT L.2 t ht
    have h3 := enc_le_pair_right encNat (encList encT) L
    have a := enc_le_pair_right encNat (encPair encNat encNat) t
    have b := enc_le_pair_right encNat encNat t.2
    rw [len_encNat] at b
    change (encPair encNat (encPair encNat encNat) t).length ≤ _ at h2
    change _ ≤ (encPair encNat (encList encT) L).length
    change _ ≤ (encPair encNat (encPair encNat encNat) t).length at a
    omega
abbrev encGIn : (LInst × List (ℕ × ℕ)) ↪ List Bool := encPair encL encPP
theorem greedy_poly : ComputableInPolyTime (fun x : LInst × List (ℕ × ℕ) => greedy x.1 x.2)
    encGIn encS := by
  unfold greedy gstep
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encP2) (encL := encPP)
    (list := fun x : LInst × List (ℕ × ℕ) => x.2) (init := fun _ => [])
    (step := fun x acc ji => acc ++ [(ji.1, ji.2,
      min (capOf x.1) (max (endOn x.1 acc ji.2) (job x.1 ji.1).2.1))])
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun x => 20 * (encGIn x).length + 10)
    ⟨PolyBounded.of_forall_le 30 1 (fun L => by nlinarith), ?_⟩
  intro x acc ji hji
  rw [encList_append']
  have h1 := elem_le encP2 x.2 ji hji
  change (encP2 ji).length ≤ (encPP x.2).length at h1
  have h2 : (encPP x.2).length ≤ (encGIn x).length := enc_le_pair_right encL encPP x
  have h3 := capOf_size x.1
  have h4 : (encL x.1).length ≤ (encGIn x).length := enc_le_pair_left encL encPP x
  set v := min (capOf x.1) (max (endOn x.1 acc ji.2) (job x.1 ji.1).2.1)
  have h5 : Nat.size v ≤ Nat.size (capOf x.1) := size_mono (min_le_left _ _)
  have h6 : (encP2 ji).length = 2 * Nat.size ji.1 + 1 + Nat.size ji.2 := by
    show (encPair encNat encNat ji).length = _
    rw [length_encPair, len_encNat, len_encNat]
  have he : (encT (ji.1, ji.2, v)).length ≤ 2 * (encP2 ji).length + Nat.size v + 2 := by
    show (encPair encNat (encPair encNat encNat) (ji.1, ji.2, v)).length ≤ _
    rw [length_encPair, length_encPair, len_encNat, len_encNat, len_encNat]
    simp only
    omega
  have hs : (encList encT [(ji.1, ji.2, v)]).length = 2 * (encT (ji.1, ji.2, v)).length + 1 := by
    rw [encList_cons, List.length_append, length_frame,
      show (encList encT ([] : LSched)) = [] from rfl]
    simp
  rw [hs]
  change (encList encT acc).length + _ ≤ (encList encT acc).length + _
  omega
@[fun_prop]
theorem greedy_poly' {γ : Type} {encIn : γ ↪ List Bool} {L : γ → LInst} {ps : γ → List (ℕ × ℕ)}
    (hL : ComputableInPolyTime L encIn encL) (hp : ComputableInPolyTime ps encIn encPP) :
    ComputableInPolyTime (fun x => greedy (L x) (ps x)) encIn encS := by
  have h := greedy_poly.comp (hL.prod hp)
  exact h
theorem size_mul_self (n : ℕ) : Nat.size (n * n) ≤ 2 * Nat.size n := by
  rw [Nat.size_le]
  have h := Nat.lt_size_self n
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul'' h h
abbrev encDS : (ℕ × List (ℕ × ℕ)) ↪ List Bool := encPair encNat encPP
abbrev encDIn : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encUnary encNat)
theorem dstep_poly : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
    dstep p.1.1 p.2) (encPair encDIn encDS) encDS := by
  unfold dstep
  have hn : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) => p.1.1)
      (encPair encDIn encDS) encNat := by fun_prop
  have hs : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) => p.2.1)
      (encPair encDIn encDS) encNat := by fun_prop
  have hl : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) => p.2.2)
      (encPair encDIn encDS) encPP := by fun_prop
  have hB : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) => p.1.1 * p.1.1 + 1)
      (encPair encDIn encDS) encNat :=
    ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.binary_mul' hn hn)
      (ComputableTidilyInPolyTime.const _)
  have hq : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      p.2.1 / (p.1.1 * p.1.1 + 1)) (encPair encDIn encDS) encNat :=
    ComputableTidilyInPolyTime.binary_div' hs hB
  have hr : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      p.2.1 % (p.1.1 * p.1.1 + 1)) (encPair encDIn encDS) encNat :=
    ComputableTidilyInPolyTime.binary_mod' hs hB
  have hr1 : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      p.2.1 % (p.1.1 * p.1.1 + 1) - 1) (encPair encDIn encDS) encNat :=
    ComputableTidilyInPolyTime.binary_sub' hr (ComputableTidilyInPolyTime.const _)
  have ha : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      (p.2.1 % (p.1.1 * p.1.1 + 1) - 1) / p.1.1) (encPair encDIn encDS) encNat :=
    ComputableTidilyInPolyTime.binary_div' hr1 hn
  have hb : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      (p.2.1 % (p.1.1 * p.1.1 + 1) - 1) % p.1.1) (encPair encDIn encDS) encNat :=
    ComputableTidilyInPolyTime.binary_mod' hr1 hn
  have hc : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      decide (p.2.1 % (p.1.1 * p.1.1 + 1) = 0)) (encPair encDIn encDS) encBool :=
    ComputableTidilyInPolyTime.decide_eq' hr (ComputableTidilyInPolyTime.const _)
  have hpr : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      ((p.2.1 % (p.1.1 * p.1.1 + 1) - 1) / p.1.1, (p.2.1 % (p.1.1 * p.1.1 + 1) - 1) % p.1.1))
      (encPair encDIn encDS) encP2 := ha.prod hb
  have hap : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      p.2.2 ++ [((p.2.1 % (p.1.1 * p.1.1 + 1) - 1) / p.1.1, (p.2.1 % (p.1.1 * p.1.1 + 1) - 1) % p.1.1)])
      (encPair encDIn encDS) encPP :=
    ComputableTidilyInPolyTime.listAppend' hl
      (ComputableTidilyInPolyTime.cons' hpr (ComputableTidilyInPolyTime.const []))
  have hite := ComputableTidilyInPolyTime.ite_decide hc hl hap
  exact ComputableInPolyTime.of_tidy (hq.prod hite)
theorem decode_poly : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => decode x.1 x.2.1 x.2.2)
    encDIn encPP := by
  unfold decode
  have h := ComputableInPolyTime.iterateWithInput_of_bounded_growth (encIn := encDIn)
    (encState := encDS) (count := fun x : ℕ × ℕ × ℕ => x.2.1)
    (init := fun x => (x.2.2, ([] : List (ℕ × ℕ)))) (step := fun x st => dstep x.1 st)
    (by fun_prop) (by fun_prop) dstep_poly (growth := fun x => 12 * (encDIn x).length + 5)
    ⟨PolyBounded.of_forall_le 17 1 (fun L => by nlinarith), ?_⟩
  · have h2 := (ComputableInPolyTime.snd encNat encPP).comp h
    exact h2
  · intro x st
    unfold dstep
    have hn : Nat.size x.1 ≤ (encDIn x).length := by
      have := enc_le_pair_left encNat (encPair encUnary encNat) x
      rw [len_encNat] at this; exact this
    have hnn := size_mul_self x.1
    set B := x.1 * x.1 + 1
    have hd1 : st.1 / B ≤ st.1 := Nat.div_le_self _ _
    have hs1 := size_mono hd1
    have hlt : st.1 % B < B := Nat.mod_lt _ (by omega)
    have ha : (st.1 % B - 1) / x.1 ≤ x.1 * x.1 := le_trans (Nat.div_le_self _ _) (by omega)
    have hb : (st.1 % B - 1) % x.1 ≤ x.1 * x.1 := le_trans (Nat.mod_le _ _) (by omega)
    have hsa := size_mono ha
    have hsb := size_mono hb
    show (encPair encNat encPP _).length ≤ (encPair encNat encPP st).length + _
    rw [length_encPair, length_encPair, len_encNat, len_encNat]
    split_ifs
    · dsimp only; omega
    · dsimp only; rw [encList_append']
      have hs : (encPP [((st.1 % B - 1) / x.1, (st.1 % B - 1) % x.1)]).length =
          2 * (2 * Nat.size ((st.1 % B - 1) / x.1) + 1 + Nat.size ((st.1 % B - 1) % x.1)) + 1 := by
        show (encList encP2 _).length = _
        rw [encList_cons, List.length_append, length_frame,
          show (encList encP2 ([] : List (ℕ × ℕ))) = [] from rfl]
        show 2 * (encPair encNat encNat _).length + 1 + 0 = _
        rw [length_encPair, len_encNat, len_encNat]
      rw [hs]
      change 2 * Nat.size (st.1 / B) + 1 + ((encList encP2 st.2).length + _) ≤
        2 * Nat.size st.1 + 1 + (encList encP2 st.2).length + _
      omega
@[fun_prop]
theorem decode_poly' {γ : Type} {encIn : γ ↪ List Bool} {n f t : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hf : ComputableInPolyTime f encIn encUnary)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => decode (n x) (f x) (t x)) encIn encPP := by
  have h := decode_poly.comp (hn.prod (hf.prod ht))
  exact h
end CoordBoundaries.Throughput.M1.R1.Ex
end


