-- Prove2me | Definitions.hex_f5.hex_33.Def_CB_26
-- name    : CB_26
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:46:46.035326+00:00
-- url     : https://prove2.me/theorems/f5330790-b6b6-5408-934b-e2877303e8de
-- title:
--   Coordinating Boundaries library, part 26
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.EXACT.Defs`, `Solutions.EXACT.Correct`, `Solutions.EXACT.Spec`, `Solutions.EXACT.PolyA` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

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
namespace CoordBoundaries.Throughput.Alg.Exact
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
end CoordBoundaries.Throughput.Alg.Exact
end
section
open Classical CongruencyTU
namespace CoordBoundaries.Throughput.Alg.Exact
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
end CoordBoundaries.Throughput.Alg.Exact
end
section
open Classical CongruencyTU
namespace CoordBoundaries.Throughput.Alg.Exact
theorem ofInst_len (I : Instance) : (ofInst I).2.length = I.n := by simp [ofInst]
theorem job_ofInst (I : Instance) (j : ℕ) (h : j < I.n) :
    job (ofInst I) j = (I.p ⟨j, h⟩, I.r ⟨j, h⟩, I.d ⟨j, h⟩) := by
  unfold job ofInst
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
theorem capOf_aux : ∀ (l : List (ℕ × ℕ × ℕ)) (c : ℕ),
    c ≤ l.foldl (fun c t => max c t.2.2) c ∧ ∀ t ∈ l, t.2.2 ≤ l.foldl (fun c t => max c t.2.2) c
  | [], c => by simp
  | t :: l, c => by
    obtain ⟨h1, h2⟩ := capOf_aux l (max c t.2.2)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    rintro u (rfl | hu)
    · exact le_trans (le_max_right _ _) h1
    · exact h2 u hu
theorem d_le_capOf (I : Instance) (j : Fin I.n) : I.d j ≤ capOf (ofInst I) := by
  have := (capOf_aux (ofInst I).2 0).2 (I.p j, I.r j, I.d j) (by simp only [ofInst, List.mem_ofFn]; exact ⟨j, rfl⟩)
  exact this
theorem fold_better (L : LInst) (fuel : ℕ) : ∀ (xs : List ℕ) (best : LSched), feasB L best = true →
    feasB L (xs.foldl (fun b t => better L b (cand L fuel t)) best) = true ∧
    best.length ≤ (xs.foldl (fun b t => better L b (cand L fuel t)) best).length ∧
    ∀ t ∈ xs, (clean L (cand L fuel t)).length ≤
      (xs.foldl (fun b t => better L b (cand L fuel t)) best).length
  | [], best, h => by simp [h]
  | t :: xs, best, h => by
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2, h3⟩ := fold_better L fuel xs (better L best (cand L fuel t)) (feasB_better' _ _ _)
    refine ⟨h1, ?_, ?_⟩
    · have := better_ge_left' L best (cand L fuel t)
      rw [clean_eq L best h] at this
      omega
    · rintro u (rfl | hu)
      · have := better_ge_right' L best (cand L fuel u); omega
      · exact h3 u hu
theorem exAlg_feasB (x : ℕ × ℕ × LInst) : feasB x.2.2 (exAlg x) = true :=
  (fold_better x.2.2 x.2.1 (List.range x.2.1) [] (feasB_nil' _)).1
theorem exAlg_ge (H fuel : ℕ) (L : LInst) (t : ℕ) (ht : t < fuel) :
    (clean L (cand L fuel t)).length ≤ (exAlg (H, fuel, L)).length :=
  (fold_better L fuel (List.range fuel) [] (feasB_nil' _)).2.2 t (List.mem_range.2 ht)
theorem opt_seq (I : Instance) (hI : I.Valid) (hpos : 0 < OPT I) :
    ∃ l : List (ℕ × ℕ × ℝ), RealOK (ofInst I) l ∧ (l.map (·.1)).Nodup ∧
      (∀ a ∈ l, a.1 < I.n ∧ a.2.1 < I.m ∧ a.2.1 < I.n) ∧ l.length = OPT I := by
  set S := (Finset.univ : Finset (Finset (Fin I.n))).filter
    fun A => ∃ σ : Sched I, Feasible I σ ∧ scheduled σ = A
  have hne : S.Nonempty := ⟨∅, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun _ => none, ⟨by simp, by simp⟩, by simp [scheduled]⟩⟩
  obtain ⟨A, hA, hAeq⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  have hOPT : OPT I = A.card := hAeq
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  obtain ⟨σ, ⟨hw, hov⟩, hsch⟩ := hA
  have hn : 0 < I.n := by
    by_contra h0
    have : A.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j; exact absurd j.2 (by omega)
    omega
  have hjA : ∀ j, j ∈ A ↔ (σ j).isSome := by
    intro j; rw [← hsch]; simp [scheduled]
  set U : Finset (Fin I.m) := Finset.univ.filter fun i => ∃ j S, σ j = some (i, S) with hU
  let ρ : Fin I.m → ℕ := fun i => (U.filter (· < i)).card
  have hρlt : ∀ i ∈ U, ρ i < U.card := by
    intro i hi
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hi
    simp at this
  have hρmono : ∀ i ∈ U, ∀ i' ∈ U, i < i' → ρ i < ρ i' := by
    intro i hi i' hi' hlt
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩
    · have := h (Finset.mem_filter.2 ⟨hi, hlt⟩)
      simp at this
  have hρinj : ∀ i ∈ U, ∀ i' ∈ U, ρ i = ρ i' → i = i' := by
    intro i hi i' hi' h
    rcases lt_trichotomy i i' with hl | hl | hl
    · exact absurd h (ne_of_lt (hρmono i hi i' hi' hl))
    · exact hl
    · exact absurd h.symm (ne_of_lt (hρmono i' hi' i hi hl))
  have hUm : U.card ≤ I.m := by
    simpa using Finset.card_le_univ U
  have hUn : U.card ≤ I.n := by
    let f : Fin I.m → Fin I.n := fun i =>
      if h : ∃ j S, σ j = some (i, S) then h.choose else ⟨0, hn⟩
    have hf : ∀ i ∈ U, ∃ S, σ (f i) = some (i, S) := by
      intro i hi
      have h : ∃ j S, σ j = some (i, S) := by simpa [U] using hi
      simp only [f, dif_pos h]
      exact h.choose_spec
    have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin I.n))) f
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        intro i hi i' hi' heq
        obtain ⟨S, hS⟩ := hf i hi
        obtain ⟨S', hS'⟩ := hf i' hi'
        rw [show f i = f i' from heq, hS'] at hS
        exact (Prod.mk.inj (Option.some.inj hS)).1.symm)
    simpa using this
  let mi : Fin I.n → ℕ := fun j => (σ j).elim 0 (fun iS => ρ iS.1)
  let st : Fin I.n → ℝ := fun j => (σ j).elim 0 (fun iS => iS.2)
  have hdata : ∀ j ∈ A, ∃ i S, σ j = some (i, S) ∧ i ∈ U ∧ mi j = ρ i ∧ st j = S := by
    intro j hj
    obtain ⟨⟨i, S⟩, hσ⟩ := Option.isSome_iff_exists.1 ((hjA j).1 hj)
    refine ⟨i, S, hσ, ?_, by simp [mi, hσ], by simp [st, hσ]⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, S, hσ⟩
  set Aj := A.toList.mergeSort (fun a b => decide (st a ≤ st b))
  have hAjperm : Aj.Perm A.toList := List.mergeSort_perm _ _
  have hAjmem : ∀ j, j ∈ Aj ↔ j ∈ A := fun j => by rw [hAjperm.mem_iff, Finset.mem_toList]
  have hAjnd : Aj.Nodup := hAjperm.nodup_iff.2 (Finset.nodup_toList A)
  have hAjsort : Aj.Pairwise (fun a b => decide (st a ≤ st b)) :=
    List.pairwise_mergeSort (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by
        rcases le_total (st a) (st b) with h | h <;> simp [h]) _
  let L := ofInst I
  refine ⟨Aj.map fun j : Fin I.n => ((j : ℕ), mi j, st j), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, S, hσ, -, -, hst⟩ := hdata j ((hAjmem j).1 hj)
    obtain ⟨h1, h2⟩ := hw j i S hσ
    simp only [job_ofInst I j j.2, hst]
    refine ⟨h1, h2, d_le_capOf I j⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (hAjsort.and hAjnd)
    intro a b ha hb ⟨hab, hne⟩ hm
    obtain ⟨i, S, hσ, hiU, hmi, hst⟩ := hdata a ((hAjmem a).1 ha)
    obtain ⟨i', S', hσ', hiU', hmi', hst'⟩ := hdata b ((hAjmem b).1 hb)
    simp only at hm
    rw [hmi, hmi'] at hm
    have hii := hρinj i hiU i' hiU' hm
    subst hii
    simp only [decide_eq_true_eq, hst, hst'] at hab
    simp only [job_ofInst I a a.2, hst, hst']
    rcases hov a b i S S' hne hσ hσ' with h | h
    · exact h
    · have := (hI b).1
      have : (0 : ℝ) < I.p b := by exact_mod_cast this
      linarith
  · rw [List.map_map]
    exact List.Nodup.map (fun a b h => Fin.ext h) hAjnd
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, S, hσ, hiU, hmi, -⟩ := hdata j ((hAjmem j).1 hj)
    have := hρlt i hiU
    refine ⟨j.2, ?_, ?_⟩ <;> simp only [hmi] <;> omega
  · simp [hAjperm.length_eq, hOPT]
theorem exAlg_correct (I : Instance) (hI : I.Valid) (H fuel : ℕ) (hH : OPT I < H)
    (hfuel : (I.n + 2) ^ (2 * H) ≤ fuel) : OPT I ≤ (exAlg (H, fuel, ofInst I)).length := by
  rcases Nat.eq_zero_or_pos (OPT I) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨l, hok, hnd, hlt, hlen⟩ := opt_seq I hI hpos
  have hn : 1 ≤ I.n := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (by omega : 0 < l.length)
    have := (hlt a ha).1; omega
  set ps := l.map pr
  have hps : ∀ x ∈ ps, x.1 < (ofInst I).2.length ∧ x.2 < (ofInst I).2.length := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [ofInst_len]; exact ⟨(hlt a ha).1, (hlt a ha).2.2⟩
  have hpslen : ps.length = OPT I := by simp [ps, hlen]
  have hn' : 1 ≤ (ofInst I).2.length := by rw [ofInst_len]; exact hn
  have hB : (I.n * I.n + 1) ^ ps.length ≤ (I.n + 2) ^ (2 * H) := by
    rw [pow_mul]
    calc (I.n * I.n + 1) ^ ps.length ≤ (I.n * I.n + 1) ^ H :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ((I.n + 2) ^ 2) ^ H := Nat.pow_le_pow_left (by nlinarith) _
  have hcode := code_lt (ofInst I).2.length ps hps
  rw [ofInst_len] at hcode
  have hlenfuel : ps.length ≤ fuel := by
    have h1 : H < 2 ^ H := Nat.lt_two_pow_self
    have h2 : 2 ^ H ≤ (I.n + 2) ^ (2 * H) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left (by omega) _)
    omega
  have hdec := decode_eq (ofInst I).2.length fuel hn' ps hps hlenfuel
  have hcand : cand (ofInst I) fuel (code (ofInst I).2.length ps) = greedy (ofInst I) ps := by
    unfold cand; rw [hdec]
  obtain ⟨hf, hgl⟩ := greedy_feas (ofInst I) l hok hnd (fun a ha => by
    rw [ofInst_len]; exact ⟨(hlt a ha).1, (hlt a ha).2.1⟩)
  have := exAlg_ge H fuel (ofInst I) (code (ofInst I).2.length ps) (by
    rw [ofInst_len]; omega)
  rw [hcand, clean_eq _ _ hf, hgl, hlen] at this
  exact this
end CoordBoundaries.Throughput.Alg.Exact
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg.Exact
abbrev encT : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
abbrev encP2 : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
abbrev encPL : List (ℕ × ℕ) ↪ List Bool := encList encP2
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
abbrev encGIn : (LInst × List (ℕ × ℕ)) ↪ List Bool := encPair encL encPL
theorem greedy_poly : ComputableInPolyTime (fun x : LInst × List (ℕ × ℕ) => greedy x.1 x.2)
    encGIn encS := by
  unfold greedy gstep
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encP2) (encL := encPL)
    (list := fun x : LInst × List (ℕ × ℕ) => x.2) (init := fun _ => [])
    (step := fun x acc ji => acc ++ [(ji.1, ji.2,
      min (capOf x.1) (max (endOn x.1 acc ji.2) (job x.1 ji.1).2.1))])
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun x => 20 * (encGIn x).length + 10)
    ⟨PolyBounded.of_forall_le 30 1 (fun L => by nlinarith), ?_⟩
  intro x acc ji hji
  rw [encList_append']
  have h1 := elem_le encP2 x.2 ji hji
  change (encP2 ji).length ≤ (encPL x.2).length at h1
  have h2 : (encPL x.2).length ≤ (encGIn x).length := enc_le_pair_right encL encPL x
  have h3 := capOf_size x.1
  have h4 : (encL x.1).length ≤ (encGIn x).length := enc_le_pair_left encL encPL x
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
    (hL : ComputableInPolyTime L encIn encL) (hp : ComputableInPolyTime ps encIn encPL) :
    ComputableInPolyTime (fun x => greedy (L x) (ps x)) encIn encS := by
  have h := greedy_poly.comp (hL.prod hp)
  exact h
@[fun_prop]
theorem add_one_bin {γ : Type} {encIn : γ ↪ List Bool} {a : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => a x + 1) encIn encNat := by
  have h0 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2) (encPair encNat encNat) encNat :=
    ComputableTidilyInPolyTime.binary_add.computableInPolyTime
  have h := h0.comp (ha.prod (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 1))
  exact h
@[fun_prop]
theorem sub_one_bin {γ : Type} {encIn : γ ↪ List Bool} {a : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => a x - 1) encIn encNat := by
  have h0 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - p.2) (encPair encNat encNat) encNat :=
    ComputableTidilyInPolyTime.binary_sub.computableInPolyTime
  have h := h0.comp (ha.prod (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 1))
  exact h
theorem size_mul_self (n : ℕ) : Nat.size (n * n) ≤ 2 * Nat.size n := by
  rw [Nat.size_le]
  have h := Nat.lt_size_self n
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul'' h h
abbrev encDS : (ℕ × List (ℕ × ℕ)) ↪ List Bool := encPair encNat encPL
abbrev encDIn : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encUnary encNat)
theorem dstep_poly : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
    dstep p.1.1 p.2) (encPair encDIn encDS) encDS := by
  unfold dstep
  fun_prop
theorem decode_poly :
 ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => decode x.1 x.2.1 x.2.2)
    encDIn encPL := by
  unfold decode
  have h := ComputableInPolyTime.iterateWithInput_of_bounded_growth (encIn := encDIn)
    (encState := encDS) (count := fun x : ℕ × ℕ × ℕ => x.2.1)
    (init := fun x => (x.2.2, ([] : List (ℕ × ℕ)))) (step := fun x st => dstep x.1 st)
    (by fun_prop) (by fun_prop) dstep_poly (growth := fun x => 12 * (encDIn x).length + 5)
    ⟨PolyBounded.of_forall_le 17 1 (fun L => by nlinarith), ?_⟩
  · have h2 := (ComputableInPolyTime.snd encNat encPL).comp h
    exact h2
  · intro x st
    have hn : Nat.size x.1 ≤ (encDIn x).length := by
      have := enc_le_pair_left encNat (encPair encUnary encNat) x
      rw [len_encNat] at this; exact this
    have hnn := size_mul_self x.1
    have hd1 : st.1 / (x.1 * x.1 + 1) ≤ st.1 := Nat.div_le_self _ _
    have hs1 := size_mono hd1
    have hlt : st.1 % (x.1 * x.1 + 1) < (x.1 * x.1 + 1) := Nat.mod_lt _ (by omega)
    have ha : (st.1 % (x.1 * x.1 + 1) - 1) / x.1 ≤ x.1 * x.1 := le_trans (Nat.div_le_self _ _) (by omega)
    have hb : (st.1 % (x.1 * x.1 + 1) - 1) % x.1 ≤ x.1 * x.1 := le_trans (Nat.mod_le _ _) (by omega)
    have hsa := size_mono ha
    have hsb := size_mono hb
    unfold dstep
    show (encPair encNat encPL _).length ≤ (encPair encNat encPL st).length + _
    rw [length_encPair, length_encPair, len_encNat, len_encNat]
    dsimp only
    split_ifs
    · omega
    · rw [encList_append']
      have hs : (encPL [((st.1 % (x.1 * x.1 + 1) - 1) / x.1, (st.1 % (x.1 * x.1 + 1) - 1) % x.1)]).length =
          2 * (2 * Nat.size ((st.1 % (x.1 * x.1 + 1) - 1) / x.1) + 1 + Nat.size ((st.1 % (x.1 * x.1 + 1) - 1) % x.1)) + 1 := by
        show (encList encP2 _).length = _
        rw [encList_cons, List.length_append, length_frame,
          show (encList encP2 ([] : List (ℕ × ℕ))) = [] from rfl]
        show 2 * (encPair encNat encNat _).length + 1 + 0 = _
        rw [length_encPair, len_encNat, len_encNat]
      rw [hs]
      change 2 * Nat.size (st.1 / (x.1 * x.1 + 1)) + 1 + ((encList encP2 st.2).length + _) ≤
        2 * Nat.size st.1 + 1 + (encList encP2 st.2).length + _
      omega
@[fun_prop]
theorem decode_poly' {γ : Type} {encIn : γ ↪ List Bool} {n f t : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hf : ComputableInPolyTime f encIn encUnary)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => decode (n x) (f x) (t x)) encIn encPL := by
  have h := decode_poly.comp (hn.prod (hf.prod ht))
  exact h
end CoordBoundaries.Throughput.Alg.Exact
end


