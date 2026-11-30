-- Prove2me | Definitions.hex_fe.hex_4f.Def_CB_40
-- name    : CB_40
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:39:12.448923+00:00
-- url     : https://prove2.me/theorems/fe4fb1d0-31cd-5350-bf0b-dbd96fbac986
-- title:
--   Coordinating Boundaries library, part 40
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COR.Alg`, `Solutions.COR.A` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_45.hex_72.Def_CoordBoundaries_Throughput_Problem

section
namespace CoordBoundaries.Throughput.StructCOR
def pj (jd : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (jd.getD i (0, 0, 0)).1
def rj (jd : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (jd.getD i (0, 0, 0)).2.1
def dj (jd : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (jd.getD i (0, 0, 0)).2.2
def horizon (jd : List (ℕ × ℕ × ℕ)) : ℕ := jd.foldr (fun x acc => max x.2.2 acc) 0
def wA (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (j u : ℕ) : ℕ := min ((u - rj jd j) / T) (m - 1)
def wB (T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (j u : ℕ) : ℕ :=
  if u < rj jd j then 0 else (u - rj jd j) / T + 1
def est (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (j u b : ℕ) : Option ℕ :=
  if rj jd j ≤ u ∧ wA m T jd j u < m ∧ wA m T jd j u * T + rj jd j ≤ u ∧
      u + pj jd j ≤ wA m T jd j u * T + dj jd j ∧ u + pj jd j ≤ b then some u
  else if wB T jd j u < m ∧ u ≤ wB T jd j u * T + rj jd j ∧
      wB T jd j u * T + rj jd j + pj jd j ≤ wB T jd j u * T + dj jd j ∧
      wB T jd j u * T + rj jd j + pj jd j ≤ b then some (wB T jd j u * T + rj jd j)
  else none
def finT (jd : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ) : ℕ := e.2 + pj jd e.1
def pickBetter (jd : List (ℕ × ℕ × ℕ)) : Option (ℕ × ℕ) → ℕ × ℕ → Option (ℕ × ℕ)
  | none, y => some y
  | some z, y => if finT jd y < finT jd z then some y else some z
def best (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (A : List ℕ) (u b : ℕ) : Option (ℕ × ℕ) :=
  A.foldr (fun j acc => match est m T jd j u b with
    | none => acc
    | some s => pickBetter jd acc (j, s)) none
def greedyRun (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) : ℕ → List ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | f + 1, A, u, b =>
    match best m T jd A u b with
    | none => []
    | some e => e :: greedyRun m T jd f (A.filter fun x => x != e.1) (finT jd e) b
def chunkF (jd : List (ℕ × ℕ × ℕ)) (cs : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, c, c', _ => [(c, c')]
  | f + 1, c, c', out =>
    if cs < out.length ∧ 0 < cs then
      (c, finT jd (out.getD (cs - 1) (0, 0))) ::
        chunkF jd cs f (finT jd (out.getD (cs - 1) (0, 0))) c' (out.drop cs)
    else [(c, c')]
def iterBlocks (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (θ cs : ℕ) :
    List (ℕ × ℕ) → List ℕ → List ((ℕ × ℕ) × Bool) × List (ℕ × ℕ)
  | [], _ => ([], [])
  | Q :: bs, A =>
    let out := greedyRun m T jd A.length A Q.1 Q.2
    if θ < out.length then
      let r := iterBlocks m T jd θ cs bs (A.filter fun j => decide (j ∉ out.map Prod.fst))
      ((chunkF jd cs out.length Q.1 Q.2 out).map (fun B => (B, true)) ++ r.1, out ++ r.2)
    else
      let r := iterBlocks m T jd θ cs bs A
      ((Q, false) :: r.1, r.2)
def csz (k i : ℕ) : ℕ := k ^ (i + 2)
def thr (k i : ℕ) : ℕ := if i = 1 then 0 else k ^ (i + 2)
def stepC (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (k i : ℕ) (st : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × Bool) × List (ℕ × ℕ) :=
  iterBlocks m T jd (thr k i) (csz k i) st.1 (st.2.map Prod.fst)
def states (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ → List (ℕ × ℕ) × List (ℕ × ℕ)
  | 0 => ([(0, m * T)], (List.range jd.length).map fun j => (j, 0))
  | i + 1 =>
    let r := stepC m T jd k (i + 1) (states m T jd k i)
    (r.1.map Prod.fst, r.2)
def stopIdx (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((List.range' 2 (k ^ 2)).find? fun i =>
    decide ((k - 1) * (states m T jd k (i - 1)).2.length ≤ k * (states m T jd k i).2.length)).getD
    (k ^ 2 + 1)
def corPtsL (k m : ℕ) (jd : List (ℕ × ℕ × ℕ)) : List ℕ :=
  if k ^ 3 ≤ jd.length then
    0 :: ((states m (horizon jd) jd (min k jd.length)
      (stopIdx m (horizon jd) jd (min k jd.length))).1.map Prod.snd)
  else [0]
def corPtsP (x : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : List ℕ := corPtsL x.1 x.2.1 x.2.2
def K0 (k : ℕ) : ℕ := 4 * k ^ (k ^ 2 + 3)
def jdOf (I : Instance) : List (ℕ × ℕ × ℕ) := List.ofFn fun j => (I.p j, I.r j, I.d j)
def corPts (k : ℕ) (I : Instance) : List ℕ := corPtsL k I.m (jdOf I)
end CoordBoundaries.Throughput.StructCOR
end
section
namespace CoordBoundaries.Throughput.StructCOR
def Fits (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ) : Prop :=
  ∃ w < m, w * T + rj jd e.1 ≤ e.2 ∧ finT jd e ≤ w * T + dj jd e.1
def Ins (jd : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ) (Q : ℕ × ℕ) : Prop := Q.1 ≤ e.2 ∧ finT jd e ≤ Q.2
def Disj (jd : List (ℕ × ℕ × ℕ)) (e f : ℕ × ℕ) : Prop := finT jd e ≤ f.2 ∨ finT jd f ≤ e.2
def Ok (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ) : Prop :=
  Fits m T jd e ∧ e.1 < jd.length ∧ 0 < pj jd e.1
structure Feas (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) : Prop where
  nodup : (L.map Prod.fst).Nodup
  ok : ∀ e ∈ L, Ok m T jd e
  disj : L.Pairwise (Disj jd)
def Srt (jd : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) : Prop := L.Pairwise fun e f => finT jd e ≤ f.2
theorem disj_symm (jd : List (ℕ × ℕ × ℕ)) (e f : ℕ × ℕ) : Disj jd e f → Disj jd f e := fun h => h.symm
theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {L : List α}
    (h : L.Pairwise R) : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b := by
  have : Std.Symm R := ⟨hs⟩
  intro a ha b hb hab
  exact h.forall ha hb hab
theorem finT_def (jd : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ) : finT jd e = e.2 + pj jd e.1 := rfl
section est
variable (m T : ℕ) (jd : List (ℕ × ℕ × ℕ))
theorem est_spec {j u b s : ℕ} (h : est m T jd j u b = some s) :
    u ≤ s ∧ s + pj jd j ≤ b ∧ Fits m T jd (j, s) := by
  unfold est at h
  split_ifs at h with h1 h2
  · cases h
    obtain ⟨-, a2, a3, a4, a5⟩ := h1
    exact ⟨le_rfl, a5, wA m T jd j u, a2, a3, by simpa [finT] using a4⟩
  · cases h
    obtain ⟨a1, a2, a3, a4⟩ := h2
    exact ⟨a2, a4, wB T jd j u, a1, le_rfl, by simpa [finT] using a3⟩
theorem est_le_of_fits {x s u b : ℕ} (hf : Fits m T jd (x, s)) (hu : u ≤ s)
    (hb : s + pj jd x ≤ b) : ∃ s', est m T jd x u b = some s' ∧ s' ≤ s := by
  obtain ⟨w, hwm, h1, h2⟩ := hf
  simp only [finT] at h1 h2
  unfold est
  split_ifs with hA hB
  · exact ⟨u, rfl, hu⟩
  · 
    have hlt : u < w * T + rj jd x := by
      by_contra hle
      push Not at hle
      apply hA
      have hwa : w * T ≤ wA m T jd x u * T := by
        rcases Nat.eq_zero_or_pos T with hT | hT
        · simp [hT]
        · apply Nat.mul_le_mul_right
          unfold wA
          refine le_min ?_ (by omega)
          rw [Nat.le_div_iff_mul_le hT]; omega
      have hwa2 : wA m T jd x u * T ≤ u - rj jd x := by
        unfold wA
        calc min ((u - rj jd x) / T) (m - 1) * T ≤ (u - rj jd x) / T * T :=
              Nat.mul_le_mul_right _ (min_le_left _ _)
          _ ≤ u - rj jd x := Nat.div_mul_le_self _ _
      have : wA m T jd x u < m := by unfold wA; omega
      refine ⟨by omega, this, by omega, by omega, by omega⟩
    have hwb : wB T jd x u ≤ w := by
      unfold wB
      split_ifs with hur
      · exact Nat.zero_le _
      · have hT : 0 < T := by
          rcases Nat.eq_zero_or_pos T with hT | hT
          · simp [hT] at hlt; omega
          · exact hT
        have : (u - rj jd x) / T < w := by rw [Nat.div_lt_iff_lt_mul hT]; omega
        omega
    exact ⟨_, rfl, by have := Nat.mul_le_mul_right T hwb; omega⟩
  · exfalso
    apply hB
    have hlt : u < w * T + rj jd x := by
      by_contra hle
      push Not at hle
      apply hA
      have hwa : w * T ≤ wA m T jd x u * T := by
        rcases Nat.eq_zero_or_pos T with hT | hT
        · simp [hT]
        · apply Nat.mul_le_mul_right
          unfold wA
          refine le_min ?_ (by omega)
          rw [Nat.le_div_iff_mul_le hT]; omega
      have hwa2 : wA m T jd x u * T ≤ u - rj jd x := by
        unfold wA
        calc min ((u - rj jd x) / T) (m - 1) * T ≤ (u - rj jd x) / T * T :=
              Nat.mul_le_mul_right _ (min_le_left _ _)
          _ ≤ u - rj jd x := Nat.div_mul_le_self _ _
      have : wA m T jd x u < m := by unfold wA; omega
      refine ⟨by omega, this, by omega, by omega, by omega⟩
    have hwb : wB T jd x u ≤ w ∧ u ≤ wB T jd x u * T + rj jd x := by
      unfold wB
      split_ifs with hur
      · exact ⟨Nat.zero_le _, by omega⟩
      · have hT : 0 < T := by
          rcases Nat.eq_zero_or_pos T with hT | hT
          · simp [hT] at hlt; omega
          · exact hT
        have : (u - rj jd x) / T < w := by rw [Nat.div_lt_iff_lt_mul hT]; omega
        have h3 := Nat.lt_div_mul_add (a := u - rj jd x) hT
        refine ⟨by omega, ?_⟩
        rw [Nat.add_mul, one_mul]; omega
    have := Nat.mul_le_mul_right T hwb.1
    exact ⟨by omega, hwb.2, by omega, by omega⟩
end est
section best
variable (m T : ℕ) (jd : List (ℕ × ℕ × ℕ))
theorem best_spec (A : List ℕ) (u b : ℕ) :
    (best m T jd A u b = none → ∀ x ∈ A, est m T jd x u b = none) ∧
    (∀ e, best m T jd A u b = some e → e.1 ∈ A ∧ est m T jd e.1 u b = some e.2 ∧
      ∀ x ∈ A, ∀ s', est m T jd x u b = some s' → finT jd e ≤ s' + pj jd x) := by
  induction A with
  | nil => simp [best]
  | cons j A ih =>
    have hb : best m T jd (j :: A) u b = (match est m T jd j u b with
        | none => best m T jd A u b
        | some s => pickBetter jd (best m T jd A u b) (j, s)) := rfl
    rw [hb]
    cases hj : est m T jd j u b with
    | none =>
      simp only
      refine ⟨fun h x hx => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hj
        · exact ih.1 h x hx
      · obtain ⟨h1, h2, h3⟩ := ih.2 e he
        refine ⟨List.mem_cons_of_mem _ h1, h2, fun x hx s' hs' => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hj] at hs'; cases hs'
        · exact h3 x hx s' hs'
    | some s =>
      simp only
      cases hA : best m T jd A u b with
      | none =>
        simp only [pickBetter, reduceCtorEq, false_implies, Option.some.injEq, true_and]
        intro e he; subst he
        refine ⟨List.mem_cons_self, hj, fun x hx s' hs' => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hj] at hs'; cases hs'; exact le_rfl
        · rw [ih.1 hA x hx] at hs'; cases hs'
      | some z =>
        obtain ⟨h1, h2, h3⟩ := ih.2 z hA
        simp only [pickBetter]
        split_ifs with hlt
        · simp only [false_implies, Option.some.injEq, true_and]
          intro e he; subst he
          refine ⟨List.mem_cons_self, hj, fun x hx s' hs' => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · rw [hj] at hs'; cases hs'; exact le_rfl
          · have := h3 x hx s' hs'; exact le_trans hlt.le this
        · simp only [false_implies, Option.some.injEq, true_and]
          intro e he; subst he
          refine ⟨List.mem_cons_of_mem _ h1, h2, fun x hx s' hs' => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · rw [hj] at hs'; cases hs'; exact not_lt.1 hlt
          · exact h3 x hx s' hs'
end best
section greedy
variable (m T : ℕ) (jd : List (ℕ × ℕ × ℕ))
theorem greedyRun_succ (f : ℕ) (A : List ℕ) (u b : ℕ) :
    greedyRun m T jd (f + 1) A u b = (match best m T jd A u b with
      | none => []
      | some e => e :: greedyRun m T jd f (A.filter fun x => x != e.1) (finT jd e) b) := rfl
theorem greedy_mem (f : ℕ) (A : List ℕ) (u b : ℕ) :
    ∀ e ∈ greedyRun m T jd f A u b, e.1 ∈ A ∧ u ≤ e.2 ∧ finT jd e ≤ b ∧ Fits m T jd e := by
  induction f generalizing A u with
  | zero => simp [greedyRun]
  | succ f ih =>
    rw [greedyRun_succ]
    cases hb : best m T jd A u b with
    | none => simp
    | some e =>
      obtain ⟨h1, h2, -⟩ := (best_spec m T jd A u b).2 e hb
      obtain ⟨hu, hb', hf⟩ := est_spec m T jd h2
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h1, hu, hb', hf⟩
      · obtain ⟨g1, g2, g3, g4⟩ := ih (A.filter fun x => x != e.1) (finT jd e) x hx
        refine ⟨List.mem_of_mem_filter g1, ?_, g3, g4⟩
        simp only [finT] at g2; omega
theorem greedy_nodup (f : ℕ) (A : List ℕ) (u b : ℕ) (hA : A.Nodup) :
    ((greedyRun m T jd f A u b).map Prod.fst).Nodup := by
  induction f generalizing A u with
  | zero => simp [greedyRun]
  | succ f ih =>
    rw [greedyRun_succ]
    cases hb : best m T jd A u b with
    | none => simp
    | some e =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih _ _ (hA.filter _)⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hmem
      have := (greedy_mem m T jd f (A.filter fun x => x != e.1) (finT jd e) b x hx).1
      rw [hxe] at this
      simp at this
theorem greedy_srt (f : ℕ) (A : List ℕ) (u b : ℕ) :
    Srt jd (greedyRun m T jd f A u b) := by
  induction f generalizing A u with
  | zero => simp [greedyRun, Srt]
  | succ f ih =>
    rw [greedyRun_succ]
    cases hb : best m T jd A u b with
    | none => simp [Srt]
    | some e =>
      simp only [Srt, List.pairwise_cons]
      exact ⟨fun x hx => (greedy_mem m T jd f _ _ b x hx).2.1, ih _ _⟩
theorem greedy_charge (f : ℕ) (A : List ℕ) (u b x s : ℕ) (hx : x ∈ A) (hfuel : A.length ≤ f)
    (hn : x ∉ (greedyRun m T jd f A u b).map Prod.fst) (hfit : Fits m T jd (x, s)) (hu : u ≤ s)
    (hb : s + pj jd x ≤ b) :
    ∃ e ∈ greedyRun m T jd f A u b, s < finT jd e ∧ finT jd e ≤ s + pj jd x := by
  induction f generalizing A u with
  | zero =>
    have : A.length = 0 := by omega
    rw [List.length_eq_zero_iff] at this; subst this; simp at hx
  | succ f ih =>
    obtain ⟨s', hs', hle⟩ := est_le_of_fits m T jd hfit hu hb
    rw [greedyRun_succ] at hn ⊢
    cases hbe : best m T jd A u b with
    | none => rw [(best_spec m T jd A u b).1 hbe x hx] at hs'; cases hs'
    | some e =>
      rw [hbe] at hn
      simp only at hn ⊢
      obtain ⟨h1, h2, h3⟩ := (best_spec m T jd A u b).2 e hbe
      have hfe := h3 x hx s' hs'
      by_cases hlt : s < finT jd e
      · exact ⟨e, List.mem_cons_self, hlt, by omega⟩
      · have hne : x ≠ e.1 := by
          intro h; apply hn; simp [h]
        have hx' : x ∈ A.filter fun x => x != e.1 := List.mem_filter.2 ⟨hx, by simpa using hne⟩
        have hlen : (A.filter fun x => x != e.1).length ≤ f := by
          have : (A.filter fun x => x != e.1).length < A.length :=
            List.length_filter_lt_length_iff_exists.2 ⟨e.1, h1, by simp⟩
          omega
        have hn' : x ∉ (greedyRun m T jd f (A.filter fun x => x != e.1) (finT jd e) b).map Prod.fst := by
          intro h; apply hn; simp only [List.map_cons, List.mem_cons]; exact Or.inr h
        obtain ⟨g, hg, hg1, hg2⟩ := ih (A.filter fun x => x != e.1) (finT jd e) hx' hlen hn' (by omega)
        exact ⟨g, List.mem_cons_of_mem _ hg, hg1, hg2⟩
end greedy
theorem count_inj (jd : List (ℕ × ℕ × ℕ)) (L M : List (ℕ × ℕ)) (lo hi : ℕ) (hnd : L.Nodup)
    (hdisj : L.Pairwise (Disj jd)) (hin : ∀ l ∈ L, Ins jd l (lo, hi))
    (hw : ∀ l ∈ L, ∃ g ∈ M, l.2 < finT jd g ∧ finT jd g ≤ finT jd l) :
    L.length ≤ (M.filter fun g => decide (lo < finT jd g ∧ finT jd g ≤ hi)).length := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  refine le_trans ?_ (List.toFinset_card_le _)
  let φ : ℕ × ℕ → ℕ × ℕ := fun l => if h : l ∈ L then Classical.choose (hw l h) else (0, 0)
  have hφ : ∀ l (h : l ∈ L), φ l ∈ M ∧ l.2 < finT jd (φ l) ∧ finT jd (φ l) ≤ finT jd l := by
    intro l h
    simp only [φ, dif_pos h]
    exact Classical.choose_spec (hw l h)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro l hl
    have hl : l ∈ L := List.mem_toFinset.1 hl
    obtain ⟨h1, h2, h3⟩ := hφ l hl
    obtain ⟨i1, i2⟩ := hin l hl
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨h1, by simp only at i1; omega, by simp only at i2; omega⟩
  · intro l1 hl1 l2 hl2 heq
    have hl1 : l1 ∈ L := List.mem_toFinset.1 hl1
    have hl2 : l2 ∈ L := List.mem_toFinset.1 hl2
    by_contra hne
    obtain ⟨-, a2, a3⟩ := hφ l1 hl1
    obtain ⟨-, b2, b3⟩ := hφ l2 hl2
    rw [heq] at a2 a3
    rcases pw_forall (disj_symm jd) hdisj l1 hl1 l2 hl2 hne with h | h <;> omega
theorem count_jobs (opt : List (ℕ × ℕ)) (hnd : (opt.map Prod.fst).Nodup) (J : List ℕ)
    (P : ℕ × ℕ → Bool) (hP : ∀ l ∈ opt, P l = true → l.1 ∈ J) :
    (opt.filter P).length ≤ J.length := by
  classical
  have h1 : ((opt.filter P).map Prod.fst).Nodup := hnd.sublist (List.filter_sublist.map _)
  have h2 := List.Nodup.length_le_of_subset (l₂ := J) h1 (by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_filter] at hl
    exact hP l hl.1 hl.2)
  simpa using h2
end CoordBoundaries.Throughput.StructCOR
end


