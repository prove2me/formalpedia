-- Prove2me | solution 1 for QRandSelfRed.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:19:16.983453+00:00
-- url     : https://prove2.me/submissions/c9835b20-2336-4145-8fef-7ce46c5ac8e3

import Definitions.hex_c8.hex_0c.Def_QRandSelfRed_Classical

open Matrix
open QRandSelfRed

namespace P2M_0b85344d

section Generic

variable {𝔽 : Type} {n : ℕ} {Ans : Type}

theorem bind_assoc' {α β γ : Type} (p : CProg 𝔽 n Ans α) (f : α → CProg 𝔽 n Ans β)
    (g : β → CProg 𝔽 n Ans γ) :
    (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  induction p with
  | ret a => rfl
  | sample k ih =>
    simp only [CProg.bind]
    congr 1
    funext c
    exact ih c
  | callO z k ih =>
    simp only [CProg.bind]
    congr 1
    funext c
    exact ih c
  | callV z y k ih =>
    simp only [CProg.bind]
    congr 1
    funext c
    exact ih c
  | entry i j k ih =>
    simp only [CProg.bind]
    congr 1
    funext c
    exact ih c
  | tick c k ih =>
    simp only [CProg.bind]
    rw [ih]

end Generic

section Select

variable {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n : ℕ} {Ans : Type}

lemma rowVal_eq (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) (r : Fin n) :
    rowVal M v r = (M *ᵥ v) r := by
  unfold rowVal supp
  rw [Finset.sum_filter]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j = 0
  · simp [h]
  · simp [h]

lemma firstDiff_none {y y' : Fin n → 𝔽} (h : firstDiff y y' = none) : y = y' := by
  unfold firstDiff at h
  rw [List.find?_eq_none] at h
  funext r
  have := h r (List.mem_finRange r)
  simpa using this

lemma firstDiff_some {y y' : Fin n → 𝔽} {r : Fin n} (h : firstDiff y y' = some r) :
    y r ≠ y' r := by
  unfold firstDiff at h
  have := List.find?_some h
  simpa using this

lemma selectStep_left (M : Matrix (Fin n) (Fin n) 𝔽) (v y : Fin n → 𝔽) :
    selectStep M v (M *ᵥ v) y = M *ᵥ v := by
  unfold selectStep
  split
  · rfl
  · rename_i r _
    rw [rowVal_eq]
    simp

lemma selectStep_right (M : Matrix (Fin n) (Fin n) 𝔽) (v ystar : Fin n → 𝔽) :
    selectStep M v ystar (M *ᵥ v) = M *ᵥ v := by
  unfold selectStep
  split
  · rename_i h
    exact (firstDiff_none h).symm
  · rename_i r h
    have hr := firstDiff_some h
    rw [rowVal_eq]
    rw [if_neg (fun h' => hr h'.symm)]

lemma foldl_select (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) :
    ∀ (ys : List (Fin n → 𝔽)) (y : Fin n → 𝔽), (y = M *ᵥ v ∨ M *ᵥ v ∈ ys) →
      ys.foldl (selectStep M v) y = M *ᵥ v := by
  intro ys
  induction ys with
  | nil =>
    intro y h
    rcases h with h | h
    · simpa using h
    · simp at h
  | cons z zs ih =>
    intro y h
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · left
      rw [h, selectStep_left]
    · rcases List.mem_cons.1 h with h' | h'
      · left
        rw [← h', selectStep_right]
      · right
        exact h'

lemma select_eq_of_mem (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽)
    (l : List (Fin n → 𝔽)) (h : M *ᵥ v ∈ l) : select M v l = M *ᵥ v := by
  cases l with
  | nil => simp at h
  | cons y ys =>
    unfold select
    apply foldl_select
    rcases List.mem_cons.1 h with h' | h'
    · left; exact h'.symm
    · right; exact h'

lemma selectStep_mem (M : Matrix (Fin n) (Fin n) 𝔽) (v ystar y : Fin n → 𝔽) :
    selectStep M v ystar y = ystar ∨ selectStep M v ystar y = y := by
  unfold selectStep
  split
  · left; rfl
  · split_ifs
    · left; rfl
    · right; rfl

lemma foldl_mem (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) :
    ∀ (ys : List (Fin n → 𝔽)) (y : Fin n → 𝔽),
      ys.foldl (selectStep M v) y = y ∨ ys.foldl (selectStep M v) y ∈ ys := by
  intro ys
  induction ys with
  | nil => intro y; left; rfl
  | cons z zs ih =>
    intro y
    rw [List.foldl_cons]
    rcases ih (selectStep M v y z) with h | h
    · rw [h]
      rcases selectStep_mem M v y z with h' | h'
      · left; exact h'
      · right; rw [h']; exact List.mem_cons_self
    · right
      exact List.mem_cons_of_mem _ h

lemma suppList_nodup (v : Fin n → 𝔽) : (suppList v).Nodup :=
  (List.nodup_finRange n).filter _

lemma suppList_toFinset (v : Fin n → 𝔽) : (suppList v).toFinset = supp v := by
  ext j
  simp [suppList, supp, List.mem_filter, List.mem_finRange]

lemma suppList_length (v : Fin n → 𝔽) : (suppList v).length = wt v := by
  rw [wt, ← suppList_toFinset, List.toFinset_card_of_nodup (suppList_nodup v)]

lemma suppList_sum (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) (r : Fin n) :
    ((suppList v).map (fun j => M r j * v j)).sum = rowVal M v r := by
  rw [rowVal, ← suppList_toFinset, List.sum_toFinset _ (suppList_nodup v)]

variable [Fintype 𝔽]

lemma rowValProg_bind_prob {α : Type} (O : (Fin n → 𝔽) → Ans)
    (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool) (M : Matrix (Fin n) (Fin n) 𝔽) (P : α → Prop)
    (r : Fin n) (v : Fin n → 𝔽) :
    ∀ (js : List (Fin n)) (acc : 𝔽) (f : 𝔽 → CProg 𝔽 n Ans α),
      ((rowValProg r v js acc).bind f).prob O Vf M P =
        (f (acc + (js.map (fun j => M r j * v j)).sum)).prob O Vf M P := by
  intro js
  induction js with
  | nil =>
    intro acc f
    simp [rowValProg, CProg.bind]
  | cons j js ih =>
    intro acc f
    simp only [rowValProg, CProg.bind, CProg.prob]
    rw [ih]
    simp only [List.map_cons, List.sum_cons, add_assoc]

lemma rowValProg_bind_cost {α : Type} (O : (Fin n → 𝔽) → Ans)
    (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool) (M : Matrix (Fin n) (Fin n) 𝔽)
    (wO wV wE wT : ℕ) (r : Fin n) (v : Fin n → 𝔽) :
    ∀ (js : List (Fin n)) (acc : 𝔽) (f : 𝔽 → CProg 𝔽 n Ans α),
      ((rowValProg r v js acc).bind f).cost O Vf M wO wV wE wT =
        js.length * (wE + wT * 2) +
          (f (acc + (js.map (fun j => M r j * v j)).sum)).cost O Vf M wO wV wE wT := by
  intro js
  induction js with
  | nil =>
    intro acc f
    simp [rowValProg, CProg.bind]
  | cons j js ih =>
    intro acc f
    simp only [rowValProg, CProg.bind, CProg.cost]
    rw [ih]
    simp only [List.map_cons, List.sum_cons, add_assoc, List.length_cons]
    ring

lemma selectStepProg_bind_prob {α : Type} (O : (Fin n → 𝔽) → Ans)
    (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool) (M : Matrix (Fin n) (Fin n) 𝔽) (P : α → Prop)
    (v ystar y : Fin n → 𝔽) (f : (Fin n → 𝔽) → CProg 𝔽 n Ans α) :
    ((selectStepProg v ystar y).bind f).prob O Vf M P =
      (f (selectStep M v ystar y)).prob O Vf M P := by
  unfold selectStepProg selectStep
  simp only [CProg.bind, CProg.prob]
  rcases h : firstDiff y ystar with _ | r
  · simp only [CProg.bind]
  · simp only
    rw [bind_assoc', rowValProg_bind_prob]
    simp only [CProg.bind, CProg.prob, zero_add, suppList_sum]

lemma selectStepProg_bind_cost {α : Type} (O : (Fin n → 𝔽) → Ans)
    (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool) (M : Matrix (Fin n) (Fin n) 𝔽)
    (wO wV wE wT : ℕ) (v ystar y : Fin n → 𝔽) (f : (Fin n → 𝔽) → CProg 𝔽 n Ans α)
    (B : ℕ) (hB1 : wT * n ≤ B) (hB2 : 0 < n → wT * n + wt v * (wE + wT * 2) + wT ≤ B) :
    ((selectStepProg v ystar y).bind f).cost O Vf M wO wV wE wT ≤
      B + (f (selectStep M v ystar y)).cost O Vf M wO wV wE wT := by
  unfold selectStepProg selectStep
  simp only [CProg.bind, CProg.cost]
  rcases h : firstDiff y ystar with _ | r
  · simp only [CProg.bind]
    omega
  · have hn : 0 < n := Fin.pos r
    have hB := hB2 hn
    simp only
    rw [bind_assoc', rowValProg_bind_cost]
    simp only [CProg.bind, CProg.cost, zero_add, suppList_sum, suppList_length]
    omega

lemma selectLoop_prob (O : (Fin n → 𝔽) → Ans)
    (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool) (M : Matrix (Fin n) (Fin n) 𝔽)
    (P : (Fin n → 𝔽) → Prop) (v : Fin n → 𝔽) :
    ∀ (ys : List (Fin n → 𝔽)) (ystar : Fin n → 𝔽),
      (selectLoop (Ans := Ans) v ys ystar).prob O Vf M P =
        (CProg.ret (ys.foldl (selectStep M v) ystar) : CProg 𝔽 n Ans (Fin n → 𝔽)).prob
          O Vf M P := by
  intro ys
  induction ys with
  | nil => intro ystar; rfl
  | cons y ys ih =>
    intro ystar
    simp only [selectLoop]
    rw [selectStepProg_bind_prob, ih]
    rfl

lemma selectLoop_cost (O : (Fin n → 𝔽) → Ans)
    (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool) (M : Matrix (Fin n) (Fin n) 𝔽)
    (wO wV wE wT : ℕ) (v : Fin n → 𝔽)
    (B : ℕ) (hB1 : wT * n ≤ B) (hB2 : 0 < n → wT * n + wt v * (wE + wT * 2) + wT ≤ B) :
    ∀ (ys : List (Fin n → 𝔽)) (ystar : Fin n → 𝔽),
      (selectLoop (Ans := Ans) v ys ystar).cost O Vf M wO wV wE wT ≤ ys.length * B := by
  intro ys
  induction ys with
  | nil => intro ystar; simp [selectLoop, CProg.cost]
  | cons y ys ih =>
    intro ystar
    simp only [selectLoop]
    have h1 := selectStepProg_bind_cost O Vf M wO wV wE wT v ystar y (selectLoop v ys) B hB1 hB2
    have h2 := ih (selectStep M v ystar y)
    rw [List.length_cons]
    nlinarith

end Select

end P2M_0b85344d

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ}
        (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) (Ls : List (Fin n → 𝔽)), Ls ≠ [] →
        (selectProg (Ans := Unit) v Ls).prob (fun _ => ()) (fun _ _ => true) M
            (· = select M v Ls) = 1 ∧
        select M v Ls ∈ Ls ∧
        ((selectProg (Ans := Unit) v Ls).cost (fun _ => ()) (fun _ _ => true) M 0 0 1 1 : ℝ) ≤
          C * (Ls.length * ((n : ℝ) + wt v)) ∧
        (selectProg (Ans := Unit) v Ls).cost (fun _ => ()) (fun _ _ => true) M 0 0 1 0 ≤
          Ls.length * wt v ∧
        (M *ᵥ v ∈ Ls → select M v Ls = M *ᵥ v) := by
  refine ⟨3, by norm_num, ?_⟩
  intro 𝔽 _ _ _ n M v Ls hLs
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hLs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [selectProg]
    rw [P2M_0b85344d.selectLoop_prob]
    simp only [CProg.prob]
    exact if_pos rfl
  · show ys.foldl (selectStep M v) y ∈ y :: ys
    rcases P2M_0b85344d.foldl_mem M v ys y with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  · have h := P2M_0b85344d.selectLoop_cost (Ans := Unit) (fun _ => ()) (fun _ _ => true) M
      0 0 1 1 v (2 * n + 3 * wt v) (by omega) (by intro hn; omega) ys y
    simp only [selectProg]
    have h' : (selectLoop (Ans := Unit) v ys y).cost (fun _ => ()) (fun _ _ => true) M 0 0 1 1 ≤
        3 * ((ys.length + 1) * (n + wt v)) := by
      have : ys.length * (2 * n + 3 * wt v) ≤ 3 * ((ys.length + 1) * (n + wt v)) := by
        nlinarith
      omega
    rw [List.length_cons]
    exact_mod_cast h'
  · have h := P2M_0b85344d.selectLoop_cost (Ans := Unit) (fun _ => ()) (fun _ _ => true) M
      0 0 1 0 v (wt v) (by omega) (by intro hn; omega) ys y
    simp only [selectProg, List.length_cons]
    nlinarith
  · exact P2M_0b85344d.select_eq_of_mem M v _

