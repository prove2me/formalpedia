-- Prove2me | solution 1 for AHU.PathProblems.theorem_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T19:14:03.256014+00:00
-- url     : https://prove2.me/submissions/6eb757a1-45ad-4359-bdc3-dd6e965ae3cc

import Mathlib
import Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring
import Definitions.hex_0c.hex_4c.Def_AHU_PathProblems_DiPath
import Definitions.hex_ad.hex_ee.Def_AHU_PathProblems_PathCost
import Definitions.hex_a0.hex_d3.Def_AHU_PathProblems_Algorithm55

/-!
# AHU 1974, Theorem 5.5: Kleene's algorithm (Algorithm 5.5) over a closed semiring

Algorithm 5.5 computes all path costs `c(v_i, v_j)` and uses `n + 4n³ ≤ 5n³` operations.
See `explanations/AHU_PathProblems_theorem_5_5.md`.
-/

universe u

namespace AHU55Aux
open AHU.PathProblems
theorem loop_run {α : Type} {β : Type u} (xs : List α)
    (f : α → β → StateM (ULift.{u} ℕ) (ForInStep β)) (g : β → α → β) (c : ℕ)
    (hf : ∀ a b s, (f a b).run s = (ForInStep.yield (g b a), ⟨s.down + c⟩)) :
    ∀ b s, (forIn xs b f).run s = (xs.foldl g b, ⟨s.down + c * xs.length⟩) := by
  induction xs with
  | nil => intro b s; rfl
  | cons a as ih =>
    intro b s
    simp only [List.forIn_cons, StateT.run_bind, hf]
    show (forIn as (g b a) f).run _ = _
    rw [ih]
    simp only [List.foldl_cons, List.length_cons]
    congr 2; ring

open Classical in
/-- Folding "overwrite" steps: each step overwrites the entries selected by `R a` with the
fixed values `h`. -/
theorem foldl_overwrite {α X Y : Type} {S : Type u} (xs : List α)
    (g : (X → Y → S) → α → (X → Y → S)) (R : α → X → Y → Prop) (h : X → Y → S)
    (hg1 : ∀ C a x y, R a x y → g C a x y = h x y)
    (hg2 : ∀ C a x y, ¬ R a x y → g C a x y = C x y) :
    ∀ C x y, xs.foldl g C x y = if (∃ a ∈ xs, R a x y) then h x y else C x y := by
  induction xs with
  | nil => intro C x y; simp
  | cons a as ih =>
    intro C x y
    rw [List.foldl_cons, ih]
    by_cases h1 : ∃ b ∈ as, R b x y
    · have : ∃ b ∈ a :: as, R b x y := by
        obtain ⟨b, hb, hb'⟩ := h1; exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
      rw [if_pos h1, if_pos this]
    · rw [if_neg h1]
      by_cases h2 : R a x y
      · rw [hg1 _ _ _ _ h2, if_pos ⟨a, List.mem_cons_self, h2⟩]
      · have : ¬ ∃ b ∈ a :: as, R b x y := by
          rintro ⟨b, hb, hb'⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · exact h2 hb'
          · exact h1 ⟨b, hb, hb'⟩
        rw [hg2 _ _ _ _ h2, if_neg this]

variable {S : Type u} [Semiring S] [CountableSum S]

/-- The matrix `C⁰` of lines 1–2. -/
def initMat {n : ℕ} (l : Fin n → Fin n → S) : Fin n → Fin n → S :=
  fun i j => if i = j then 1 + l i i else l i j

/-- One pass of lines 4–5 with the pivot `k`. -/
def stepMat {n : ℕ} (k : Fin n) (D : Fin n → Fin n → S) : Fin n → Fin n → S :=
  fun i j => D i j + D i k * cstar (D k k) * D k j

omit [Semiring S] [CountableSum S] in
theorem update2_apply {n : ℕ} (C : Fin n → Fin n → S) (i j : Fin n) (w : S) (x y : Fin n) :
    Function.update C i (Function.update (C i) j w) x y = if x = i ∧ y = j then w else C x y := by
  by_cases hx : x = i
  · subst hx; by_cases hy : y = j
    · subst hy; simp
    · simp [hy]
  · simp [hx]

omit [Semiring S] [CountableSum S] in
theorem fold_row {n : ℕ} (i : Fin n) (h : Fin n → Fin n → S) (P : Fin n → Prop) [DecidablePred P]
    (C : Fin n → Fin n → S) (x y : Fin n) :
    (List.finRange n).foldl (fun C j => if P j then
      Function.update C i (Function.update (C i) j (h i j)) else C) C x y =
      if x = i ∧ P y then h x y else C x y := by
  classical
  rw [foldl_overwrite (R := fun j x y => P j ∧ x = i ∧ y = j) (h := h)]
  · by_cases hx : x = i
    · by_cases hy : P y
      · rw [if_pos ⟨y, List.mem_finRange y, hy, hx, rfl⟩, if_pos ⟨hx, hy⟩]
      · rw [if_neg, if_neg]
        · exact fun h => hy h.2
        · rintro ⟨j, -, hj, -, rfl⟩; exact hy hj
    · rw [if_neg, if_neg]
      · exact fun h => hx h.1
      · rintro ⟨j, -, -, h, -⟩; exact hx h
  · rintro C j x y ⟨hj, rfl, rfl⟩
    simp [hj]
  · intro C j x y hR
    by_cases hj : P j
    · simp only [hj, if_true, update2_apply]
      rw [if_neg]; rintro ⟨h1, h2⟩; exact hR ⟨hj, h1, h2⟩
    · simp [hj]

theorem fold_step {n : ℕ} (k : Fin n) (C : Fin n → Fin n → S) :
    (List.finRange n).foldl (fun C' i => (List.finRange n).foldl
      (fun C'' j => Function.update C'' i (Function.update (C'' i) j
        (C i j + C i k * cstar (C k k) * C k j))) C') C = stepMat k C := by
  classical
  funext x y
  rw [foldl_overwrite (R := fun i x _ => x = i) (h := stepMat k C)]
  · rw [if_pos ⟨x, List.mem_finRange x, rfl⟩]
  · rintro C' i x y rfl
    have := fold_row x (stepMat k C) (fun _ => True) C' x y
    simp only [if_true] at this
    simpa [stepMat] using this
  · intro C' i x y hx
    have := fold_row i (stepMat k C) (fun _ => True) C' x y
    simp only [if_true] at this
    rw [if_neg (fun h => hx h.1)] at this
    simpa [stepMat] using this

omit [CountableSum S] in
theorem fold_init {n : ℕ} (l : Fin n → Fin n → S) :
    (List.finRange n).foldl (fun C i => (List.finRange n).foldl (fun C j => if i ≠ j then
          Function.update C i (Function.update (C i) j (l i j)) else C) C)
          ((List.finRange n).foldl
            (fun C i => Function.update C i (Function.update (C i) i (1 + l i i))) (fun _ _ => 0))
      = initMat l := by
  classical
  funext x y
  rw [foldl_overwrite (R := fun i x y => x = i ∧ x ≠ y) (h := l)]
  · rw [foldl_overwrite (R := fun i x y => x = i ∧ y = i) (h := fun i _ => 1 + l i i)]
    · unfold initMat
      by_cases hxy : x = y
      · subst hxy
        rw [if_neg, if_pos ⟨x, List.mem_finRange x, rfl, rfl⟩, if_pos rfl]
        rintro ⟨_, -, -, h⟩; exact h rfl
      · rw [if_pos ⟨x, List.mem_finRange x, rfl, hxy⟩, if_neg hxy]
    · rintro C i x y ⟨rfl, rfl⟩; simp
    · intro C i x y h
      rw [update2_apply, if_neg]
      rintro ⟨rfl, rfl⟩; exact h ⟨rfl, rfl⟩
  · rintro C i x y ⟨rfl, hxy⟩
    have := fold_row x l (fun j => x ≠ j) C x y
    rw [if_pos ⟨rfl, hxy⟩] at this
    exact this
  · intro C i x y h
    have := fold_row i l (fun j => i ≠ j) C x y
    rw [if_neg] at this
    · exact this
    · rintro ⟨rfl, h2⟩; exact h ⟨rfl, h2⟩

theorem run_bind_of {σ α β : Type u} (x : StateM σ α) (f : α → StateM σ β) (s : σ) (a : α)
    (s' : σ) (h : x.run s = (a, s')) : (x >>= f).run s = (f a).run s' := by
  rw [StateT.run_bind, h]; rfl

theorem alg_run_raw (n : ℕ) (l : Fin n → Fin n → S) (s : ULift.{u} ℕ) :
    (algorithm55 n l).run s =
      ((List.finRange n).foldl (fun C k => stepMat k C)
        ((List.finRange n).foldl (fun C i => (List.finRange n).foldl (fun C j => if i ≠ j then
          Function.update C i (Function.update (C i) j (l i j)) else C) C)
          ((List.finRange n).foldl
            (fun C i => Function.update C i (Function.update (C i) i (1 + l i i))) (fun _ _ => 0))),
        ⟨s.down + (n + 4 * n ^ 3)⟩) := by
  unfold algorithm55
  refine (run_bind_of _ _ _ _ _ (loop_run _ _
    (fun C i => Function.update C i (Function.update (C i) i (1 + l i i))) 1 ?_ _ _)).trans ?_
  · intros; rfl
  refine (run_bind_of _ _ _ _ _ (loop_run _ _
    (fun C i => (List.finRange n).foldl (fun C j => if i ≠ j then
      Function.update C i (Function.update (C i) j (l i j)) else C) C) 0 ?_ _ _)).trans ?_
  · intro i C s
    refine (run_bind_of _ _ _ _ _ (loop_run _ _ (fun C j => if i ≠ j then
      Function.update C i (Function.update (C i) j (l i j)) else C) 0 ?_ _ _)).trans ?_
    · intro j C s
      by_cases h : i = j
      · simp [h]; rfl
      · simp [h]; rfl
    · simp; rfl
  refine (run_bind_of _ _ _ _ _ (loop_run _ _ (fun C k => stepMat k C) (4 * n * n) ?_ _ _)).trans ?_
  · intro k C s
    refine (run_bind_of _ _ _ _ _ (loop_run _ _ (fun C' i => (List.finRange n).foldl
      (fun C'' j => Function.update C'' i (Function.update (C'' i) j
        (C i j + C i k * cstar (C k k) * C k j))) C') (4 * n) ?_ _ _)).trans ?_
    · intro i C' s
      refine (run_bind_of _ _ _ _ _ (loop_run _ _ (fun C'' j => Function.update C'' i
        (Function.update (C'' i) j (C i j + C i k * cstar (C k k) * C k j))) 4 ?_ _ _)).trans ?_
      · intro j C'' s; rfl
      · simp; rfl
    · simp only [List.length_finRange]
      rw [fold_step]; rfl
  · simp; ring_nf; rfl

theorem alg_run (n : ℕ) (l : Fin n → Fin n → S) (s : ULift.{u} ℕ) :
    (algorithm55 n l).run s =
      ((List.finRange n).foldl (fun C k => stepMat k C) (initMat l), ⟨s.down + (n + 4 * n ^ 3)⟩) := by
  rw [alg_run_raw, fold_init]

section Sums
variable {S : Type u} [Semiring S] [CountableSum S]

theorem csum_sum (hS : IsClosedSemiring S) {α β : Type} [Countable α] [Countable β]
    (f : α ⊕ β → S) : csum f = csum (fun a => f (Sum.inl a)) + csum (fun b => f (Sum.inr b)) := by
  let e := Equiv.sumEquivSigmaBool α β
  have : ∀ b : Bool, Countable (bif b then β else α) := fun b => by cases b <;> assumption
  have h1 : csum f = csum (fun x => f (e.symm x)) :=
    (hS.csum_comp_surjective f e.symm e.symm.surjective).symm
  rw [h1, hS.csum_sigma, hS.csum_fintype, Fintype.sum_bool, add_comm]
  rfl

/-- The sum of `f` over a set of lists. -/
def ssum {V : Type} [Countable V] (T : Set (List V)) (f : List V → S) : S :=
  csum (fun p : T => f p.1)

variable {V : Type} [Countable V]

theorem ssum_union (hS : IsClosedSemiring S) (A B : Set (List V)) (f : List V → S) :
    ssum (A ∪ B) f = ssum A f + ssum B f := by
  let g : A ⊕ B → ↥(A ∪ B) := Sum.elim (fun a => ⟨a.1, Or.inl a.2⟩) (fun b => ⟨b.1, Or.inr b.2⟩)
  have hg : Function.Surjective g := by
    rintro ⟨x, hx | hx⟩
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  unfold ssum
  rw [← hS.csum_comp_surjective _ g hg, csum_sum hS]
  rfl

theorem ssum_empty (hS : IsClosedSemiring S) (f : List V → S) : ssum (∅ : Set (List V)) f = 0 := by
  unfold ssum; rw [hS.csum_fintype]; simp

theorem ssum_singleton (hS : IsClosedSemiring S) (x : List V) (f : List V → S) :
    ssum ({x} : Set (List V)) f = f x := by
  unfold ssum; rw [hS.csum_fintype]; simp

theorem ssum_iUnion (hS : IsClosedSemiring S) (A : ℕ → Set (List V)) (f : List V → S) :
    ssum (⋃ m, A m) f = csum (fun m => ssum (A m) f) := by
  let g : (Σ m, ↥(A m)) → ↥(⋃ m, A m) := fun x => ⟨x.2.1, Set.mem_iUnion.2 ⟨x.1, x.2.2⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
    exact ⟨⟨m, ⟨x, hm⟩⟩, rfl⟩
  unfold ssum
  rw [← hS.csum_comp_surjective _ g hg, hS.csum_sigma]
  rfl

theorem ssum_image2 (hS : IsClosedSemiring S) (A B : Set (List V)) (f g h : List V → S)
    (hf : ∀ p ∈ A, ∀ q ∈ B, f (p ++ q) = g p * h q) :
    ssum (Set.image2 (· ++ ·) A B) f = ssum A g * ssum B h := by
  let G : (Σ _ : ↥A, ↥B) → ↥(Set.image2 (· ++ ·) A B) :=
    fun x => ⟨x.1.1 ++ x.2.1, Set.mem_image2_of_mem x.1.2 x.2.2⟩
  have hG : Function.Surjective G := by
    rintro ⟨_, p, hp, q, hq, rfl⟩
    exact ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, rfl⟩
  unfold ssum
  rw [← hS.csum_comp_surjective _ G hG, hS.csum_sigma, hS.csum_mul]
  congr 1; funext a
  rw [hS.mul_csum]
  congr 1; funext b
  exact hf a.1 a.2 b.1 b.2

end Sums

section Paths
variable {n : ℕ} (E : Fin n → Fin n → Prop)

/-- All intermediate vertices of `p` (i.e. all but the last vertex of the list) are among
`v₁, …, v_k`, i.e. have index `< k`. -/
def Good (k : ℕ) (p : List (Fin n)) : Prop := ∀ x ∈ p.dropLast, x.val < k

/-- The paths from `v` to `w` all of whose intermediate vertices have index `< k`. -/
def PS (k : ℕ) (v w : Fin n) : Set (List (Fin n)) := {p | IsPathFrom E v w p ∧ Good k p}

variable {E}

theorem isPath_append {v u w : Fin n} {p q : List (Fin n)} (hp : IsPathFrom E v u p)
    (hq : IsPathFrom E u w q) : IsPathFrom E v w (p ++ q) := by
  induction p generalizing v with
  | nil => cases hp; exact hq
  | cons a r ih => exact ⟨hp.1, ih hp.2⟩

theorem label_append {S : Type u} [Semiring S] (l : Fin n → Fin n → S) {v u : Fin n}
    {p : List (Fin n)} (hp : IsPathFrom E v u p) (q : List (Fin n)) :
    pathLabel l v (p ++ q) = pathLabel l v p * pathLabel l u q := by
  induction p generalizing v with
  | nil => cases hp; simp [pathLabel]
  | cons a r ih =>
    simp only [List.cons_append, pathLabel]
    rw [ih hp.2, mul_assoc]

theorem mem_path {v u : Fin n} {p : List (Fin n)} (hp : IsPathFrom E v u p) {x : Fin n}
    (hx : x ∈ p) : x ∈ p.dropLast ∨ x = u := by
  induction p generalizing v with
  | nil => simp at hx
  | cons a r ih =>
    rcases r with _ | ⟨b, r⟩
    · have : a = u := hp.2
      simp at hx; right; rw [hx, this]
    · rw [List.dropLast_cons_of_ne_nil (by simp)]
      rcases List.mem_cons.1 hx with rfl | hx
      · left; exact List.mem_cons_self
      · rcases ih hp.2 hx with h | h
        · left; exact List.mem_cons_of_mem _ h
        · right; exact h

theorem good_mono {k k' : ℕ} {p : List (Fin n)} (hp : Good k p) (hk : k ≤ k') : Good k' p :=
  fun x hx => lt_of_lt_of_le (hp x hx) hk

theorem good_append {k : ℕ} {v u : Fin n} {p q : List (Fin n)} (hp : IsPathFrom E v u p)
    (hu : u.val < k) (hgp : Good k p) (hgq : Good k q) : Good k (p ++ q) := by
  intro x hx
  by_cases hq : q = []
  · subst hq; simp only [List.append_nil] at hx; exact hgp x hx
  · rw [List.dropLast_append_of_ne_nil hq] at hx
    rcases List.mem_append.1 hx with h | h
    · rcases mem_path hp h with h' | h'
      · exact hgp x h'
      · rw [h']; exact hu
    · exact hgq x h

theorem good_of_not_mem {k : ℕ} {kk : Fin n} (hkk : kk.val = k) {p : List (Fin n)}
    (hp : Good (k + 1) p) (hn : kk ∉ p.dropLast) : Good k p := by
  intro x hx
  have h1 := hp x hx
  have h2 : x.val ≠ k := fun h => hn (by rwa [show kk = x from Fin.ext (by omega)])
  omega

theorem split_path {k : ℕ} {kk : Fin n} (hkk : kk.val = k) {v w : Fin n} {p : List (Fin n)}
    (hp : IsPathFrom E v w p) (hg : Good (k + 1) p) (hm : kk ∈ p.dropLast) :
    ∃ p1 r, p = p1 ++ r ∧ IsPathFrom E v kk p1 ∧ Good k p1 ∧ IsPathFrom E kk w r ∧
      Good (k + 1) r ∧ r.length < p.length := by
  induction p generalizing v with
  | nil => simp at hm
  | cons a r ih =>
    have hr : r ≠ [] := by rintro rfl; simp at hm
    unfold Good at hg
    rw [List.dropLast_cons_of_ne_nil hr] at hm hg
    have hgr : Good (k + 1) r := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    by_cases ha : a = kk
    · subst ha
      refine ⟨[a], r, rfl, ⟨hp.1, rfl⟩, ?_, hp.2, hgr, by simp⟩
      intro x hx; simp at hx
    · have hm' : kk ∈ r.dropLast := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd h.symm ha
        · exact h
      obtain ⟨p1, r', rfl, h1, h2, h3, h4, h5⟩ := ih hp.2 hgr hm'
      refine ⟨a :: p1, r', rfl, ⟨hp.1, h1⟩, ?_, h3, h4, by simp only [List.length_cons, List.length_append]; omega⟩
      have hp1 : p1 ≠ [] := by rintro rfl; exact ha h1
      intro x hx
      rw [List.dropLast_cons_of_ne_nil hp1] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · have := hg x List.mem_cons_self
        have h' : x.val ≠ k := fun h => ha (Fin.ext (by omega))
        omega
      · exact h2 x hx

/-- Concatenations of `m` cycles at `u` whose intermediate vertices have index `< k`. -/
def Pow (k : ℕ) (u : Fin n) : ℕ → Set (List (Fin n))
  | 0 => {[]}
  | m + 1 => Set.image2 (· ++ ·) (PS E k u u) (Pow k u m)

variable (E) in
/-- All finite concatenations of such cycles. -/
def Cyc (k : ℕ) (u : Fin n) : Set (List (Fin n)) := ⋃ m, Pow (E := E) k u m

theorem pow_sub {k : ℕ} {kk : Fin n} (hkk : kk.val = k) :
    ∀ m, ∀ c ∈ Pow (E := E) k kk m, c ∈ PS E (k + 1) kk kk := by
  intro m
  induction m with
  | zero =>
    intro c hc
    rw [Pow, Set.mem_singleton_iff] at hc; subst hc
    exact ⟨rfl, fun x hx => by simp at hx⟩
  | succ m ih =>
    rintro _ ⟨p, hp, c, hc, rfl⟩
    have hc' := ih c hc
    exact ⟨isPath_append hp.1 hc'.1,
      good_append hp.1 (by omega) (good_mono hp.2 (Nat.le_succ k)) hc'.2⟩

theorem claim {k : ℕ} {kk : Fin n} (hkk : kk.val = k) (j : Fin n) :
    ∀ N, ∀ r : List (Fin n), r.length < N → r ∈ PS E (k + 1) kk j →
      ∃ c ∈ Cyc E k kk, ∃ p2 ∈ PS E k kk j, r = c ++ p2 := by
  intro N
  induction N with
  | zero => intro r hr; omega
  | succ N ih =>
    intro r hr hrP
    by_cases hm : kk ∈ r.dropLast
    · obtain ⟨p1, r', rfl, h1, h2, h3, h4, h5⟩ := split_path hkk hrP.1 hrP.2 hm
      obtain ⟨c, hc, p2, hp2, rfl⟩ := ih r' (by omega) ⟨h3, h4⟩
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc
      refine ⟨p1 ++ c, Set.mem_iUnion.2 ⟨m + 1, Set.mem_image2_of_mem ⟨h1, h2⟩ hm⟩, p2, hp2, ?_⟩
      rw [List.append_assoc]
    · exact ⟨[], Set.mem_iUnion.2 ⟨0, rfl⟩, r, ⟨hrP.1, good_of_not_mem hkk hrP.2 hm⟩, rfl⟩

theorem PS_succ {k : ℕ} {kk : Fin n} (hkk : kk.val = k) (i j : Fin n) :
    PS E (k + 1) i j = PS E k i j ∪
      Set.image2 (· ++ ·) (Set.image2 (· ++ ·) (PS E k i kk) (Cyc E k kk)) (PS E k kk j) := by
  ext p
  constructor
  · intro hp
    by_cases hm : kk ∈ p.dropLast
    · right
      obtain ⟨p1, r, rfl, h1, h2, h3, h4, -⟩ := split_path hkk hp.1 hp.2 hm
      obtain ⟨c, hc, p2, hp2, rfl⟩ := claim hkk j _ r (Nat.lt_succ_self _) ⟨h3, h4⟩
      exact ⟨p1 ++ c, Set.mem_image2_of_mem ⟨h1, h2⟩ hc, p2, hp2, List.append_assoc _ _ _⟩
    · left; exact ⟨hp.1, good_of_not_mem hkk hp.2 hm⟩
  · rintro (hp | ⟨_, ⟨p1, hp1, c, hc, rfl⟩, p2, hp2, rfl⟩)
    · exact ⟨hp.1, good_mono hp.2 (Nat.le_succ k)⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc
      have hc' := pow_sub hkk m c hm
      have h1 := isPath_append hp1.1 hc'.1
      refine ⟨isPath_append h1 hp2.1, good_append h1 (by omega) ?_ (good_mono hp2.2 (Nat.le_succ k))⟩
      exact good_append hp1.1 (by omega) (good_mono hp1.2 (Nat.le_succ k)) hc'.2

theorem PS_zero (i j : Fin n) :
    PS E 0 i j = {p | p = [] ∧ i = j} ∪ {p | p = [j] ∧ E i j} := by
  ext p
  rcases p with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp [PS, Good, IsPathFrom]
  · simp only [PS, Good, IsPathFrom, Set.mem_ofPred_eq, Set.mem_union, List.cons.injEq]
    constructor
    · rintro ⟨⟨h1, rfl⟩, -⟩; exact Or.inr ⟨⟨rfl, trivial⟩, h1⟩
    · rintro (⟨h, -⟩ | ⟨⟨rfl, -⟩, h⟩)
      · exact absurd h (by simp)
      · exact ⟨⟨h, rfl⟩, fun x hx => by simp at hx⟩
  · simp only [PS, Good, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨-, h⟩
      have := h a (by simp)
      omega
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> simp at h

end Paths

section Costs
variable {S : Type u} [Semiring S] [CountableSum S] {n : ℕ} (E : Fin n → Fin n → Prop)
  (l : Fin n → Fin n → S)

/-- `C^k_{ij}`: the sum of the labels of the paths from `v_i` to `v_j` all of whose
intermediate vertices have index `< k`. -/
def Ck (k : ℕ) (i j : Fin n) : S := ssum (PS E k i j) (pathLabel l i)

variable {E l}

theorem ssum_pow (hS : IsClosedSemiring S) (k : ℕ) (kk : Fin n) (m : ℕ) :
    ssum (Pow (E := E) k kk m) (pathLabel l kk) = Ck E l k kk kk ^ m := by
  induction m with
  | zero => rw [Pow, ssum_singleton hS, pow_zero]; rfl
  | succ m ih =>
    rw [Pow, ssum_image2 hS _ _ _ (pathLabel l kk) (pathLabel l kk), ih, pow_succ']
    · rfl
    · intro p hp q _
      exact label_append l hp.1 q

theorem ssum_cyc (hS : IsClosedSemiring S) (k : ℕ) (kk : Fin n) :
    ssum (Cyc E k kk) (pathLabel l kk) = cstar (Ck E l k kk kk) := by
  rw [Cyc, ssum_iUnion hS, cstar]
  congr 1; funext m
  exact ssum_pow hS k kk m

theorem Ck_succ (hS : IsClosedSemiring S) {k : ℕ} {kk : Fin n} (hkk : kk.val = k) (i j : Fin n) :
    Ck E l (k + 1) i j =
      Ck E l k i j + Ck E l k i kk * cstar (Ck E l k kk kk) * Ck E l k kk j := by
  unfold Ck
  rw [PS_succ hkk, ssum_union hS, ssum_image2 hS _ _ _ (pathLabel l i) (pathLabel l kk),
    ssum_image2 hS _ _ _ (pathLabel l i) (pathLabel l kk), ssum_cyc hS k kk]
  · rfl
  · intro p hp q _
    exact label_append l hp.1 q
  · rintro _ ⟨p, hp, c, hc, rfl⟩ q _
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc
    exact label_append l (isPath_append hp.1 (pow_sub hkk m c hm).1) q

theorem Ck_zero (hS : IsClosedSemiring S) (hl : ∀ i j, ¬ E i j → l i j = 0) (i j : Fin n) :
    Ck E l 0 i j = if i = j then 1 + l i i else l i j := by
  unfold Ck
  rw [PS_zero, ssum_union hS]
  have h1 : ssum {p : List (Fin n) | p = [] ∧ i = j} (pathLabel l i) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · rw [if_pos h, show {p : List (Fin n) | p = [] ∧ i = j} = {[]} by ext p; simp [h],
        ssum_singleton hS]; rfl
    · rw [if_neg h, show {p : List (Fin n) | p = [] ∧ i = j} = ∅ by ext p; simp [h], ssum_empty hS]
  have h2 : ssum {p : List (Fin n) | p = [j] ∧ E i j} (pathLabel l i) = l i j := by
    by_cases h : E i j
    · rw [show {p : List (Fin n) | p = [j] ∧ E i j} = {[j]} by ext p; simp [h],
        ssum_singleton hS]; simp [pathLabel]
    · rw [show {p : List (Fin n) | p = [j] ∧ E i j} = ∅ by ext p; simp [h], ssum_empty hS, hl i j h]
  rw [h1, h2]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem Ck_top (hS : IsClosedSemiring S) (i j : Fin n) : Ck E l n i j = pathCost E l i j := by
  unfold Ck ssum pathCost
  let g : ↥(PS E n i j) → DiPath E i j := fun p => ⟨p.1, p.2.1⟩
  have hg : Function.Surjective g := fun p => ⟨⟨p.1, p.2, fun x _ => x.2⟩, rfl⟩
  exact hS.csum_comp_surjective (fun p : DiPath E i j => pathLabel l i p.1) g hg

end Costs

section Main
variable {S : Type u} [Semiring S] [CountableSum S]

theorem fold_take (hS : IsClosedSemiring S) {n : ℕ} {E : Fin n → Fin n → Prop}
    {l : Fin n → Fin n → S} (hl : ∀ i j, ¬ E i j → l i j = 0) :
    ∀ m ≤ n, ((List.finRange n).take m).foldl (fun C k => stepMat k C) (initMat l) = Ck E l m := by
  intro m
  induction m with
  | zero =>
    intro _
    funext i j
    rw [List.take_zero, List.foldl_nil, Ck_zero hS hl]; rfl
  | succ m ih =>
    intro hm
    have hget : (List.finRange n)[m]? = some ⟨m, hm⟩ := by
      rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hm)]
      simp
    rw [List.take_add_one, List.foldl_append, ih (by omega), hget]
    funext i j
    rw [Ck_succ hS (kk := ⟨m, hm⟩) rfl]
    rfl

theorem output_eq (hS : IsClosedSemiring S) {n : ℕ} {E : Fin n → Fin n → Prop}
    {l : Fin n → Fin n → S} (hl : ∀ i j, ¬ E i j → l i j = 0) (i j : Fin n) :
    alg55Output n l i j = pathCost E l i j := by
  have h : alg55Output n l = ((algorithm55 n l).run ⟨0⟩).1 := rfl
  have ht : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by rw [List.length_finRange])
  rw [h, alg_run, ← Ck_top hS, ← fold_take hS hl n le_rfl, ht]

theorem ops_eq {n : ℕ} (l : Fin n → Fin n → S) : alg55Ops n l = n + 4 * n ^ 3 := by
  have h : alg55Ops n l = ((algorithm55 n l).run ⟨0⟩).2.down := rfl
  rw [h, alg_run]
  simp

end Main

end AHU55Aux

open AHU.PathProblems

theorem solution : ∃ C : ℕ, ∀ (S : Type u) [Semiring S] [CountableSum S],
    IsClosedSemiring S → ∀ (n : ℕ) (E : Fin n → Fin n → Prop) (l : Fin n → Fin n → S),
      (∀ i j, ¬ E i j → l i j = 0) →
        (∀ i j, alg55Output n l i j = pathCost E l i j) ∧ alg55Ops n l ≤ C * n ^ 3 := by
  refine ⟨5, fun S _ _ hS n E l hl => ⟨fun i j => AHU55Aux.output_eq hS hl i j, ?_⟩⟩
  rw [AHU55Aux.ops_eq]
  have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) n
  omega
