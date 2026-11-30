-- Prove2me | solution 1 for BatchMaxService.Metric.openTraversal_work_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:13:46.971627+00:00
-- url     : https://prove2.me/submissions/4de6209a-cc93-483b-8597-79c87ae339bb

import Mathlib
import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput
import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal
namespace BatchMaxService.Metric.TravT
open BatchMaxService.Metric
variable {n : ℕ}
section WL
variable [MetricSpace (Fin n)]
lemma wl_single (a : Fin n) : walkLength [a] = 0 := by simp [walkLength]
lemma wl_cons_cons (a b : Fin n) (l : List (Fin n)) :
    walkLength (a :: b :: l) = dist a b + walkLength (b :: l) := by
  simp [walkLength]
lemma wl_append : ∀ (A : List (Fin n)) (a x : Fin n) (B : List (Fin n)),
    (a :: A).getLast? = some x →
    walkLength ((a :: A) ++ B) = walkLength (a :: A) + walkLength (x :: B) := by
  intro A
  induction A with
  | nil =>
    intro a x B h
    simp at h; subst h; simp [wl_single]
  | cons b A ih =>
    intro a x B h
    rw [List.getLast?_cons_cons] at h
    show walkLength (a :: b :: (A ++ B)) = _
    rw [wl_cons_cons, wl_cons_cons]
    have := ih b x B h
    simp only [List.cons_append] at this
    rw [this]; ring
lemma wl_nonneg (L : List (Fin n)) : 0 ≤ walkLength L := by
  unfold walkLength
  apply List.sum_nonneg
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨uv, -, rfl⟩ := hy
  exact dist_nonneg
end WL
def iterP (p : Parents n) : ℕ → Fin n → Option (Fin n)
  | 0, u => some u
  | j + 1, u => (iterP p j u).bind p
lemma iterP_zero (p : Parents n) (u : Fin n) : iterP p 0 u = some u := rfl
lemma iterP_succ (p : Parents n) (j : ℕ) (u : Fin n) :
    iterP p (j + 1) u = (iterP p j u).bind p := rfl
lemma iterP_add (p : Parents n) (a : ℕ) : ∀ b (u : Fin n),
    iterP p (a + b) u = (iterP p a u).bind (iterP p b) := by
  intro b
  induction b with
  | zero => intro u; simp [iterP]
  | succ b ih =>
    intro u
    rw [← Nat.add_assoc, iterP_succ, ih]
    cases iterP p a u <;> simp [iterP_succ]
lemma iterP_succ' (p : Parents n) (j : ℕ) (u : Fin n) :
    iterP p (j + 1) u = (p u).bind (iterP p j) := by
  rw [Nat.add_comm, iterP_add]; simp [iterP]
def Ranked (p : Parents n) (r : Fin n → ℕ) : Prop := ∀ u v, p v = some u → r u < r v
lemma iterP_rank {p : Parents n} {r : Fin n → ℕ} (hr : Ranked p r) :
    ∀ j u v, iterP p j u = some v → r v ≤ r u ∧ (1 ≤ j → r v < r u) := by
  intro j
  induction j with
  | zero => intro u v h; simp [iterP] at h; subst h; simp
  | succ j ih =>
    intro u v h
    rw [iterP_succ] at h
    cases hw : iterP p j u with
    | none => rw [hw] at h; simp at h
    | some w =>
      rw [hw] at h
      simp only [Option.bind_some] at h
      have h1 := hr _ _ h
      have h2 := (ih u w hw).1
      exact ⟨by omega, fun _ => by omega⟩
lemma ancestor_iff (p : Parents n) (x : Fin n) : ∀ m y,
    ancestor p x m y = true ↔ ∃ j ≤ m, iterP p j y = some x := by
  intro m
  induction m with
  | zero =>
    intro y
    simp only [ancestor, decide_eq_true_eq, Nat.le_zero, exists_eq_left, iterP_zero,
      Option.some.injEq]
    exact eq_comm
  | succ m ih =>
    intro y
    by_cases hxy : x = y
    · subst hxy; simp only [ancestor, if_true, true_iff]; exact ⟨0, by omega, rfl⟩
    · have hne : ∀ j, iterP p j y = some x → j ≠ 0 := by
        intro j hj h0; subst h0; simp [iterP] at hj; exact hxy hj.symm
      cases hpy : p y with
      | none =>
        simp only [ancestor, hxy, if_false, hpy]
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro j _ hj
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hne j hj)
        rw [iterP_succ', hpy] at hj; simp at hj
      | some z =>
        simp only [ancestor, hxy, if_false, hpy]
        rw [ih z]
        constructor
        · rintro ⟨j, hj, h⟩; exact ⟨j + 1, by omega, by rw [iterP_succ', hpy]; simpa using h⟩
        · rintro ⟨j, hj, h⟩
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hne j h)
          rw [iterP_succ', hpy] at h
          exact ⟨j', by omega, by simpa using h⟩
noncomputable def Desc (p : Parents n) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => ∃ j, 1 ≤ j ∧ iterP p j u = some v
lemma mem_Desc (p : Parents n) (v u : Fin n) :
    u ∈ Desc p v ↔ ∃ j, 1 ≤ j ∧ iterP p j u = some v := by
  classical
  unfold Desc; simp
lemma mem_insert_Desc (p : Parents n) (w u : Fin n) :
    u ∈ insert w (Desc p w) ↔ ∃ j, iterP p j u = some w := by
  rw [Finset.mem_insert, mem_Desc]
  constructor
  · rintro (rfl | ⟨j, -, h⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · left; simp [iterP] at h; exact h
    · right; exact ⟨j, hj, h⟩
def cs (p : Parents n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun u => p u == some v
lemma mem_cs (p : Parents n) (v u : Fin n) : u ∈ cs p v ↔ p u = some v := by
  simp [cs]
lemma cs_nodup (p : Parents n) (v : Fin n) : (cs p v).Nodup :=
  (List.nodup_finRange n).filter _
section Ranked
variable {p : Parents n} {r : Fin n → ℕ} (hr : Ranked p r)
include hr
lemma not_mem_Desc_self (w : Fin n) : w ∉ Desc p w := by
  rw [mem_Desc]; rintro ⟨j, hj, h⟩
  have := (iterP_rank hr j w w h).2 hj; omega
lemma insert_Desc_sub (v w : Fin n) (hw : p w = some v) : insert w (Desc p w) ⊆ Desc p v := by
  intro u hu
  rw [mem_insert_Desc] at hu
  obtain ⟨j, h⟩ := hu
  rw [mem_Desc]
  exact ⟨j + 1, by omega, by rw [iterP_succ, h]; simpa using hw⟩
lemma sep (v w w' u : Fin n) (hw : p w = some v) (hw' : p w' = some v)
    (hu : u ∈ insert w (Desc p w)) (hu' : u ∈ insert w' (Desc p w')) : w = w' := by
  rw [mem_insert_Desc] at hu hu'
  obtain ⟨j, hj⟩ := hu
  obtain ⟨j', hj'⟩ := hu'
  have key : ∀ a b (x y : Fin n), iterP p a u = some x → iterP p b u = some y →
      p x = some v → p y = some v → a < b → False := by
    intro a b x y ha hb hx hy hab
    have h1 : iterP p (a + 1) u = some v := by rw [iterP_succ, ha]; simpa using hx
    obtain ⟨d, rfl⟩ : ∃ d, b = (a + 1) + d := ⟨b - (a + 1), by omega⟩
    rw [iterP_add, h1] at hb
    simp only [Option.bind_some] at hb
    have := (iterP_rank hr d v y hb).1
    have := hr _ _ hy
    omega
  rcases lt_trichotomy j j' with h | rfl | h
  · exact (key _ _ _ _ hj hj' hw hw' h).elim
  · rw [hj] at hj'; simpa using hj'
  · exact (key _ _ _ _ hj' hj hw' hw h).elim
lemma children_disjoint (v : Fin n) (L : List (Fin n)) (hL : ∀ w ∈ L, p w = some v) :
    (↑L.toFinset : Set (Fin n)).PairwiseDisjoint (fun w => insert w (Desc p w)) := by
  intro w hw w' hw' hne
  simp only [List.coe_toFinset, Set.mem_setOf_eq] at hw hw'
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu hu'
  exact hne (sep hr v w w' u (hL w hw) (hL w' hw') hu hu')
lemma children_sum_le (v : Fin n) (g : Fin n → ℝ) (hg : ∀ u, 0 ≤ g u) (L : List (Fin n))
    (hnd : L.Nodup) (hL : ∀ w ∈ L, p w = some v) :
    (L.map fun w => g w + ∑ u ∈ Desc p w, g u).sum ≤ ∑ u ∈ Desc p v, g u := by
  classical
  have h1 : (L.map fun w => g w + ∑ u ∈ Desc p w, g u).sum =
      ∑ u ∈ L.toFinset.biUnion (fun w => insert w (Desc p w)), g u := by
    rw [Finset.sum_biUnion (children_disjoint hr v L hL), List.sum_toFinset _ hnd]
    congr 1
    apply List.map_congr_left
    intro w _
    rw [Finset.sum_insert (not_mem_Desc_self hr w)]
  rw [h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨w, hw, hu⟩ := hu
    exact insert_Desc_sub hr v w (hL w (List.mem_toFinset.1 hw)) hu
  · intro u _ _; exact hg u
lemma children_card_le (v : Fin n) (L : List (Fin n))
    (hnd : L.Nodup) (hL : ∀ w ∈ L, p w = some v) :
    (L.map fun w => 1 + (Desc p w).card).sum ≤ (Desc p v).card := by
  classical
  have h1 : (L.map fun w => 1 + (Desc p w).card).sum =
      (L.toFinset.biUnion (fun w => insert w (Desc p w))).card := by
    rw [Finset.card_biUnion (children_disjoint hr v L hL), List.sum_toFinset _ hnd]
    congr 1
    apply List.map_congr_left
    intro w _
    rw [Finset.card_insert_of_notMem (not_mem_Desc_self hr w)]; ring
  rw [h1]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_biUnion] at hu
  obtain ⟨w, hw, hu⟩ := hu
  exact insert_Desc_sub hr v w (hL w (List.mem_toFinset.1 hw)) hu
end Ranked
def order (p : Parents n) (v : Fin n) (g : Option (Fin n)) : List (Fin n) :=
  (cs p v).filter (fun u => !(toward p u g)) ++ (cs p v).filter (fun u => toward p u g)
def Xs (p : Parents n) (k : ℕ) (v : Fin n) (g : Option (Fin n)) (u : Fin n) : List (Fin n) :=
  (dfsTour p k u (if toward p u g then g else none)).1 ++ (if toward p u g then [] else [v])
lemma foldl_fst {α β : Type} (F : List β × ℕ → α → List β × ℕ) (X : α → List β)
    (hF : ∀ acc u, (F acc u).1 = acc.1 ++ X u) :
    ∀ (l : List α) (init : List β × ℕ), (l.foldl F init).1 = init.1 ++ l.flatMap X := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a l ih => intro init; simp [List.foldl_cons, ih, hF, List.append_assoc]
lemma foldl_snd {α β : Type} (F : List β × ℕ → α → List β × ℕ) (X : α → List β) (Z : α → ℕ)
    (hF : ∀ acc u, (F acc u).1 = acc.1 ++ X u ∧ (F acc u).2 = acc.2 + Z u + acc.1.length) :
    ∀ (l : List α) (init : List β × ℕ), (l.foldl F init).2 ≤
      init.2 + (l.map fun u => Z u + (init.1.length + (l.flatMap X).length)).sum := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    rw [List.foldl_cons]
    refine le_trans (ih (F init a)) ?_
    rw [(hF init a).1, (hF init a).2]
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    have : (l.map fun u => Z u + ((init.1.length + (X a).length) + (l.flatMap X).length)).sum ≤
        (l.map fun u => Z u + (init.1.length + ((X a).length + (l.flatMap X).length))).sum := by
      apply List.sum_le_sum; intro u _; omega
    omega
lemma dfs_zero (p : Parents n) (v : Fin n) (g : Option (Fin n)) : dfsTour p 0 v g = ([v], 1) := rfl
lemma dfs_succ_fst (p : Parents n) (k : ℕ) (v : Fin n) (g : Option (Fin n)) :
    (dfsTour p (k + 1) v g).1 = v :: (order p v g).flatMap (Xs p k v g) := by
  simp only [dfsTour]
  rw [foldl_fst _ (Xs p k v g) (fun acc u => by simp [Xs, List.append_assoc])]
  rfl
lemma dfs_succ_snd (p : Parents n) (k : ℕ) (v : Fin n) (g : Option (Fin n)) :
    (dfsTour p (k + 1) v g).2 ≤ 20 * (n + 1) ^ 2 +
      ((order p v g).map fun u =>
        ((dfsTour p k u (if toward p u g then g else none)).2 +
          2 * (dfsTour p k u (if toward p u g then g else none)).1.length + 4 * (n + 1)) +
        (1 + ((order p v g).flatMap (Xs p k v g)).length)).sum := by
  simp only [dfsTour]
  exact le_trans (foldl_snd (fun (acc : List (Fin n) × ℕ) u =>
          (acc.1 ++ (dfsTour p k u (if toward p u g = true then g else none)).1 ++
              (if toward p u g = true then [] else [v]),
            acc.2 + (dfsTour p k u (if toward p u g = true then g else none)).2 + acc.1.length +
                2 * (dfsTour p k u (if toward p u g = true then g else none)).1.length +
              4 * (n + 1))) (Xs p k v g)
    (fun u => (dfsTour p k u (if toward p u g then g else none)).2 +
          2 * (dfsTour p k u (if toward p u g then g else none)).1.length + 4 * (n + 1))
    (fun acc u => ⟨by simp [Xs], by ring⟩) _ ([v], 20 * (n + 1) ^ 2)) (le_of_eq rfl)
lemma dfs_head (p : Parents n) : ∀ k (v : Fin n) g, ∃ rest, (dfsTour p k v g).1 = v :: rest := by
  intro k v g
  cases k with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨_, dfs_succ_fst p k v g⟩
lemma mem_order (p : Parents n) (v : Fin n) (g : Option (Fin n)) (u : Fin n) :
    u ∈ order p v g ↔ p u = some v := by
  unfold order
  rw [List.mem_append, List.mem_filter, List.mem_filter, mem_cs]
  cases toward p u g <;> simp
lemma order_perm (p : Parents n) (v : Fin n) (g : Option (Fin n)) : (order p v g).Perm (cs p v) := by
  unfold order
  refine List.perm_append_comm.trans ?_
  have := List.filter_append_perm (fun u => toward p u g) (cs p v)
  exact this
lemma order_nodup (p : Parents n) (v : Fin n) (g : Option (Fin n)) : (order p v g).Nodup :=
  (order_perm p v g).nodup_iff.2 (cs_nodup p v)
lemma dfs_cover (p : Parents n) : ∀ k (v : Fin n) g u j, j ≤ k → iterP p j u = some v →
    u ∈ (dfsTour p k v g).1 := by
  intro k
  induction k with
  | zero =>
    intro v g u j hj h
    obtain rfl : j = 0 := by omega
    simp [iterP] at h; subst h; simp [dfs_zero]
  | succ k ih =>
    intro v g u j hj h
    rw [dfs_succ_fst]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [iterP] at h; subst h; simp
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [iterP_succ] at h
      cases hw : iterP p j' u with
      | none => rw [hw] at h; simp at h
      | some w =>
        rw [hw] at h; simp only [Option.bind_some] at h
        apply List.mem_cons_of_mem
        rw [List.mem_flatMap]
        refine ⟨w, (mem_order p v g w).2 h, ?_⟩
        unfold Xs
        exact List.mem_append_left _ (ih w _ u j' (by omega) hw)
lemma dfs_mem (p : Parents n) (Q : Fin n → Prop) (hQ : ∀ u w, p u = some w → Q w → Q u) :
    ∀ k (v : Fin n) g, Q v → ∀ x ∈ (dfsTour p k v g).1, Q x := by
  intro k
  induction k with
  | zero => intro v g hv x hx; simp [dfs_zero] at hx; subst hx; exact hv
  | succ k ih =>
    intro v g hv x hx
    rw [dfs_succ_fst] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hv
    · rw [List.mem_flatMap] at hx
      obtain ⟨u, hu, hx⟩ := hx
      have hpu := (mem_order p v g u).1 hu
      unfold Xs at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ih u _ (hQ u v hpu hv) x hx
      · split_ifs at hx
        · simp at hx
        · simp at hx; subst hx; exact hv
lemma flatMap_congr' {α β : Type} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
lemma filter_eq_single {α : Type} (P : α → Bool) (t : α) : ∀ (l : List α), l.Nodup → t ∈ l →
    P t = true → (∀ x ∈ l, P x = true → x = t) → l.filter P = [t] := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons a l ih =>
    intro hnd ht hPt hall
    rw [List.nodup_cons] at hnd
    by_cases hat : a = t
    · subst hat
      rw [List.filter_cons_of_pos hPt]
      congr 1
      rw [List.filter_eq_nil_iff]
      intro x hx hPx
      exact hnd.1 (hall x (by simp [hx]) hPx ▸ hx)
    · have hPa : P a = false := by
        by_contra h; exact hat (hall a (by simp) (by simpa using h))
      rw [List.filter_cons_of_neg (by simp [hPa])]
      exact ih hnd.2 (by simpa [Ne.symm hat] using ht) hPt (fun x hx hPx => hall x (by simp [hx]) hPx)
lemma getLast_glue {α : Type} (A Y : List α) (v : α) (hA : A.getLast? = some v)
    (hY : (v :: Y).getLast? = some v) : (A ++ Y).getLast? = some v := by
  cases Y with
  | nil => simpa using hA
  | cons y Y =>
    rw [List.getLast?_append]
    rw [List.getLast?_cons_cons] at hY
    rw [hY]; rfl
section Len
variable [MetricSpace (Fin n)]
noncomputable def cst (p : Parents n) (u : Fin n) : ℝ :=
  match p u with
  | none => 0
  | some w => dist w u
lemma cst_nonneg (p : Parents n) (u : Fin n) : 0 ≤ cst p u := by
  unfold cst; cases p u <;> simp [dist_nonneg]
lemma cst_of {p : Parents n} {u v : Fin n} (h : p u = some v) : cst p u = dist v u := by
  simp [cst, h]
lemma wl_closed (v : Fin n) (S : Fin n → List (Fin n)) : ∀ (L : List (Fin n)),
    (∀ u ∈ L, ∃ rest, S u = u :: rest) → (∀ u ∈ L, (S u).getLast? = some u) →
    walkLength (v :: L.flatMap (fun u => S u ++ [v])) =
      (L.map fun u => 2 * dist v u + walkLength (S u)).sum ∧
    (v :: L.flatMap (fun u => S u ++ [v])).getLast? = some v := by
  intro L
  induction L with
  | nil => intro _ _; simp [wl_single]
  | cons u L ih =>
    intro hS hl
    obtain ⟨ih1, ih2⟩ := ih (fun x hx => hS x (by simp [hx])) (fun x hx => hl x (by simp [hx]))
    obtain ⟨rest, hr⟩ := hS u (by simp)
    have hlu := hl u (by simp)
    rw [hr] at hlu
    have e1 : v :: (u :: L).flatMap (fun u => S u ++ [v]) =
        (v :: (rest ++ [v] |>.cons u)) ++ L.flatMap (fun u => S u ++ [v]) := by
      simp [hr]
    rw [e1]
    have hlast : (v :: (rest ++ [v] |>.cons u)).getLast? = some v := by
      have : v :: (rest ++ [v] |>.cons u) = (v :: u :: rest) ++ [v] := by simp
      rw [this, List.getLast?_append]; simp
    constructor
    · rw [wl_append _ v v _ hlast, ih1]
      have e2 : walkLength (v :: (rest ++ [v] |>.cons u)) = 2 * dist v u + walkLength (u :: rest) := by
        rw [wl_cons_cons]
        have := wl_append rest u u [v] hlu
        simp only [List.cons_append] at this
        rw [this, wl_cons_cons, wl_single, dist_comm u v]; ring
      rw [e2]; simp only [List.map_cons, List.sum_cons, hr]
    · exact getLast_glue _ _ v hlast ih2
section RankedLen
variable {p : Parents n} {r : Fin n → ℕ} (hr : Ranked p r)
include hr
lemma order_sum_le (v : Fin n) (L : List (Fin n)) (hL : L.Perm (cs p v)) :
    (L.map fun u => 2 * (cst p u + ∑ x ∈ Desc p u, cst p x)).sum ≤ 2 * ∑ x ∈ Desc p v, cst p x := by
  rw [List.sum_map_mul_left, (hL.map _).sum_eq]
  have := children_sum_le hr v (cst p) (cst_nonneg p) (cs p v) (cs_nodup p v)
    (fun w hw => (mem_cs p v w).1 hw)
  linarith
lemma closed_core (k : ℕ) (v : Fin n) (L : List (Fin n)) (hL : ∀ u ∈ L, p u = some v)
    (IH : ∀ u, (dfsTour p k u none).1.getLast? = some u ∧
      walkLength (dfsTour p k u none).1 ≤ 2 * ∑ x ∈ Desc p u, cst p x) :
    (v :: L.flatMap (fun u => (dfsTour p k u none).1 ++ [v])).getLast? = some v ∧
    walkLength (v :: L.flatMap (fun u => (dfsTour p k u none).1 ++ [v])) ≤
      (L.map fun u => 2 * (cst p u + ∑ x ∈ Desc p u, cst p x)).sum := by
  obtain ⟨h1, h2⟩ := wl_closed v (fun u => (dfsTour p k u none).1) L
    (fun u _ => dfs_head p k u none) (fun u _ => (IH u).1)
  refine ⟨h2, ?_⟩
  rw [h1]
  apply List.sum_le_sum
  intro u hu
  have hpu : p u = some v := hL u hu
  rw [cst_of hpu]
  have := (IH u).2
  linarith
lemma dfs_closed : ∀ k (v : Fin n),
    (dfsTour p k v none).1.getLast? = some v ∧
    walkLength (dfsTour p k v none).1 ≤ 2 * ∑ u ∈ Desc p v, cst p u := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [dfs_zero, wl_single]
    refine ⟨rfl, ?_⟩
    have := Finset.sum_nonneg (fun u (_ : u ∈ Desc p v) => cst_nonneg p u); linarith
  | succ k ih =>
    intro v
    rw [dfs_succ_fst]
    have hX : Xs p k v none = fun u => (dfsTour p k u none).1 ++ [v] := by
      funext u; simp [Xs, toward]
    rw [hX]
    obtain ⟨h1, h2⟩ := closed_core hr k v (order p v none) (fun u hu => (mem_order p v none u).1 hu) ih
    exact ⟨h1, le_trans h2 (order_sum_le hr v _ (order_perm p v none))⟩
lemma dfs_open : ∀ k (v e : Fin n) j, j ≤ k → j ≤ n → iterP p j e = some v →
    (dfsTour p k v (some e)).1.getLast? = some e ∧
    walkLength (dfsTour p k v (some e)).1 ≤ 2 * ∑ u ∈ Desc p v, cst p u := by
  intro k
  induction k with
  | zero =>
    intro v e j hj _ h
    obtain rfl : j = 0 := by omega
    simp [iterP] at h; subst h
    simp only [dfs_zero, wl_single]
    refine ⟨rfl, ?_⟩
    have := Finset.sum_nonneg (fun u (_ : u ∈ Desc p e) => cst_nonneg p u); linarith
  | succ k ih =>
    intro v e j hj hjn h
    rw [dfs_succ_fst]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [iterP] at h; subst h
      have hnt : ∀ u ∈ order p e (some e), toward p u (some e) = false := by
        intro u hu
        have hpu := (mem_order p e _ u).1 hu
        by_contra hc
        simp only [Bool.not_eq_false] at hc
        rw [toward, ancestor_iff] at hc
        obtain ⟨i, -, hi⟩ := hc
        have := (iterP_rank hr i e u hi).1
        have := hr _ _ hpu
        omega
      rw [flatMap_congr' _ (Xs p k e (some e)) (fun u => (dfsTour p k u none).1 ++ [e])
        (fun u hu => by simp [Xs, hnt u hu])]
      obtain ⟨h1, h2⟩ := closed_core hr k e (order p e (some e)) (fun u hu => (mem_order p e _ u).1 hu)
        (dfs_closed hr k)
      exact ⟨h1, le_trans h2 (order_sum_le hr e _ (order_perm p e _))⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [iterP_succ] at h
      cases ht : iterP p j' e with
      | none => rw [ht] at h; simp at h
      | some t =>
        rw [ht] at h; simp only [Option.bind_some] at h
        have htw : toward p t (some e) = true := by
          rw [toward, ancestor_iff]; exact ⟨j', by omega, ht⟩
        have huniq : ∀ u ∈ cs p v, toward p u (some e) = true → u = t := by
          intro u hu hut
          rw [toward, ancestor_iff] at hut
          obtain ⟨i, -, hi⟩ := hut
          exact sep hr v u t e ((mem_cs p v u).1 hu) h
            ((mem_insert_Desc p u e).2 ⟨i, hi⟩) ((mem_insert_Desc p t e).2 ⟨j', ht⟩)
        have hT : (cs p v).filter (fun u => toward p u (some e)) = [t] :=
          filter_eq_single _ t _ (cs_nodup p v) ((mem_cs p v t).2 h) htw huniq
        set NT := (cs p v).filter (fun u => !(toward p u (some e))) with hNT
        have hord : order p v (some e) = NT ++ [t] := by
          unfold order; rw [hT]
        have hXt : Xs p k v (some e) t = (dfsTour p k t (some e)).1 := by
          simp [Xs, htw]
        have hNTc : NT.flatMap (Xs p k v (some e)) =
            NT.flatMap (fun u => (dfsTour p k u none).1 ++ [v]) := by
          apply flatMap_congr'
          intro u hu
          rw [hNT, List.mem_filter] at hu
          have : toward p u (some e) = false := by simpa using hu.2
          simp [Xs, this]
        rw [hord, List.flatMap_append, hNTc, List.flatMap_singleton, hXt]
        have hperm : (NT ++ [t]).Perm (cs p v) := hord ▸ order_perm p v (some e)
        have hNTm : ∀ u ∈ NT, p u = some v := by
          intro u hu; rw [hNT, List.mem_filter] at hu; exact (mem_cs p v u).1 hu.1
        obtain ⟨ih1, ih2⟩ := ih t e j' (by omega) (by omega) ht
        obtain ⟨rest, hrest⟩ := dfs_head p k t (some e)
        obtain ⟨hc1, hc2⟩ := closed_core hr k v NT hNTm (dfs_closed hr k)
        rw [← List.cons_append]
        constructor
        · rw [List.getLast?_append, ih1]; rfl
        · rw [wl_append _ v v _ hc1, hrest, wl_cons_cons, ← hrest, ← cst_of h]
          have hb := order_sum_le hr v _ hperm
          rw [List.map_append, List.sum_append] at hb
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hb
          have := cst_nonneg p t
          linarith
end RankedLen
end Len
lemma mem_sitePairs (x y : Fin n) : (x, y) ∈ sitePairs n := by
  simp [sitePairs]
structure RInv (F : MetricTree n) (s : Fin n) (V : Finset (Fin n)) (p : Parents n)
    (r : Fin n → ℕ) : Prop where
  sV : s ∈ V
  par : ∀ x y, p x = some y → x ∈ V ∧ y ∈ V ∧ r y < r x ∧ s(y, x) ∈ F.edges
  rk : ∀ x ∈ V, r x < V.card
  hasPar : ∀ x ∈ V, x ≠ s → ∃ y, p x = some y
lemma rootLoop_inv (F : MetricTree n) (s : Fin n) : ∀ k V p r, RInv F s V p r →
    ∃ V' r', RInv F s V' (rootLoop F k V p).1 r' ∧
      (n + 1 ≤ V.card + k → ∀ x y, x ∈ V' → y ∉ V' → s(x, y) ∉ F.edges) := by
  classical
  intro k
  induction k with
  | zero =>
    intro V p r h
    refine ⟨V, r, h, fun hc => ?_⟩
    have := Finset.card_le_univ V
    simp at this; omega
  | succ k ih =>
    intro V p r h
    simp only [rootLoop]
    split
    · rename_i heq
      refine ⟨V, r, h, fun _ x y hx hy hxy => ?_⟩
      rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at heq
      have := heq (x, y) (mem_sitePairs x y)
      simp [hx, hy, hxy] at this
    · rename_i u v heq
      have hmem := List.mem_of_head? heq
      rw [List.mem_filter] at hmem
      simp only [decide_eq_true_eq] at hmem
      obtain ⟨-, hu, hv, huv⟩ := hmem
      have hinv : RInv F s (insert v V) (Function.update p v (some u))
          (Function.update r v V.card) := by
        refine ⟨Finset.mem_insert_of_mem h.sV, ?_, ?_, ?_⟩
        · intro x y hxy
          by_cases hx : x = v
          · rw [hx, Function.update_self] at hxy
            have hy : y = u := (Option.some.inj hxy).symm
            rw [hx, hy]
            have hne : u ≠ v := fun e => hv (e ▸ hu)
            refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, ?_, huv⟩
            rw [Function.update_self, Function.update_of_ne hne]
            exact h.rk u hu
          · rw [Function.update_of_ne hx] at hxy
            obtain ⟨h1, h2, h3, h4⟩ := h.par x y hxy
            have hy : y ≠ v := fun e => hv (e ▸ h2)
            refine ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, ?_, h4⟩
            rw [Function.update_of_ne hx, Function.update_of_ne hy]; exact h3
        · intro x hx
          rw [Finset.card_insert_of_notMem hv]
          by_cases hxv : x = v
          · subst hxv; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hxv]
            have := h.rk x (by simpa [hxv] using hx); omega
        · intro x hx hxs
          by_cases hxv : x = v
          · subst hxv; exact ⟨u, by rw [Function.update_self]⟩
          · rw [Function.update_of_ne hxv]
            exact h.hasPar x (by simpa [hxv] using hx) hxs
      obtain ⟨V', r', h1, h2⟩ := ih _ _ _ hinv
      refine ⟨V', r', h1, fun hc => h2 ?_⟩
      rw [Finset.card_insert_of_notMem hv]; omega
lemma rootLoop_work (F : MetricTree n) : ∀ k V p, (rootLoop F k V p).2 ≤
    (k + 1) * (20 * (n + 1) ^ 2 * (F.edges.card + n + 1) + 4 * (n + 1) + 1) := by
  classical
  intro k
  induction k with
  | zero => intro V p; simp [rootLoop]
  | succ k ih =>
    intro V p
    simp only [rootLoop]
    split
    · dsimp only
      generalize 20 * (n + 1) ^ 2 * (F.edges.card + n + 1) = S
      nlinarith
    · rename_i u v heq
      have := ih (insert v V) (Function.update p v (some u))
      dsimp only
      generalize 20 * (n + 1) ^ 2 * (F.edges.card + n + 1) = S at *
      nlinarith
lemma walk_closed (F : MetricTree n) (V : Finset (Fin n))
    (hcl : ∀ x y, x ∈ V → y ∉ V → s(x, y) ∉ F.edges) :
    ∀ {a b : {x // x ∈ F.vertices}} (w : (completeGraph F.vertices).Walk a b),
      (∀ e ∈ w.edges, e ∈ localEdges F.vertices F.edges) → a.1 ∈ V → b.1 ∈ V := by
  intro a b w
  induction w with
  | nil v => intro _ h; exact h
  | cons e h q ih =>
    rename_i u v w
    intro hE ha
    have he : e ∈ localEdges F.vertices F.edges := hE e (by simp [CombOpt.SpanningTree.Graph.Walk.edges])
    have h' : e = s(u, v) := h
    subst h'
    have hmem : s(u.1, v.1) ∈ F.edges := by
      unfold localEdges at he
      simpa using he
    apply ih (fun e' he' => hE e' (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he']))
    by_contra hv
    exact hcl _ _ ha hv hmem
lemma tree_closed (F : MetricTree n) (hF : IsTree F) (V : Finset (Fin n)) (s : Fin n)
    (hs : s ∈ F.vertices) (hsV : s ∈ V)
    (hcl : ∀ x y, x ∈ V → y ∉ V → s(x, y) ∉ F.edges) : F.vertices ⊆ V := by
  intro y hy
  obtain ⟨w, hw⟩ := hF.2.2.1 ⟨s, hs⟩ ⟨y, hy⟩
  exact walk_closed F V hcl w hw hsV
lemma edgeLength_nonneg [MetricSpace (Fin n)] (e : Sym2 (Fin n)) : 0 ≤ edgeLength e := by
  induction e using Sym2.ind with
  | h a b => simp [edgeLength, dist_nonneg]
lemma sum_cst_le [MetricSpace (Fin n)] (F : MetricTree n) (p : Parents n) (r : Fin n → ℕ)
    (hr : Ranked p r) (hE : ∀ x y, p x = some y → s(y, x) ∈ F.edges) :
    ∑ u, cst p u ≤ treeWeight F := by
  classical
  let φ : Fin n → Sym2 (Fin n) := fun u => match p u with
    | none => s(u, u)
    | some w => s(w, u)
  have hφ : ∀ u, cst p u = edgeLength (φ u) := by
    intro u; simp only [φ, cst]; cases p u <;> simp [edgeLength]
  let U := Finset.univ.filter fun u => p u ≠ none
  have h1 : ∑ u, cst p u = ∑ u ∈ U, cst p u := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
    simp [cst, hu]
  have hinj : ∀ x ∈ U, ∀ y ∈ U, φ x = φ y → x = y := by
    intro x hx y hy hxy
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hy
    simp only [φ, ha, hb] at hxy
    rcases Sym2.eq_iff.1 hxy with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · subst h1; subst h2
      have := hr _ _ ha; have := hr _ _ hb; omega
  rw [h1, Finset.sum_congr rfl (fun u _ => hφ u), ← Finset.sum_image hinj]
  unfold treeWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨u, hu, rfl⟩ := he
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hu
    simp only [φ, ha]
    exact hE u a ha
  · intro e _ _; exact edgeLength_nonneg e
theorem traversal_spec [MetricSpace (Fin n)] (F : MetricTree n) (hF : IsTree F)
    (s e : Fin n) (hs : s ∈ F.vertices) (he : e ∈ F.vertices) :
    (openTraversal F s e).1.head? = some s ∧ (openTraversal F s e).1.getLast? = some e ∧
    (∀ x ∈ F.vertices, x ∈ (openTraversal F s e).1) ∧
    (∀ x ∈ (openTraversal F s e).1, x ∈ F.vertices) ∧
    walkLength (openTraversal F s e).1 ≤ 2 * treeWeight F := by
  classical
  have hinit : RInv F s {s} (fun _ => none) (fun _ => 0) :=
    ⟨Finset.mem_singleton_self s, fun x y h => by simp at h, fun x _ => by simp,
      fun x hx hxs => absurd (Finset.mem_singleton.1 hx) hxs⟩
  obtain ⟨V', r', hinv, hcl⟩ := rootLoop_inv F s n {s} (fun _ => none) (fun _ => 0) hinit
  have hcl' := hcl (by simp)
  have hT : (openTraversal F s e).1 =
      (dfsTour (rootLoop F n {s} (fun _ => none)).1 n s (some e)).1 := rfl
  rw [hT]
  set p := (rootLoop F n {s} (fun _ => none)).1 with hp
  have hr : Ranked p r' := fun u v h => (hinv.par v u h).2.2.1
  have hendpt : ∀ x y, s(y, x) ∈ F.edges → x ∈ F.vertices :=
    fun x y h => hF.2.1 _ h x (Sym2.mem_mk_right _ _)
  have hsub1 : F.vertices ⊆ V' := tree_closed F hF V' s hs hinv.sV hcl'
  have hsub2 : V' ⊆ F.vertices := by
    intro x hx
    by_cases hxs : x = s
    · rw [hxs]; exact hs
    · obtain ⟨y, hy⟩ := hinv.hasPar x hx hxs
      exact hendpt x y (hinv.par x y hy).2.2.2
  have hcardn : ∀ x ∈ V', r' x < n := by
    intro x hx
    have h1 := hinv.rk x hx
    have h2 := Finset.card_le_univ V'
    simp at h2; omega
  have chain : ∀ m, ∀ x ∈ V', r' x ≤ m → ∃ j ≤ r' x, iterP p j x = some s := by
    intro m
    induction m with
    | zero =>
      intro x hx hm
      by_cases hxs : x = s
      · exact ⟨0, by omega, by rw [hxs]; rfl⟩
      · obtain ⟨y, hy⟩ := hinv.hasPar x hx hxs
        have := (hinv.par x y hy).2.2.1; omega
    | succ m ih =>
      intro x hx hm
      by_cases hxs : x = s
      · exact ⟨0, by omega, by rw [hxs]; rfl⟩
      · obtain ⟨y, hy⟩ := hinv.hasPar x hx hxs
        obtain ⟨hxV, hyV, hlt, -⟩ := hinv.par x y hy
        obtain ⟨j, hj, hjy⟩ := ih y hyV (by omega)
        exact ⟨j + 1, by omega, by rw [iterP_succ', hy]; simpa using hjy⟩
  have chain' : ∀ x ∈ F.vertices, ∃ j < n, iterP p j x = some s := by
    intro x hx
    obtain ⟨j, hj, h⟩ := chain _ x (hsub1 hx) le_rfl
    exact ⟨j, lt_of_le_of_lt hj (hcardn x (hsub1 hx)), h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨rest, h⟩ := dfs_head p n s (some e); rw [h]; rfl
  · obtain ⟨j, hj, h⟩ := chain' e he
    exact (dfs_open hr n s e j hj.le hj.le h).1
  · intro x hx
    obtain ⟨j, hj, h⟩ := chain' x hx
    exact dfs_cover p n s _ x j hj.le h
  · apply dfs_mem p (· ∈ F.vertices) _ n s _ hs
    intro u w h _
    exact hendpt u w (hinv.par u w h).2.2.2
  · obtain ⟨j, hj, h⟩ := chain' e he
    have h1 := (dfs_open hr n s e j hj.le hj.le h).2
    have h2 : ∑ u ∈ Desc p s, cst p u ≤ ∑ u, cst p u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => cst_nonneg p u)
    have h3 := sum_cst_le F p r' hr (fun x y h => (hinv.par x y h).2.2.2)
    linarith
lemma card_Desc_le (p : Parents n) (v : Fin n) : (Desc p v).card ≤ n := by
  have := Finset.card_le_univ (Desc p v); simpa using this
section RankedWork
variable {p : Parents n} {r : Fin n → ℕ} (hr : Ranked p r)
include hr
lemma order_card_le (v : Fin n) (g : Option (Fin n)) :
    ((order p v g).map fun u => 1 + (Desc p u).card).sum ≤ (Desc p v).card := by
  rw [((order_perm p v g).map _).sum_eq]
  exact children_card_le hr v (cs p v) (cs_nodup p v) (fun w hw => (mem_cs p v w).1 hw)
lemma dfs_len : ∀ k (v : Fin n) g, (dfsTour p k v g).1.length ≤ 2 * (Desc p v).card + 1 := by
  intro k
  induction k with
  | zero => intro v g; simp [dfs_zero]
  | succ k ih =>
    intro v g
    rw [dfs_succ_fst, List.length_cons, List.length_flatMap]
    have h1 : ((order p v g).map fun u => (Xs p k v g u).length).sum ≤
        ((order p v g).map fun u => 2 * (1 + (Desc p u).card)).sum := by
      apply List.sum_le_sum
      intro u _
      unfold Xs
      rw [List.length_append]
      cases ht : toward p u g
      · have := ih u none; simp; omega
      · have := ih u g; simp; omega
    rw [List.sum_map_mul_left] at h1
    have h2 := order_card_le hr v g
    omega
lemma dfs_work : ∀ k (v : Fin n) g, (dfsTour p k v g).2 ≤
    20 * (n + 1) ^ 2 + (Desc p v).card * (30 * (n + 1) ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro v g
    simp only [dfs_zero]
    have h := Nat.one_le_pow 2 (n + 1) (by omega)
    calc 1 ≤ 20 * (n + 1) ^ 2 := by omega
      _ ≤ _ := Nat.le_add_right _ _
  | succ k ih =>
    intro v g
    refine le_trans (dfs_succ_snd p k v g) ?_
    have hlen := dfs_len hr (k + 1) v g
    rw [dfs_succ_fst, List.length_cons] at hlen
    have hD := card_Desc_le p v
    have h1 : ((order p v g).map fun u =>
        ((dfsTour p k u (if toward p u g then g else none)).2 +
          2 * (dfsTour p k u (if toward p u g then g else none)).1.length + 4 * (n + 1)) +
        (1 + ((order p v g).flatMap (Xs p k v g)).length)).sum ≤
        ((order p v g).map fun u => (30 * (n + 1) ^ 2) * (1 + (Desc p u).card)).sum := by
      apply List.sum_le_sum
      intro u _
      have hw := ih u (if toward p u g then g else none)
      have hl := dfs_len hr k u (if toward p u g then g else none)
      have hDu := card_Desc_le p u
      have : 4 * (Desc p u).card + 2 + 4 * (n + 1) + (2 * (Desc p v).card + 1) ≤ 10 * (n + 1) ^ 2 := by
        nlinarith
      nlinarith
    rw [List.sum_map_mul_left] at h1
    have h2 := order_card_le hr v g
    have h3 : 30 * (n + 1) ^ 2 * ((order p v g).map fun u => 1 + (Desc p u).card).sum ≤
        (Desc p v).card * (30 * (n + 1) ^ 2) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ h2
    exact Nat.add_le_add_left (le_trans h1 h3) _
end RankedWork
lemma edges_card_le (F : MetricTree n) : F.edges.card ≤ (n + 1) ^ 2 := by
  classical
  have h1 : F.edges.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
  have h2 : Fintype.card (Sym2 (Fin n)) ≤ Fintype.card (Fin n × Fin n) :=
    Fintype.card_le_of_surjective _ Sym2.mk_surjective
  simp only [Fintype.card_prod, Fintype.card_fin] at h2
  nlinarith
theorem traversal_work (F : MetricTree n) (s e : Fin n) :
    (openTraversal F s e).2 ≤ 1000 * (n + 1) ^ 6 := by
  classical
  have hinit : RInv F s {s} (fun _ => none) (fun _ => 0) :=
    ⟨Finset.mem_singleton_self s, fun x y h => by simp at h, fun x _ => by simp,
      fun x hx hxs => absurd (Finset.mem_singleton.1 hx) hxs⟩
  obtain ⟨V', r', hinv, -⟩ := rootLoop_inv F s n {s} (fun _ => none) (fun _ => 0) hinit
  have hr : Ranked (rootLoop F n {s} (fun _ => none)).1 r' := fun u v h => (hinv.par v u h).2.2.1
  have hT : (openTraversal F s e).2 = (rootLoop F n {s} (fun _ => none)).2 +
      (dfsTour (rootLoop F n {s} (fun _ => none)).1 n s (some e)).2 + 2 * (n + 1) := rfl
  rw [hT]
  have h1 := rootLoop_work F n {s} (fun _ => none)
  have h2 := dfs_work hr n s (some e)
  have h3 := card_Desc_le (rootLoop F n {s} (fun _ => none)).1 s
  have hE := edges_card_le F
  set N := n + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have h1' : (rootLoop F n {s} (fun _ => none)).2 ≤ 20 * N ^ 5 + 20 * N ^ 4 + 4 * N ^ 2 + N := by
    refine le_trans h1 ?_
    have : 20 * N ^ 2 * (F.edges.card + n + 1) ≤ 20 * N ^ 2 * (N ^ 2 + N) := by
      apply Nat.mul_le_mul_left; omega
    calc (n + 1) * (20 * N ^ 2 * (F.edges.card + n + 1) + 4 * N + 1)
        ≤ N * (20 * N ^ 2 * (N ^ 2 + N) + 4 * N + 1) := by
          rw [← hN]; apply Nat.mul_le_mul_left; omega
      _ = 20 * N ^ 5 + 20 * N ^ 4 + 4 * N ^ 2 + N := by ring
  have h2' : (dfsTour (rootLoop F n {s} (fun _ => none)).1 n s (some e)).2 ≤ 20 * N ^ 2 + 30 * N ^ 3 := by
    refine le_trans h2 ?_
    have : (Desc (rootLoop F n {s} fun _ => none).1 s).card * (30 * N ^ 2) ≤ N * (30 * N ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ 20 * N ^ 2 + N * (30 * N ^ 2) := by omega
      _ = 20 * N ^ 2 + 30 * N ^ 3 := by ring
  have p1 : N ≤ N ^ 6 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by norm_num)
  have p2 : N ^ 2 ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by norm_num)
  have p3 : N ^ 3 ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by norm_num)
  have p4 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by norm_num)
  have p5 : N ^ 5 ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by norm_num)
  omega
end BatchMaxService.Metric.TravT
open BatchMaxService.Metric
theorem solution {n : ℕ} (F : MetricTree n) (s e : Fin n) :
    (openTraversal F s e).2 ≤ 1000 * (n + 1) ^ 6 :=
  BatchMaxService.Metric.TravT.traversal_work F s e
