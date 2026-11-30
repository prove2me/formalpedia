-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:18:09.763214+00:00
-- url     : https://prove2.me/submissions/e0163a63-23fa-44b5-8a61-baa6625ba64d

import Mathlib
import Definitions.hex_9f.hex_e5.Def_ExactDynamicSSSP_ExpectedUpdate_Algorithm
import Theorems.hex_43.hex_45.Thm_ExactDynamicSSSP_ExpectedUpdate_reachable_inv
import Theorems.hex_47.hex_e8.Thm_ExactDynamicSSSP_ExpectedUpdate_update_engine

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.QL

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem anc_succ' (par : Fin n → Option (Fin n)) (x : Fin n) (k : ℕ) :
    anc par x (k + 1) = (par x).bind (fun y => anc par y k) := by
  induction k with
  | zero => simp [anc]
  | succ k ih =>
    show (anc par x (k + 1)).bind par = _
    rw [ih]
    cases par x with
    | none => rfl
    | some y => rfl

theorem anc_add (par : Fin n → Option (Fin n)) (x : Fin n) (i m : ℕ) :
    anc par x (i + m) = (anc par x i).bind (fun z => anc par z m) := by
  induction m with
  | zero => cases h : anc par x i <;> simp [anc, h]
  | succ m ih =>
    show (anc par x (i + m)).bind par = _
    rw [ih]
    cases h : anc par x i with
    | none => rfl
    | some z => rfl

theorem anc_none_of_source {s : Fin n} {par : Fin n → Option (Fin n)} (hs : par s = none)
    (k : ℕ) : anc par s (k + 1) = none := by
  rw [anc_succ', hs]; rfl

/-- walkWeight of a snoc. -/
theorem walkWeight_snoc (G : WDigraph n) :
    ∀ (l : List (Fin n)) (y x : Fin n),
      G.walkWeight (l ++ [y, x]) = G.walkWeight (l ++ [y]) + G.ewt y x
  | [], y, x => by simp [WDigraph.walkWeight]
  | [a], y, x => by simp [WDigraph.walkWeight]
  | a :: b :: l, y, x => by
    have := walkWeight_snoc G (b :: l) y x
    simp only [List.cons_append] at this ⊢
    rw [WDigraph.walkWeight, WDigraph.walkWeight, this, add_assoc]

/-- The ancestor list `[anc 0, …, anc D]` (all defined). -/
noncomputable def ancList (par : Fin n → Option (Fin n)) (x : Fin n) : ℕ → List (Fin n)
  | 0 => [x]
  | k + 1 => match par x with
    | none => [x]
    | some y => x :: ancList par y k

/-- Structure of the chain of a vertex whose ancestors reach `s` in exactly `D` steps. -/
theorem chain_facts (G : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n))
    (hT : IsSPT G s par) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (∀ fuel, D ≤ fuel → parentChain par s fuel x = ancList par x D) ∧
      G.IsWalkFrom s x (ancList par x D).reverse ∧
      G.walkWeight (ancList par x D).reverse = G.dist s x ∧
      G.dist s x ≠ ⊤ := by
  intro D
  induction D with
  | zero =>
    intro x hx _
    simp [anc] at hx
    subst hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro fuel _
      cases fuel with
      | zero => simp [parentChain, ancList]
      | succ f => simp [parentChain, ancList]
    · simp [ancList, WDigraph.IsWalkFrom, WDigraph.IsWalk]
    · simp only [ancList, List.reverse_singleton, WDigraph.walkWeight]
      symm
      apply le_antisymm _ (zero_le)
      unfold WDigraph.dist
      exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
    · intro h
      have : G.dist x x ≤ 0 := by
        unfold WDigraph.dist
        exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
      rw [h] at this; exact absurd this (by simp)
  | succ D ih =>
    intro x hx hmin
    have hxs : x ≠ s := by
      intro h; exact hmin 0 (Nat.succ_pos _) (by simp [anc, h])
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hx' : anc par y D = some s := hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨h1, h2, h3, h4⟩ := ih y hx' hmin'
      obtain ⟨w, hw, hd⟩ := hT.tight x y hp
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      -- the list for y ends in y? its reverse starts at s and ends at y
      have hylast : (ancList par y D).reverse.getLast? = some y := h2.2.2
      have hne : (ancList par y D).reverse ≠ [] := h2.1.1
      obtain ⟨L, hL⟩ : ∃ L, (ancList par y D).reverse = L ++ [y] := by
        refine ⟨(ancList par y D).reverse.dropLast, ?_⟩
        have := List.dropLast_append_getLast hne
        rw [List.getLast?_eq_some_getLast hne] at hylast
        have hy : (ancList par y D).reverse.getLast hne = y := Option.some.inj hylast
        rw [hy] at this
        exact this.symm
      have hrev : (ancList par x (D + 1)).reverse = L ++ [y, x] := by
        rw [hl, List.reverse_cons, hL]; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro fuel hf
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        simp only [parentChain, hxs, if_false, hp]
        rw [h1 f (by omega), hl]
      · rw [hrev]
        refine ⟨⟨by simp, ?_⟩, ?_, by simp⟩
        · have hc := h2.1.2
          rw [hL] at hc
          have : (L ++ [y, x]) = (L ++ [y]) ++ [x] := by simp
          rw [this, List.isChain_append]
          refine ⟨hc, by simp, ?_⟩
          intro a ha b hb
          simp at hb ha; subst hb; subst ha
          show (G.wt y x).isSome
          rw [hw]; rfl
        · have := h2.2.1
          rw [hL] at this
          rw [show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, List.head?_append, this]; rfl
      · rw [hrev, walkWeight_snoc, ← hL, h3, hd]
        simp [WDigraph.ewt, hw]
      · rw [hd]; exact ENNReal.add_ne_top.2 ⟨h4, ENNReal.coe_ne_top⟩

/-- Ancestors before the first visit of `s` are distinct. -/
theorem ancList_nodup (s : Fin n) (par : Fin n → Option (Fin n)) (hs : par s = none) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (ancList par x D).Nodup ∧ ∀ k ≤ D, ∃ z, anc par x k = some z ∧ z ∈ ancList par x D := by
  intro D
  induction D with
  | zero =>
    intro x _ _
    refine ⟨by simp [ancList], ?_⟩
    intro k hk; obtain rfl : k = 0 := by omega
    exact ⟨x, by simp [anc], by simp [ancList]⟩
  | succ D ih =>
    intro x hx hmin
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨hnd, hmem⟩ := ih y hx hmin'
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      refine ⟨?_, ?_⟩
      · rw [hl]
        refine List.nodup_cons.2 ⟨?_, hnd⟩
        -- if x = anc y k for some k ≤ D then the chain from x cycles and never reaches s in time
        intro hxm
        have : ∃ k ≤ D, anc par y k = some x := by
          clear hmem
          -- elements of ancList are ancestors
          have key : ∀ (D : ℕ) (z w : Fin n), w ∈ ancList par z D → ∃ k ≤ D, anc par z k = some w := by
            intro D
            induction D with
            | zero => intro z w hw; simp [ancList] at hw; exact ⟨0, le_refl _, by simp [anc, hw]⟩
            | succ D ih2 =>
              intro z w hw
              cases hz : par z with
              | none => simp [ancList, hz] at hw; exact ⟨0, by omega, by simp [anc, hw]⟩
              | some z' =>
                simp only [ancList, hz, List.mem_cons] at hw
                rcases hw with hw | hw
                · exact ⟨0, by omega, by simp [anc, hw]⟩
                · obtain ⟨k, hk, hk'⟩ := ih2 z' w hw
                  exact ⟨k + 1, by omega, by rw [anc_succ', hz]; exact hk'⟩
          exact key D y x hxm
        obtain ⟨k, hk, hkx⟩ := this
        -- anc x (k+1) = some x, so anc x (D+1) = anc x (D+1 - (k+1)) ... contradiction with minimality
        have hper : anc par x (k + 1) = some x := by rw [anc_succ', hp]; exact hkx
        have hsD : anc par x (D + 1) = some s := by rw [anc_succ', hp]; exact hx
        have : anc par x (D + 1 - (k + 1)) = some s := by
          have e : D + 1 = (k + 1) + (D + 1 - (k + 1)) := by omega
          rw [e, anc_add, hper] at hsD
          simpa using hsD
        exact hmin _ (by omega) this
      · intro k hk
        cases k with
        | zero => exact ⟨x, by simp [anc], by rw [hl]; simp⟩
        | succ k =>
          obtain ⟨z, hz, hzm⟩ := hmem k (by omega)
          exact ⟨z, by rw [anc_succ', hp]; exact hz, by rw [hl]; exact List.mem_cons_of_mem _ hzm⟩

end ExactDynamicSSSP.ExpectedUpdate.QL

namespace ExactDynamicSSSP.ExpectedUpdate.QL
open ExactDynamicSSSP.ExpectedUpdate
variable {n : ℕ}

theorem ancList_length (par : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (ancList par x D).length = D + 1 := by
  intro D
  induction D with
  | zero => intro x _; simp [ancList]
  | succ D ih =>
    intro x hx
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      simp [ancList, hp, ih y hx]

/-- The reported path of a reachable vertex. -/
theorem report_facts (G : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n))
    (hT : IsSPT G s par) (v : Fin n) (hv : G.dist s v ≠ ⊤) :
    G.IsWalkFrom s v (parentChain par s n v).reverse ∧ (parentChain par s n v).reverse.Nodup ∧
      G.walkWeight (parentChain par s n v).reverse = G.dist s v := by
  classical
  have hex : ∃ k, anc par v k = some s := hT.reaches_src v hv
  set D := Nat.find hex with hD
  have hDs : anc par v D = some s := Nat.find_spec hex
  have hmin : ∀ k < D, anc par v k ≠ some s := fun k hk => Nat.find_min hex hk
  obtain ⟨hnd, -⟩ := ancList_nodup s par hT.src_none D v hDs hmin
  have hlen := ancList_length par s D v hDs
  have hDn : D ≤ n := by
    have := hnd.length_le_card
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨h1, h2, h3, -⟩ := chain_facts G s par hT D v hDs hmin
  rw [h1 n hDn]
  exact ⟨h2, List.nodup_reverse.2 hnd, h3⟩

end ExactDynamicSSSP.ExpectedUpdate.QL


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GL

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem runUpdates_append (ds : DS n) :
    ∀ (us : List (Update n)) (u : Update n),
      runUpdates ds (us ++ [u]) = (applyUpdate (runUpdates ds us) u).ds
  | [], u => rfl
  | v :: us, u => by
    show runUpdates (applyUpdate ds v).ds (us ++ [u]) = _
    rw [runUpdates_append _ us u]; rfl

theorem reachable_step {G : WDigraph n} {s : Fin n} {ds : DS n} (h : IsReachableState G s ds)
    (upd : Update n) :
    IsReachableState (applyUpdate ds upd).ds.graph s (applyUpdate ds upd).ds := by
  obtain ⟨G₀, us, rfl, -⟩ := h
  exact ⟨G₀, us ++ [upd], by rw [runUpdates_append], rfl⟩

/-- Walks of a graph whose arcs only got heavier or disappeared are walks of the old graph, with
no larger old weight. -/
theorem walk_mono {G G' : WDigraph n}
    (hle : ∀ x y w', G'.wt x y = some w' → ∃ w, G.wt x y = some w ∧ w ≤ w') :
    ∀ l : List (Fin n), G'.IsWalk l → G.IsWalk l ∧ G.walkWeight l ≤ G'.walkWeight l := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h.1
  | cons a l ih =>
    intro h
    cases l with
    | nil => exact ⟨⟨by simp, by simp⟩, by simp [WDigraph.walkWeight]⟩
    | cons b l =>
      have hab : G'.Adj a b := (List.isChain_cons_cons.1 h.2).1
      have hrest : G'.IsWalk (b :: l) := ⟨by simp, (List.isChain_cons_cons.1 h.2).2⟩
      obtain ⟨h1, h2⟩ := ih hrest
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 hab
      obtain ⟨w, hw, hww⟩ := hle a b w' hw'
      refine ⟨⟨by simp, List.isChain_cons_cons.2 ⟨by show (G.wt a b).isSome; rw [hw]; rfl, h1.2⟩⟩, ?_⟩
      rw [WDigraph.walkWeight, WDigraph.walkWeight]
      refine add_le_add ?_ h2
      simp only [WDigraph.ewt, hw, hw']
      exact_mod_cast hww

theorem dist_mono {G G' : WDigraph n}
    (hle : ∀ x y w', G'.wt x y = some w' → ∃ w, G.wt x y = some w ∧ w ≤ w') (a b : Fin n) :
    G.dist a b ≤ G'.dist a b := by
  unfold WDigraph.dist
  refine le_iInf₂ fun l hl => ?_
  obtain ⟨h1, h2⟩ := walk_mono hle l hl.1
  exact iInf₂_le_of_le l ⟨h1, hl.2⟩ h2

theorem walkWeight_snoc (G : WDigraph n) :
    ∀ (l : List (Fin n)) (y x : Fin n),
      G.walkWeight (l ++ [y, x]) = G.walkWeight (l ++ [y]) + G.ewt y x
  | [], y, x => by simp [WDigraph.walkWeight]
  | [a], y, x => by simp [WDigraph.walkWeight]
  | a :: b :: l, y, x => by
    have := walkWeight_snoc G (b :: l) y x
    simp only [List.cons_append] at this ⊢
    rw [WDigraph.walkWeight, WDigraph.walkWeight, this, add_assoc]

/-- Triangle inequality along an arc. -/
theorem dist_le_arc (G : WDigraph n) (a y x : Fin n) (w : ℝ≥0) (hw : G.wt y x = some w) :
    G.dist a x ≤ G.dist a y + w := by
  unfold WDigraph.dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun l => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hl => ?_
  have hne : l ≠ [] := hl.1.1
  obtain ⟨L, hL⟩ : ∃ L, l = L ++ [y] := by
    refine ⟨l.dropLast, ?_⟩
    have h1 := List.dropLast_append_getLast hne
    have h2 := hl.2.2
    rw [List.getLast?_eq_some_getLast hne] at h2
    have h3 : l.getLast hne = y := Option.some.inj h2
    rw [h3] at h1; exact h1.symm
  refine iInf₂_le_of_le (L ++ [y, x]) ?_ ?_
  · refine ⟨⟨by simp, ?_⟩, ?_, by simp⟩
    · have hc := hl.1.2
      rw [hL] at hc
      rw [show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, List.isChain_append]
      refine ⟨hc, by simp, ?_⟩
      intro c hc' d hd
      simp at hc' hd; subst hc'; subst hd
      show (G.wt y x).isSome; rw [hw]; rfl
    · have := hl.2.1
      rw [hL] at this
      rw [show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, List.head?_append, this]; rfl
  · rw [walkWeight_snoc, ← hL]
    simp [WDigraph.ewt, hw]

end ExactDynamicSSSP.ExpectedUpdate.GL


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L47

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.QL ExactDynamicSSSP.ExpectedUpdate.GL

variable {n : ℕ}

theorem anc_none_after {s : Fin n} {par : Fin n → Option (Fin n)} (hs : par s = none)
    {z : Fin n} {D : ℕ} (hD : anc par z D = some s) (m : ℕ) (hm : D < m) : anc par z m = none := by
  obtain ⟨k, rfl⟩ : ∃ k, m = D + (k + 1) := ⟨m - D - 1, by omega⟩
  rw [anc_add, hD]; exact anc_none_of_source hs k

/-- Periodic chains never reach the source. -/
theorem no_repeat {s : Fin n} {par : Fin n → Option (Fin n)} (hs : par s = none)
    {z : Fin n} {D : ℕ} (hD : anc par z D = some s) {i j : ℕ} {w : Fin n} (hij : i < j)
    (hi : anc par z i = some w) (hj : anc par z j = some w) : False := by
  have hper : ∀ m, anc par z (i + m * (j - i)) = some w := by
    intro m
    induction m with
    | zero => simpa using hi
    | succ m ih =>
      have e : i + (m + 1) * (j - i) = (i + m * (j - i)) + (j - i) := by ring
      rw [e, anc_add, ih]
      have : anc par z (i + (j - i)) = some w := by rw [show i + (j - i) = j by omega]; exact hj
      rw [anc_add, hi] at this; exact this
  have h1 := hper (D + 1)
  have hji : 1 ≤ j - i := by omega
  have : D < i + (D + 1) * (j - i) := by nlinarith
  rw [anc_none_after hs hD _ this] at h1
  exact absurd h1 (by simp)

/-- Lemma 4.7, second part, for an SPT `par` of `G` and a graph `G'` that agrees with `G` on all
arcs except possibly `u → v`, and whose distances are not smaller. -/
theorem retains (G G' : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n)) (hT : IsSPT G s par)
    (u v : Fin n) (hsame : ∀ x y, ¬ (x = u ∧ y = v) → G'.wt x y = G.wt x y)
    (hge : ∀ x, G.dist s x ≤ G'.dist s x)
    (y : Fin n) (hy : y ∈ subtree s par v) (hyd : G'.dist s y = G.dist s y)
    (z : Fin n) (hz : z ∈ subtree s par y) : G'.dist s z = G.dist s z := by
  classical
  -- y's chain meets v; z's chain meets y
  unfold subtree at hy hz
  split_ifs at hy hz with h1 h2
  all_goals simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hz
  -- v reaches s
  have hvs : ∃ D, anc par v D = some s := by
    rcases h1 with h1 | h1
    · exact ⟨0, by simp [anc, h1]⟩
    · have hv : G.dist s v ≠ ⊤ := by
        intro h; have := (hT.none_iff v).2 (Or.inr h)
        rw [this] at h1; exact absurd h1 (by simp)
      exact hT.reaches_src v hv
  obtain ⟨Dv, hDv⟩ := hvs
  have hzD : anc par z (k + j + Dv) = some s := by
    rw [anc_add, anc_add, hk]; simp only [Option.bind_some]; rw [hj]; simpa using hDv
  -- no ancestor of z strictly below y equals v
  have hnov : ∀ i < k, anc par z i ≠ some v := by
    intro i hi hiv
    have : anc par z (k + j) = some v := by rw [anc_add, hk]; simpa using hj
    exact no_repeat hT.src_none hzD (by omega : i < k + j) hiv this
  -- induction along the chain
  have key : ∀ (k : ℕ) (z : Fin n), anc par z k = some y → (∀ i < k, anc par z i ≠ some v) →
      ∃ c : ℝ≥0∞, G.dist s z = G.dist s y + c ∧ G'.dist s z ≤ G'.dist s y + c := by
    intro k
    induction k with
    | zero =>
      intro z hz _
      simp [anc] at hz; subst hz
      exact ⟨0, by simp, by simp⟩
    | succ k ih =>
      intro z hz hnv
      rw [anc_succ'] at hz
      cases hp : par z with
      | none => rw [hp] at hz; exact absurd hz (by simp)
      | some z' =>
        rw [hp] at hz
        have hnv' : ∀ i < k, anc par z' i ≠ some v := by
          intro i hi h
          apply hnv (i + 1) (by omega)
          rw [anc_succ', hp]; exact h
        obtain ⟨c, hc1, hc2⟩ := ih z' hz hnv'
        obtain ⟨w, hw, hd⟩ := hT.tight z z' hp
        have hzv : z ≠ v := fun h => hnv 0 (by omega) (by simp [anc, h])
        have hw' : G'.wt z' z = some w := by rw [hsame z' z (fun h => hzv h.2)]; exact hw
        refine ⟨c + w, by rw [hd, hc1, add_assoc], ?_⟩
        calc G'.dist s z ≤ G'.dist s z' + w := dist_le_arc G' s z' z w hw'
          _ ≤ G'.dist s y + c + w := by gcongr
          _ = G'.dist s y + (c + w) := by rw [add_assoc]
  obtain ⟨c, hc1, hc2⟩ := key k z hk hnov
  refine le_antisymm ?_ (hge z)
  rw [hc1, ← hyd]; exact hc2

end ExactDynamicSSSP.ExpectedUpdate.L47


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L47

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.GL

theorem inc_mono {n : ℕ} (G : WDigraph n) (upd : Update n) (hinc : upd.IsIncreasing G) :
    ∀ x y w', (upd.applyTo G).wt x y = some w' → ∃ w, G.wt x y = some w ∧ w ≤ w' := by
  intro x y w' h
  cases upd with
  | insert u v w => exact absurd hinc id
  | delete u v =>
    simp only [Update.applyTo, WDigraph.setArc] at h
    split_ifs at h with hc
    exact ⟨w', h, le_rfl⟩
  | reweight u v w =>
    obtain ⟨w₀, hw₀, hlt⟩ := hinc
    simp only [Update.applyTo, WDigraph.setArc] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl, -⟩ := hc
      cases h
      exact ⟨w₀, hw₀, hlt.le⟩
    · exact ⟨w', h, le_rfl⟩

theorem inc_same {n : ℕ} (G : WDigraph n) (upd : Update n) :
    ∀ x y, ¬ (x = upd.arc.1 ∧ y = upd.arc.2) → (upd.applyTo G).wt x y = G.wt x y := by
  intro x y hxy
  cases upd with
  | insert u v w =>
    simp only [Update.applyTo, WDigraph.setArc, Update.arc] at hxy ⊢
    rw [if_neg (fun h => hxy ⟨h.1, h.2.1⟩)]
  | delete u v =>
    simp only [Update.applyTo, WDigraph.setArc, Update.arc] at hxy ⊢
    rw [if_neg (fun h => hxy ⟨h.1, h.2.1⟩)]
  | reweight u v w =>
    simp only [Update.applyTo, WDigraph.setArc, Update.arc] at hxy ⊢
    rw [if_neg (fun h => hxy ⟨h.1, h.2.1⟩)]

end ExactDynamicSSSP.ExpectedUpdate.L47

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.GL ExactDynamicSSSP.ExpectedUpdate.L47 in
theorem solution {n : ℕ} (G : WDigraph n) (s : Fin n) (ds : DS n)
    (hds : IsReachableState G s ds) (upd : Update n) (hinc : upd.IsIncreasing G) :
    (∀ x, (applyUpdate ds upd).ds.d x = (upd.applyTo G).dist s x) ∧
    (∀ y ∈ subtree s ds.par upd.arc.2, (upd.applyTo G).dist s y = G.dist s y →
      ∀ z ∈ subtree s ds.par y, (upd.applyTo G).dist s z = G.dist s z) := by
  obtain ⟨K, -, he⟩ := update_engine
  have hbr : (∃ u v, upd = .delete u v ∧ (G.wt u v).isSome) ∨
      (∃ u v w w0, upd = .reweight u v w ∧ G.wt u v = some w0 ∧ w0 < w) := by
    cases upd with
    | insert u v w => exact absurd hinc id
    | delete u v => exact Or.inl ⟨u, v, rfl, hinc⟩
    | reweight u v w =>
      obtain ⟨w₀, h1, h2⟩ := hinc
      exact Or.inr ⟨u, v, w, w₀, rfl, h1, h2⟩
  have hg := ((he n G s ds hds upd).2.2 hbr).1
  obtain ⟨-, hd', -, -⟩ := reachable_inv _ s _ (reachable_step hds upd)
  obtain ⟨-, -, hT, -⟩ := reachable_inv G s ds hds
  refine ⟨fun x => by rw [hd' x, hg], ?_⟩
  intro y hy hyd z hz
  exact retains G (upd.applyTo G) s ds.par hT upd.arc.1 upd.arc.2 (inc_same G upd)
    (fun x => dist_mono (inc_mono G upd hinc) s x) y hy hyd z hz
