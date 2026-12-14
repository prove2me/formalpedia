-- Prove2me | solution 1 for ProjSchedTW.OrderPolyhedra.break_up_characterizations
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:50:48.340028+00:00
-- url     : https://prove2.me/submissions/993619c0-61a0-4ed3-8ed8-82ab92d74378

import Mathlib
import Definitions.hex_15.hex_15.Def_ProjSchedTW_OrderPolyhedra_Project
import Definitions.hex_ba.hex_03.Def_ProjSchedTW_OrderPolyhedra_Resources
import Definitions.hex_fe.hex_11.Def_ProjSchedTW_OrderPolyhedra_Orders
set_option autoImplicit false
namespace ProjSchedTW.OrderPolyhedra

namespace TFC

variable {n : ℕ}

lemma wl_le_pot (N : Network n) (S : Fin (n+2) → ℝ)
    (h : ∀ a b, (a,b) ∈ N.arcs → (N.wt a b : ℝ) ≤ S b - S a) :
    ∀ (l : List (Fin (n+2))) (a b : Fin (n+2)), l.head? = some a → l.getLast? = some b →
      l.IsChain (fun a b => (a,b) ∈ N.arcs) → (N.walkLength l : ℝ) ≤ S b - S a := by
  intro l
  induction l with
  | nil => intro a b ha; simp at ha
  | cons x t ih =>
    intro a b ha hb hc
    simp at ha; subst ha
    cases t with
    | nil => simp at hb; subst hb; simp [Network.walkLength]
    | cons y t' =>
      rw [List.isChain_cons_cons] at hc
      have h1 := ih y b (by simp) (by simpa using hb) hc.2
      have h2 := h x y hc.1
      simp only [Network.walkLength]
      push_cast
      linarith

lemma wl_snoc (N : Network n) (i j : Fin (n+2)) :
    ∀ l' : List (Fin (n+2)), N.walkLength (l' ++ [i, j]) = N.walkLength (l' ++ [i]) + N.wt i j := by
  intro l'
  induction l' with
  | nil => simp [Network.walkLength]
  | cons x m ih =>
    cases m with
    | nil => simp [Network.walkLength]
    | cons y m' =>
      simp only [List.cons_append, Network.walkLength] at ih ⊢
      rw [ih]; ring

lemma wl_split (N : Network n) (y : Fin (n+2)) (v : List (Fin (n+2))) :
    ∀ (u : List (Fin (n+2))) (x : Fin (n+2)),
      N.walkLength (x :: (u ++ y :: v)) = N.walkLength (x :: (u ++ [y])) + N.walkLength (y :: v) := by
  intro u
  induction u with
  | nil => intro x; simp [Network.walkLength]
  | cons z u ih =>
    intro x
    simp only [List.cons_append, Network.walkLength] at ih ⊢
    rw [ih]; ring

lemma wl_mono (N1 N2 : Network n) (A : Set (Fin (n+2) × Fin (n+2)))
    (h : ∀ a b, (a,b) ∈ A → N1.wt a b ≤ N2.wt a b) :
    ∀ l : List (Fin (n+2)), l.IsChain (fun a b => (a,b) ∈ A) →
      N1.walkLength l ≤ N2.walkLength l := by
  intro l
  induction l with
  | nil => intro _; simp [Network.walkLength]
  | cons x t ih =>
    intro hc
    cases t with
    | nil => simp [Network.walkLength]
    | cons y t' =>
      rw [List.isChain_cons_cons] at hc
      have := ih hc.2
      have := h x y hc.1
      simp only [Network.walkLength]
      omega

lemma reduce (N : Network n) (hN : ¬ N.HasPositiveCycle) :
    ∀ (l : List (Fin (n+2))) (a b : Fin (n+2)), N.IsPath a b l →
      ∃ l', l'.Nodup ∧ N.IsPath a b l' ∧ N.walkLength l ≤ N.walkLength l' := by
  intro l
  induction l with
  | nil => intro a b h; simp [Network.IsPath] at h
  | cons x t ih =>
    intro x' b ⟨h1, h2, h3⟩
    simp at h1; subst h1
    cases t with
    | nil =>
      simp at h2; subst h2
      exact ⟨[x], by simp, ⟨by simp, by simp, by simp⟩, le_refl _⟩
    | cons y t' =>
      rw [List.isChain_cons_cons] at h3
      obtain ⟨l'', hnd, ⟨hh, hl, hc⟩, hle⟩ := ih y b ⟨by simp, by simpa using h2, h3.2⟩
      obtain ⟨r, rfl⟩ : ∃ r, l'' = y :: r := by
        cases l'' with
        | nil => simp at hh
        | cons z r => simp at hh; subst hh; exact ⟨r, rfl⟩
      have hc' : (x :: y :: r).IsChain (fun x b => (x,b) ∈ N.arcs) := by
        rw [List.isChain_cons_cons]; exact ⟨h3.1, hc⟩
      by_cases hx : x ∈ y :: r
      · obtain ⟨u, v, huv⟩ := List.append_of_mem hx
        rw [huv] at hnd hl hc'
        have hc'' : ((x :: u) ++ (x :: v)).IsChain (fun a b => (a,b) ∈ N.arcs) := hc'
        refine ⟨x :: v, ?_, ⟨by simp, ?_, ?_⟩, ?_⟩
        · exact (List.nodup_append.1 hnd).2.1
        · rw [List.getLast?_append] at hl
          simpa [List.getLast?_cons] using hl
        · exact (List.isChain_append.1 hc'').2.1
        · have hc2 : N.walkLength (x :: (u ++ [x])) ≤ 0 := by
            by_contra hpos
            apply hN
            refine ⟨x, x :: (u ++ [x]), by simp, ⟨by simp, by rw [← List.cons_append, List.getLast?_append]; simp, ?_⟩, by omega⟩
            have hc3 : ((x :: u) ++ [x]).IsChain (fun a b => (a,b) ∈ N.arcs) := by
              obtain ⟨hA, hB, hC⟩ := List.isChain_append.1 hc''
              refine List.isChain_append.2 ⟨hA, List.isChain_singleton x, ?_⟩
              intro p hp q hq
              simp at hq; subst hq
              exact hC p hp _ (by simp)
            simpa using hc3
          have hs := wl_split N x v u x
          simp only [Network.walkLength] at hs ⊢
          rw [huv] at hle
          have e1 : N.walkLength (x :: (u ++ x :: v)) = N.wt x y + N.walkLength (u ++ x :: v) := by
            rw [← huv]; rfl
          omega
      · refine ⟨x :: y :: r, ?_, ⟨by simp, ?_, hc'⟩, ?_⟩
        · exact List.nodup_cons.2 ⟨hx, hnd⟩
        · simpa [List.getLast?_cons] using hl
        · simp only [Network.walkLength] at hle ⊢
          omega

lemma wl_append_arc (N : Network n) (i j : Fin (n+2)) (l : List (Fin (n+2))) (a : Fin (n+2))
    (hp : N.IsPath a i l) (hij : (i, j) ∈ N.arcs) :
    N.IsPath a j (l ++ [j]) ∧ N.walkLength (l ++ [j]) = N.walkLength l + N.wt i j := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨l', rfl⟩ : ∃ l', l = l' ++ [i] := by
    rcases List.eq_nil_or_concat l with h | ⟨L, b, h⟩
    · subst h; simp at h1
    · subst h; simp at h2; subst h2; exact ⟨L, by simp⟩
  refine ⟨⟨?_, by simp, ?_⟩, ?_⟩
  · cases l' with
    | nil => simpa using h1
    | cons z m => simpa using h1
  · refine List.isChain_append.2 ⟨h3, List.isChain_singleton j, ?_⟩
    intro p hp q hq
    have e : (l' ++ [i]).getLast? = some i := by simp
    rw [e] at hp
    simp at hp hq; subst hp; subst hq; exact hij
  · have := wl_snoc N i j l'
    simpa using this

lemma arc_iff {K : Type} (P : Project n K) (O : Finset (Fin (n + 2) × Fin (n + 2))) (a b : Fin (n+2)) :
    (a,b) ∈ (P.orderNetwork O).arcs ↔ (a,b) ∈ P.E ∨ (a,b) ∈ O := by
  simp [Project.orderNetwork]

lemma wt_E {K : Type} (P : Project n K) (O : Finset (Fin (n + 2) × Fin (n + 2))) (a b : Fin (n+2))
    (h : (a,b) ∈ P.E) : P.δ a b ≤ (P.orderNetwork O).wt a b := by
  simp only [Project.orderNetwork]
  split_ifs <;> first | exact le_max_left _ _ | exact le_refl _ | (exfalso; contradiction)

lemma wt_O {K : Type} (P : Project n K) (O : Finset (Fin (n + 2) × Fin (n + 2))) (a b : Fin (n+2))
    (h : (a,b) ∈ O) : (P.p a : ℤ) ≤ (P.orderNetwork O).wt a b := by
  simp only [Project.orderNetwork]
  split_ifs <;> first | exact le_max_right _ _ | exact le_refl _ | (exfalso; contradiction)

theorem main {n : ℕ} {K : Type} [Fintype K]
    (P : Project n K) (hP : P.StandingAssumptions)
    (O : Finset (Fin (n + 2) × Fin (n + 2))) (hO : IsStrictOrderSet O) :
    P.IsTimeFeasibleOrder O ↔ ¬ (P.orderNetwork O).HasPositiveCycle := by
  constructor
  · rintro ⟨_, S, ⟨⟨hS0, hS⟩, hE⟩, hO'⟩ ⟨i, l, hl, hp, hpos⟩
    have hw : ∀ a b, (a,b) ∈ (P.orderNetwork O).arcs →
        (((P.orderNetwork O).wt a b : ℤ) : ℝ) ≤ S b - S a := by
      intro a b hab
      have hE' : (a,b) ∈ P.E → (P.δ a b : ℝ) ≤ S b - S a := fun h => hE (a,b) h
      have hO'' : (a,b) ∈ O → (P.p a : ℝ) ≤ S b - S a := fun h => by
        have := hO' (a,b) h
        simp only at this ⊢
        linarith
      rw [arc_iff] at hab
      simp only [Project.orderNetwork]
      split_ifs with h1 h2
      · rw [Int.cast_max]
        exact max_le (hE' h2) (by exact_mod_cast hO'' h1)
      · exact_mod_cast hO'' h1
      · rcases hab with h | h
        · exact hE' h
        · exact absurd h h1
    have := wl_le_pot _ S hw l i i hp.1 hp.2.1 hp.2.2
    have h0 : (0:ℝ) < ((P.orderNetwork O).walkLength l : ℤ) := by exact_mod_cast hpos
    linarith
  · intro hno
    refine ⟨hO, ?_⟩
    set N := P.orderNetwork O with hNdef
    let T : Fin (n+2) → Set ℤ := fun j => {z | ∃ l, N.IsPath 0 j l ∧ z = N.walkLength l}
    have hfin : Set.Finite {l : List (Fin (n+2)) | l.Nodup} :=
      (List.finite_length_le (Fin (n+2)) (n+2)).subset (fun l hl => by
        have := List.Nodup.length_le_card hl
        simpa using this)
    obtain ⟨B, hB⟩ := (hfin.image N.walkLength).bddAbove
    have hbdd : ∀ j, BddAbove (T j) := by
      intro j
      refine ⟨B, ?_⟩
      rintro z ⟨l, hl, rfl⟩
      obtain ⟨l', hnd, hp', hle⟩ := reduce N hno l 0 j hl
      exact le_trans hle (hB ⟨l', hnd, rfl⟩)
    have hpos0 : ∀ j, ∃ l, N.IsPath 0 j l ∧ 0 ≤ N.walkLength l := by
      intro j
      obtain ⟨l, ⟨h1, h2, h3⟩, h4⟩ := hP.2.2.2.2.2.2.2.1 j
      refine ⟨l, ⟨h1, h2, ?_⟩, ?_⟩
      · refine List.IsChain.imp ?_ h3
        intro a b hab
        exact (arc_iff P O a b).2 (Or.inl hab)
      · refine le_trans h4 ?_
        refine wl_mono P.network N (↑P.E) ?_ l h3
        intro a b hab
        exact wt_E P O a b hab
    have hne : ∀ j, (T j).Nonempty := by
      intro j
      obtain ⟨l, hl, _⟩ := hpos0 j
      exact ⟨_, l, hl, rfl⟩
    have hge : ∀ j, 0 ≤ sSup (T j) := by
      intro j
      obtain ⟨l, hl, h0⟩ := hpos0 j
      exact le_trans h0 (le_csSup (hbdd j) ⟨l, hl, rfl⟩)
    have hS0 : sSup (T 0) = 0 := by
      apply le_antisymm _ (hge 0)
      apply csSup_le (hne 0)
      rintro z ⟨l, hl, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hl
      rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
      · simp at h1
      · simp [Network.walkLength]
      · by_contra hpos
        exact hno ⟨0, _, by simp, ⟨h1, h2, h3⟩, by omega⟩
    have harc : ∀ a b, (a,b) ∈ N.arcs → sSup (T a) + N.wt a b ≤ sSup (T b) := by
      intro a b hab
      have : sSup (T a) ≤ sSup (T b) - N.wt a b := by
        apply csSup_le (hne a)
        rintro z ⟨l, hl, rfl⟩
        obtain ⟨hp, hlen⟩ := wl_append_arc N a b l 0 hl hab
        have := le_csSup (hbdd b) (show N.walkLength (l ++ [b]) ∈ T b from ⟨l ++ [b], hp, rfl⟩)
        omega
      omega
    refine ⟨fun j => ((sSup (T j) : ℤ) : ℝ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [hS0]; simp
    · intro j; show (0:ℝ) ≤ ((sSup (T j) : ℤ) : ℝ); exact_mod_cast hge j
    · intro e he
      have := harc e.1 e.2 ((arc_iff P O _ _).2 (Or.inl he))
      have h2 : P.δ e.1 e.2 ≤ N.wt e.1 e.2 := wt_E P O e.1 e.2 he
      have : ((sSup (T e.1) : ℤ) : ℝ) + (P.δ e.1 e.2 : ℝ) ≤ ((sSup (T e.2) : ℤ) : ℝ) := by exact_mod_cast (by omega : sSup (T e.1) + P.δ e.1 e.2 ≤ sSup (T e.2))
      simp only
      linarith
    · intro e he
      have := harc e.1 e.2 ((arc_iff P O _ _).2 (Or.inr he))
      have h2 : (P.p e.1 : ℤ) ≤ N.wt e.1 e.2 := wt_O P O e.1 e.2 he
      have : ((sSup (T e.1) : ℤ) : ℝ) + (P.p e.1 : ℝ) ≤ ((sSup (T e.2) : ℤ) : ℝ) := by exact_mod_cast (by omega : sSup (T e.1) + (P.p e.1 : ℤ) ≤ sSup (T e.2))
      simp only
      linarith

end TFC

namespace BUB

variable {n : ℕ}

lemma wl_cat (N : Network n) : ∀ (l1 : List (Fin (n+2))) (b : Fin (n+2)) (t : List (Fin (n+2))),
    l1.getLast? = some b → N.walkLength (l1 ++ t) = N.walkLength l1 + N.walkLength (b :: t) := by
  intro l1
  induction l1 with
  | nil => intro b t h; simp at h
  | cons x m ih =>
    intro b t h
    cases m with
    | nil =>
      simp at h; subst h
      simp [Network.walkLength]
    | cons y m' =>
      have h' : (y :: m').getLast? = some b := by simpa using h
      have := ih b t h'
      simp only [List.cons_append, Network.walkLength] at this ⊢
      rw [this]; ring

lemma path_cat (N : Network n) {a b c : Fin (n+2)} {l1 l2 : List (Fin (n+2))}
    (h1 : N.IsPath a b l1) (h2 : N.IsPath b c l2) :
    ∃ l, N.IsPath a c l ∧ N.walkLength l = N.walkLength l1 + N.walkLength l2 := by
  obtain ⟨h1a, h1b, h1c⟩ := h1
  obtain ⟨h2a, h2b, h2c⟩ := h2
  obtain ⟨t, rfl⟩ : ∃ t, l2 = b :: t := by
    cases l2 with
    | nil => simp at h2a
    | cons z t => simp at h2a; subst h2a; exact ⟨t, rfl⟩
  refine ⟨l1 ++ t, ⟨?_, ?_, ?_⟩, wl_cat N l1 b t h1b⟩
  · cases l1 with
    | nil => simp at h1a
    | cons z m => simpa using h1a
  · cases t with
    | nil => simpa using h2b ▸ h1b
    | cons z t' =>
      rw [List.getLast?_append]
      have : (b :: z :: t').getLast? = (z :: t').getLast? := by simp [List.getLast?_cons_cons]
      rw [this] at h2b
      simp [h2b]
  · rw [List.isChain_append]
    refine ⟨h1c, ?_, ?_⟩
    · exact (List.isChain_cons.1 h2c).2
    · intro x hx y hy
      rw [h1b] at hx; simp at hx; subst hx
      cases t with
      | nil => simp at hy
      | cons z t' =>
        simp at hy; subst hy
        exact (List.isChain_cons_cons.1 h2c).1


lemma path_bound (N : Network n) (hno : ¬ N.HasPositiveCycle) :
    ∃ B : ℤ, ∀ a b l, N.IsPath a b l → N.walkLength l ≤ B := by
  have hfin : Set.Finite {l : List (Fin (n+2)) | l.Nodup} :=
    (List.finite_length_le (Fin (n+2)) (n+2)).subset (fun l hl => by
      have := List.Nodup.length_le_card hl
      simpa using this)
  obtain ⟨B, hB⟩ := (hfin.image N.walkLength).bddAbove
  refine ⟨B, fun a b l hl => ?_⟩
  obtain ⟨l', hnd, hp', hle⟩ := TFC.reduce N hno l a b hl
  exact le_trans hle (hB ⟨l', hnd, rfl⟩)

lemma loop_le (N : Network n) (hno : ¬ N.HasPositiveCycle) {l : List (Fin (n+2))}
    (hl : N.IsPath 0 0 l) : N.walkLength l ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := hl
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h1
  · simp [Network.walkLength]
  · by_contra hpos
    exact hno ⟨0, _, by simp, ⟨h1, h2, h3⟩, by omega⟩

lemma potential (N : Network n) (hno : ¬ N.HasPositiveCycle)
    (hpos0 : ∀ j, ∃ l, N.IsPath 0 j l ∧ 0 ≤ N.walkLength l)
    (p : Fin (n+2) → ℤ) (hp : ∀ i, 0 ≤ p i)
    (F : Finset (Fin (n+2))) (hne : F.Nonempty)
    (hyp : ∀ i ∈ F, ∀ j ∈ F, ¬ N.HasPathOfLengthAtLeast i j (p i)) :
    ∃ S : Fin (n+2) → ℤ, S 0 = 0 ∧ (∀ v, 0 ≤ S v) ∧
      (∀ a b, (a,b) ∈ N.arcs → S a + N.wt a b ≤ S b) ∧
      ∃ T : ℤ, 0 ≤ T ∧ ∀ u ∈ F, S u ≤ T ∧ T < S u + p u := by
  obtain ⟨B, hB⟩ := path_bound N hno
  -- T
  let T0 : Set ℤ := {z | ∃ u ∈ F, ∃ l, N.IsPath 0 u l ∧ z = N.walkLength l}
  have hT0b : BddAbove T0 := ⟨B, by
    rintro z ⟨u, _, l, hl, rfl⟩; exact hB _ _ _ hl⟩
  obtain ⟨u0, hu0⟩ := hne
  have hT0ne : T0.Nonempty := by
    obtain ⟨l, hl, _⟩ := hpos0 u0
    exact ⟨_, u0, hu0, l, hl, rfl⟩
  have hTmem : sSup T0 ∈ T0 := Int.csSup_mem hT0ne hT0b
  set T := sSup T0 with hTdef
  have hT0le : ∀ u ∈ F, ∀ l, N.IsPath 0 u l → N.walkLength l ≤ T := fun u hu l hl =>
    le_csSup hT0b ⟨u, hu, l, hl, rfl⟩
  have hTnn : 0 ≤ T := by
    obtain ⟨l, hl, h0⟩ := hpos0 u0
    exact le_trans h0 (hT0le u0 hu0 l hl)
  have hlt : ∀ i ∈ F, ∀ j ∈ F, ∀ l, N.IsPath i j l → N.walkLength l < p i := by
    intro i hi j hj l hl
    by_contra hge
    exact hyp i hi j hj ⟨l, hl, by omega⟩
  let Ts : Fin (n+2) → Set ℤ := fun v =>
    {z | (∃ l, N.IsPath 0 v l ∧ z = N.walkLength l) ∨
      (∃ u ∈ F, ∃ l, N.IsPath u v l ∧ z = T - p u + 1 + N.walkLength l)}
  have hbdd : ∀ v, BddAbove (Ts v) := by
    intro v
    refine ⟨max B (T + 1 + B), ?_⟩
    rintro z (⟨l, hl, rfl⟩ | ⟨u, hu, l, hl, rfl⟩)
    · exact le_trans (hB _ _ _ hl) (le_max_left _ _)
    · have := hB _ _ _ hl
      have := hp u
      exact le_trans (by omega) (le_max_right _ _)
  have hne' : ∀ v, (Ts v).Nonempty := by
    intro v
    obtain ⟨l, hl, _⟩ := hpos0 v
    exact ⟨_, Or.inl ⟨l, hl, rfl⟩⟩
  have hge : ∀ v, 0 ≤ sSup (Ts v) := by
    intro v
    obtain ⟨l, hl, h0⟩ := hpos0 v
    exact le_trans h0 (le_csSup (hbdd v) (Or.inl ⟨l, hl, rfl⟩))
  have hS0 : sSup (Ts 0) = 0 := by
    apply le_antisymm _ (hge 0)
    apply csSup_le (hne' 0)
    rintro z (⟨l, hl, rfl⟩ | ⟨u, hu, l, hl, rfl⟩)
    · exact loop_le N hno hl
    · obtain ⟨u', hu', l0, hl0, hl0e⟩ := hTmem
      obtain ⟨l1, hl1, hl1e⟩ := path_cat N hl hl0
      have := hlt u hu u' hu' l1 hl1
      omega
  have harc : ∀ a b, (a,b) ∈ N.arcs → sSup (Ts a) + N.wt a b ≤ sSup (Ts b) := by
    intro a b hab
    have : sSup (Ts a) ≤ sSup (Ts b) - N.wt a b := by
      apply csSup_le (hne' a)
      rintro z (⟨l, hl, rfl⟩ | ⟨u, hu, l, hl, rfl⟩)
      · obtain ⟨hp', hlen⟩ := TFC.wl_append_arc N a b l 0 hl hab
        have := le_csSup (hbdd b) (show N.walkLength (l ++ [b]) ∈ Ts b from Or.inl ⟨l ++ [b], hp', rfl⟩)
        omega
      · obtain ⟨hp', hlen⟩ := TFC.wl_append_arc N a b l u hl hab
        have := le_csSup (hbdd b)
          (show T - p u + 1 + N.walkLength (l ++ [b]) ∈ Ts b from Or.inr ⟨u, hu, l ++ [b], hp', rfl⟩)
        omega
    omega
  refine ⟨fun v => sSup (Ts v), hS0, hge, harc, T, hTnn, fun u hu => ⟨?_, ?_⟩⟩
  · apply csSup_le (hne' u)
    rintro z (⟨l, hl, rfl⟩ | ⟨i, hi, l, hl, rfl⟩)
    · exact hT0le u hu l hl
    · have := hlt i hi u hu l hl
      omega
  · have := le_csSup (hbdd u)
      (show T - p u + 1 + N.walkLength [u] ∈ Ts u from
        Or.inr ⟨u, hu, [u], ⟨by simp, by simp, by simp⟩, rfl⟩)
    simp [Network.walkLength] at this
    show T < sSup (Ts u) + p u
    omega


lemma wt_le {K : Type} (P : Project n K) (O : Finset (Fin (n + 2) × Fin (n + 2)))
    (S : Fin (n+2) → ℝ) (hS : P.IsTimeFeasible S)
    (hO' : ∀ e ∈ O, S e.1 + (P.p e.1 : ℝ) ≤ S e.2) :
    ∀ a b, (a,b) ∈ (P.orderNetwork O).arcs →
      (((P.orderNetwork O).wt a b : ℤ) : ℝ) ≤ S b - S a := by
  intro a b hab
  have hE' : (a,b) ∈ P.E → (P.δ a b : ℝ) ≤ S b - S a := fun h => hS.2 (a,b) h
  have hO'' : (a,b) ∈ O → (P.p a : ℝ) ≤ S b - S a := fun h => by
    have := hO' (a,b) h
    simp only at this ⊢
    linarith
  rw [TFC.arc_iff] at hab
  simp only [Project.orderNetwork]
  split_ifs with h1 h2
  · rw [Int.cast_max]
    exact max_le (hE' h2) (by exact_mod_cast hO'' h1)
  · exact_mod_cast hO'' h1
  · rcases hab with h | h
    · exact hE' h
    · exact absurd h h1

lemma no_overlap {K : Type} (P : Project n K) (O : Finset (Fin (n + 2) × Fin (n + 2)))
    (S : Fin (n+2) → ℝ) (hS : P.IsTimeFeasible S)
    (hO' : ∀ e ∈ O, S e.1 + (P.p e.1 : ℝ) ≤ S e.2) (F : Finset (Fin (n+2))) (t : ℝ)
    (hF : F ⊆ P.activeSet S t)
    (hb : ∃ i ∈ F, ∃ j ∈ F, (P.orderNetwork O).HasPathOfLengthAtLeast i j (P.p i)) : False := by
  obtain ⟨i, hi, j, hj, l, hl, hlen⟩ := hb
  have h1 := TFC.wl_le_pot _ S (wt_le P O S hS hO') l i j hl.1 hl.2.1 hl.2.2
  have h2 : ((P.p i : ℤ) : ℝ) ≤ S j - S i := le_trans (by exact_mod_cast hlen) h1
  have hi' := hF hi
  have hj' := hF hj
  simp only [Project.activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hj'
  push_cast at h2
  linarith [hi'.2, hj'.1]

lemma forb_mono {K : Type} (P : Project n K) {F G : Finset (Fin (n+2))} (h : P.IsForbidden F)
    (hFG : F ⊆ G) : P.IsForbidden G := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, lt_of_lt_of_le hk (Finset.sum_le_sum_of_subset hFG)⟩

lemma exists_min_forb {K : Type} (P : Project n K) {G : Finset (Fin (n+2))}
    (h : P.IsForbidden G) : ∃ F' ⊆ G, P.IsMinimalForbidden F' := by
  classical
  have hne : (G.powerset.filter P.IsForbidden).Nonempty := ⟨G, by simpa using h⟩
  obtain ⟨m, hm⟩ := Finset.exists_minimal hne
  have hm1 := hm.1
  simp only [Finset.mem_filter, Finset.mem_powerset] at hm1
  refine ⟨m, hm1.1, hm1.2, fun y hy hyl => ?_⟩
  have : y ∈ G.powerset.filter P.IsForbidden := by
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hyl.trans hm1.1, hy⟩
  exact hm.2 this hyl

lemma schedOrder_ok {K : Type} (P : Project n K) (S : Fin (n+2) → ℝ) :
    ∀ e ∈ P.scheduleOrder S, S e.1 + (P.p e.1 : ℝ) ≤ S e.2 := by
  intro e he
  simp only [Project.scheduleOrder, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact he.2

lemma part1 {K : Type} (P : Project n K) (S : Fin (n+2) → ℝ) (hS : P.IsTimeFeasible S)
    (F : Finset (Fin (n+2))) :
    P.Partitions S F ↔ ∀ t : ℝ, 0 ≤ t → ¬ P.IsForbidden (P.activeSet S t ∩ F) := by
  constructor
  · intro hpart t ht hforb
    obtain ⟨F', hsub, hmin⟩ := exists_min_forb P hforb
    obtain hb := hpart F' (hsub.trans Finset.inter_subset_right) hmin
    exact no_overlap P _ S hS (schedOrder_ok P S) F' t (hsub.trans Finset.inter_subset_left) hb
  · intro h F' hF' hmin
    have hne : F'.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      obtain ⟨k, hk⟩ := hmin.1
      subst hE; simp at hk
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image F' S hne
    have ht : 0 ≤ S i0 := hS.1.2 i0
    by_contra hcon
    push_neg at hcon
    apply h (S i0) ht
    refine forb_mono P hmin.1 ?_
    intro j hj
    rw [Finset.mem_inter]
    refine ⟨?_, hF' hj⟩
    simp only [Project.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hmax j hj, ?_⟩
    by_contra hlt
    push_neg at hlt
    by_cases hji : j = i0
    · subst hji
      apply hcon j hj j hj
      refine ⟨[j], ⟨by simp, by simp, by simp⟩, ?_⟩
      simp [Network.walkLength]
      have h0 : (P.p j : ℝ) ≤ 0 := by linarith
      have h1 : P.p j ≤ 0 := by exact_mod_cast h0
      omega
    · have hmem : (j, i0) ∈ P.scheduleOrder S := by
        simp only [Project.scheduleOrder, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hji, hlt⟩
      apply hcon j hj i0 hi0
      refine ⟨[j, i0], ⟨by simp, by simp, ?_⟩, ?_⟩
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact (TFC.arc_iff P _ _ _).2 (Or.inr hmem)
      · simp only [Network.walkLength, add_zero]
        exact TFC.wt_O P _ j i0 hmem

lemma hpos0_lem {K : Type} (P : Project n K) (hP : P.StandingAssumptions)
    (O : Finset (Fin (n + 2) × Fin (n + 2))) :
    ∀ j, ∃ l, (P.orderNetwork O).IsPath 0 j l ∧ 0 ≤ (P.orderNetwork O).walkLength l := by
  intro j
  obtain ⟨l, ⟨h1, h2, h3⟩, h4⟩ := hP.2.2.2.2.2.2.2.1 j
  refine ⟨l, ⟨h1, h2, ?_⟩, ?_⟩
  · refine List.IsChain.imp ?_ h3
    intro a b hab
    exact (TFC.arc_iff P O a b).2 (Or.inl hab)
  · refine le_trans h4 ?_
    refine TFC.wl_mono P.network (P.orderNetwork O) (↑P.E) ?_ l h3
    intro a b hab
    exact TFC.wt_E P O a b hab

lemma usage_contra {K : Type} [Fintype K] (P : Project n K) (S : Fin (n+2) → ℝ) (t : ℝ)
    (F : Finset (Fin (n+2))) (hF : P.IsForbidden F) (hsub : F ⊆ P.activeSet S t) :
    ∃ k, P.R k < P.usage S t k := by
  obtain ⟨k, hk⟩ := forb_mono P hF hsub
  exact ⟨k, hk⟩

lemma part2a {K : Type} [Fintype K] (P : Project n K) (hP : P.StandingAssumptions)
    (O : Finset (Fin (n + 2) × Fin (n + 2))) (hO : P.IsTimeFeasibleOrder O) :
    P.IsFeasibleOrder O ↔ ∀ F : Finset (Fin (n + 2)), P.IsForbidden F → P.BreaksUp O F := by
  constructor
  · intro hfeas F hF F' hF'F hmin
    by_contra hbad
    push_neg at hbad
    have hno := (TFC.main P hP O hO.1).1 hO
    obtain ⟨F'ne⟩ : F'.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      obtain ⟨k, hk⟩ := hmin.1
      subst hE; simp at hk
    obtain ⟨S, hS0, hSnn, harc, T, hT0, hT⟩ :=
      potential (P.orderNetwork O) hno (hpos0_lem P hP O) (fun i => (P.p i : ℤ))
        (fun i => Nat.cast_nonneg _) F' ⟨F'ne, ‹_›⟩ (fun i hi j hj hh => hbad i hi j hj hh)
    have hmem : (fun v => ((S v : ℤ) : ℝ)) ∈ P.orderPolyhedron O := by
      refine ⟨⟨⟨by simp [hS0], fun v => by show (0:ℝ) ≤ ((S v : ℤ) : ℝ); exact_mod_cast hSnn v⟩, fun e he => ?_⟩, fun e he => ?_⟩
      · have := harc e.1 e.2 ((TFC.arc_iff P O _ _).2 (Or.inl he))
        have h2 := TFC.wt_E P O e.1 e.2 he
        have : S e.1 + P.δ e.1 e.2 ≤ S e.2 := by omega
        have : ((S e.1 + P.δ e.1 e.2 : ℤ) : ℝ) ≤ (S e.2 : ℝ) := by exact_mod_cast this
        push_cast at this
        simp only
        linarith
      · have := harc e.1 e.2 ((TFC.arc_iff P O _ _).2 (Or.inr he))
        have h2 := TFC.wt_O P O e.1 e.2 he
        have : S e.1 + (P.p e.1 : ℤ) ≤ S e.2 := by omega
        have : ((S e.1 + (P.p e.1 : ℤ) : ℤ) : ℝ) ≤ (S e.2 : ℝ) := by exact_mod_cast this
        push_cast at this
        simp only
        linarith
    have hfe := (hfeas.2 _ hmem).2 (T : ℝ) (by exact_mod_cast hT0)
    obtain ⟨k, hk⟩ := usage_contra P (fun v => ((S v : ℤ) : ℝ)) (T : ℝ) F' hmin.1 (by
      intro u hu
      have := hT u hu
      simp only [Project.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact_mod_cast this.1
      · have h2 : T < S u + (P.p u : ℤ) := this.2
        have : ((T : ℤ) : ℝ) < (((S u + (P.p u : ℤ) : ℤ)) : ℝ) := by exact_mod_cast h2
        push_cast at this
        exact this)
    exact absurd (hfe k) (not_le.2 hk)
  · intro hall
    refine ⟨hO, fun S hS => ⟨hS.1, fun t ht k => ?_⟩⟩
    by_contra hlt
    push_neg at hlt
    have hA : P.IsForbidden (P.activeSet S t) := ⟨k, hlt⟩
    obtain ⟨F', hsub, hmin⟩ := exists_min_forb P hA
    obtain hb := hall _ hA F' hsub hmin
    exact no_overlap P O S hS.1 hS.2 F' t hsub hb


lemma part3 {K : Type} [Fintype K] (P : Project n K) (S : Fin (n+2) → ℝ) (hS : P.IsTimeFeasible S) :
    P.IsFeasible S ↔ ∀ F : Finset (Fin (n + 2)), P.IsForbidden F → P.Partitions S F := by
  constructor
  · intro hf F hF
    rw [part1 P S hS]
    intro t ht hforb
    obtain ⟨k, hk⟩ := forb_mono P hforb Finset.inter_subset_left
    exact absurd (hf.2 t ht k) (not_le.2 hk)
  · intro h
    refine ⟨hS, fun t ht k => ?_⟩
    by_contra hlt
    push_neg at hlt
    have hA : P.IsForbidden (P.activeSet S t) := ⟨k, hlt⟩
    have := (part1 P S hS _).1 (h _ hA) t ht
    rw [Finset.inter_self] at this
    exact this hA

theorem main {n : ℕ} {K : Type} [Fintype K]
    (P : Project n K) (hP : P.StandingAssumptions) :
    (∀ S : Fin (n + 2) → ℝ, P.IsTimeFeasible S → ∀ F : Finset (Fin (n + 2)),
      P.Partitions S F ↔ ∀ t : ℝ, 0 ≤ t → ¬ P.IsForbidden (P.activeSet S t ∩ F)) ∧
    (∀ O : Finset (Fin (n + 2) × Fin (n + 2)), P.IsTimeFeasibleOrder O →
      (P.IsFeasibleOrder O ↔
          ∀ F : Finset (Fin (n + 2)), P.IsForbidden F → P.BreaksUp O F) ∧
      ((∀ F : Finset (Fin (n + 2)), P.IsForbidden F → P.BreaksUp O F) ↔
          ∀ F : Finset (Fin (n + 2)), P.IsMinimalForbidden F → P.BreaksUp O F)) ∧
    (∀ S : Fin (n + 2) → ℝ, P.IsTimeFeasible S →
      (P.IsFeasible S ↔ ∀ F : Finset (Fin (n + 2)), P.IsForbidden F → P.Partitions S F)) := by
  refine ⟨fun S hS F => part1 P S hS F, fun O hO => ⟨part2a P hP O hO, ?_⟩,
    fun S hS => part3 P S hS⟩
  constructor
  · intro h F hF
    intro F' hF'F hmin
    exact h F hF.1 F' hF'F hmin
  · intro h F hF F' hF'F hmin
    exact h F' hmin F' (subset_refl _) hmin

end BUB

end ProjSchedTW.OrderPolyhedra

theorem solution {n : ℕ} {K : Type} [Fintype K]
    (P : ProjSchedTW.OrderPolyhedra.Project n K) (hP : P.StandingAssumptions) :
    (∀ S : Fin (n + 2) → ℝ, P.IsTimeFeasible S → ∀ F : Finset (Fin (n + 2)),
      P.Partitions S F ↔ ∀ t : ℝ, 0 ≤ t → ¬ P.IsForbidden (P.activeSet S t ∩ F)) ∧
    (∀ O : Finset (Fin (n + 2) × Fin (n + 2)), P.IsTimeFeasibleOrder O →
      (P.IsFeasibleOrder O ↔
          ∀ F : Finset (Fin (n + 2)), P.IsForbidden F → P.BreaksUp O F) ∧
      ((∀ F : Finset (Fin (n + 2)), P.IsForbidden F → P.BreaksUp O F) ↔
          ∀ F : Finset (Fin (n + 2)), P.IsMinimalForbidden F → P.BreaksUp O F)) ∧
    (∀ S : Fin (n + 2) → ℝ, P.IsTimeFeasible S →
      (P.IsFeasible S ↔ ∀ F : Finset (Fin (n + 2)), P.IsForbidden F → P.Partitions S F)) :=
  ProjSchedTW.OrderPolyhedra.BUB.main P hP
