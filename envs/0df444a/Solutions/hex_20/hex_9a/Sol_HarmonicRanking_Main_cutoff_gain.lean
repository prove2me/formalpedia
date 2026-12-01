-- Prove2me | solution 1 for HarmonicRanking.Main.cutoff_gain
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:25:23.999846+00:00
-- url     : https://prove2.me/submissions/4babaf2f-a652-4ab0-aab8-9e6beda0306c

import Definitions.hex_68.hex_5f.Def_HarmonicRanking_Main_Cutoffs

set_option autoImplicit false

namespace Sol_HR_cutoff_gain

open HarmonicRanking.Main

variable {L R : Type*}

section Fold

variable {inst : DecidableEq (L × R)} (E : Finset (L × R))
  (F : Finset (L × R) → L × R → Finset (L × R))
  (hF1 : ∀ M e, (e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2) → F M e = insert e M)
  (hF2 : ∀ M e, ¬ (e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2) → F M e = M)

include hF1 hF2 in
theorem fold_sub : ∀ (l : List (L × R)) (M : Finset (L × R)) (e : L × R),
    e ∈ l.foldl F M → e ∈ M ∨ e ∈ l := by
  intro l
  induction l with
  | nil => intro M e h; exact Or.inl h
  | cons x l ih =>
    intro M e h
    simp only [List.foldl_cons] at h
    rcases ih _ _ h with h | h
    · by_cases c : x ∈ E ∧ ∀ f ∈ M, f.1 ≠ x.1 ∧ f.2 ≠ x.2
      · rw [hF1 M x c] at h
        rcases Finset.mem_insert.1 h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · rw [hF2 M x c] at h
        exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

include hF1 hF2 in
theorem charac {_b : BEq (L × R)} [LawfulBEq (L × R)] (l : List (L × R)) (hl : l.Nodup) :
    ∀ e, e ∈ l.foldl F ∅ ↔ e ∈ l ∧ e ∈ E ∧ ∀ f ∈ l.foldl F ∅,
      l.idxOf f < l.idxOf e → f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
  induction l using List.reverseRecOn with
  | nil => intro e; simp
  | append_singleton l x ih =>
    have hnd := hl
    rw [List.nodup_append] at hnd
    obtain ⟨hl', -, hxl⟩ := hnd
    have hx : x ∉ l := fun h => hxl x h x (List.mem_singleton_self _) rfl
    have ih := ih hl'
    have hsub : ∀ e ∈ l.foldl F ∅, e ∈ l := by
      intro e he
      rcases fold_sub E F hF1 hF2 l ∅ e he with h | h
      · exact absurd h (Finset.notMem_empty _)
      · exact h
    have hidx_x : (l ++ [x]).idxOf x = l.length := by
      rw [List.idxOf_append_of_notMem hx]; simp
    have hidx : ∀ e ∈ l, (l ++ [x]).idxOf e = l.idxOf e := fun e he =>
      List.idxOf_append_of_mem he
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set M := l.foldl F ∅ with hM
    have hxM : x ∉ M := fun h => hx (hsub x h)
    intro e
    by_cases hex : e = x
    · subst hex
      have hmemF : ∀ f ∈ F M e, f ≠ e → f ∈ M := by
        intro f hf hfe
        by_cases c : e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2
        · rw [hF1 M e c] at hf
          rcases Finset.mem_insert.1 hf with h | h
          · exact absurd h hfe
          · exact h
        · rwa [hF2 M e c] at hf
      constructor
      · intro he
        have c : e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
          by_contra c
          rw [hF2 M e c] at he
          exact hxM he
        refine ⟨by simp, c.1, fun f hf _ => ?_⟩
        by_cases hfe : f = e
        · subst hfe
          omega
        · exact c.2 f (hmemF f hf hfe)
      · rintro ⟨-, hE, hall⟩
        have c : e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
          refine ⟨hE, fun f hf => ?_⟩
          have hfl := hsub f hf
          have hfF : f ∈ F M e := by
            by_cases c : e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2
            · rw [hF1 M e c]; exact Finset.mem_insert_of_mem hf
            · rw [hF2 M e c]; exact hf
          apply hall f hfF
          rw [hidx f hfl, hidx_x]
          exact List.idxOf_lt_length_of_mem hfl
        rw [hF1 M e c]
        exact Finset.mem_insert_self _ _
    · -- e ≠ x
      have hFe : e ∈ F M x ↔ e ∈ M := by
        by_cases c : x ∈ E ∧ ∀ f ∈ M, f.1 ≠ x.1 ∧ f.2 ≠ x.2
        · rw [hF1 M x c, Finset.mem_insert]
          exact ⟨fun h => h.resolve_left hex, Or.inr⟩
        · rw [hF2 M x c]
      rw [hFe]
      constructor
      · intro he
        have hel := hsub e he
        obtain ⟨-, hE, hall⟩ := (ih e).1 he
        refine ⟨List.mem_append_left _ hel, hE, fun f hf hlt => ?_⟩
        by_cases hfx : f = x
        · subst hfx
          rw [hidx_x, hidx e hel] at hlt
          exact absurd (List.idxOf_lt_length_of_mem hel) (by omega)
        · have hfM : f ∈ M := by
            by_cases c : x ∈ E ∧ ∀ f ∈ M, f.1 ≠ x.1 ∧ f.2 ≠ x.2
            · rw [hF1 M x c] at hf
              exact (Finset.mem_insert.1 hf).resolve_left hfx
            · rwa [hF2 M x c] at hf
          rw [hidx f (hsub f hfM), hidx e hel] at hlt
          exact hall f hfM hlt
      · rintro ⟨hel, hE, hall⟩
        have hel' : e ∈ l := by
          rcases List.mem_append.1 hel with h | h
          · exact h
          · exact absurd (List.mem_singleton.1 h) hex
        refine (ih e).2 ⟨hel', hE, fun f hf hlt => ?_⟩
        have hfF : f ∈ F M x := by
          by_cases c : x ∈ E ∧ ∀ f ∈ M, f.1 ≠ x.1 ∧ f.2 ≠ x.2
          · rw [hF1 M x c]; exact Finset.mem_insert_of_mem hf
          · rw [hF2 M x c]; exact hf
        apply hall f hfF
        rw [hidx f (hsub f hf), hidx e hel']
        exact hlt

end Fold

variable [Fintype L] [Fintype R]

theorem greedy_charac (E : Finset (L × R)) (o : ScanOrder L R) (e : L × R) :
    e ∈ greedy E o.edges ↔ e ∈ E ∧ ∀ f ∈ greedy E o.edges,
      position o f < position o e → f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
  classical
  unfold greedy position
  rw [charac (inst := _) E _ (fun M e h => if_pos h) (fun M e h => if_neg h)
    o.edges o.nodup e]
  exact ⟨fun h => h.2, fun h => ⟨o.complete e, h⟩⟩

omit [Fintype L] [Fintype R] in
theorem position_inj (o : ScanOrder L R) (e f : L × R) (h : position o e = position o f) :
    e = f := by
  classical
  unfold position at h
  exact (List.idxOf_inj (o.complete e)).1 h

theorem lt_matchTime (E : Finset (L × R)) (o : ScanOrder L R) (z : L ⊕ R) (n : ℕ)
    (h : ∀ e ∈ greedy E o.edges, incident e z → n < position o e) :
    (n : WithTop ℕ) < matchTime E o z := by
  classical
  unfold matchTime
  have h1 : (((n + 1 : ℕ)) : WithTop ℕ) ≤ (greedy E o.edges).inf
      (fun e => if incident e z then (position o e : WithTop ℕ) else ⊤) := by
    apply Finset.le_inf
    intro e he
    split_ifs with hi
    · exact WithTop.coe_le_coe.2 (h e he hi)
    · exact le_top
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (Nat.lt_succ_self n)) h1

theorem matchTime_le (E : Finset (L × R)) (o : ScanOrder L R) (z : L ⊕ R) (e : L × R)
    (he : e ∈ greedy E o.edges) (hi : incident e z) :
    matchTime E o z ≤ (position o e : WithTop ℕ) := by
  classical
  unfold matchTime
  refine (Finset.inf_le he).trans ?_
  rw [if_pos hi]

theorem exists_of_matchTime_lt (E : Finset (L × R)) (o : ScanOrder L R) (z : L ⊕ R)
    (a : WithTop ℕ) (h : matchTime E o z < a) :
    ∃ e ∈ greedy E o.edges, incident e z ∧ (position o e : WithTop ℕ) = matchTime E o z := by
  classical
  have hne : matchTime E o z ≠ ⊤ := ne_top_of_lt h
  unfold matchTime at hne ⊢
  have hS : (greedy E o.edges).Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.inf_empty] at hne
    exact hne rfl
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_inf _ hS
    (fun e => if incident e z then (position o e : WithTop ℕ) else ⊤)
  rw [heq] at hne ⊢
  by_cases hi : incident e z
  · exact ⟨e, he, hi, by rw [if_pos hi]⟩
  · rw [if_neg hi] at hne; exact absurd rfl hne

omit [Fintype L] [Fintype R] in
theorem incident_inl (e : L × R) (u : L) : incident e (Sum.inl u) ↔ e.1 = u := by
  unfold incident
  constructor
  · rintro (h | h)
    · exact (Sum.inl_injective h).symm
    · exact absurd h Sum.inl_ne_inr
  · intro h; exact Or.inl (by rw [h])

omit [Fintype L] [Fintype R] in
theorem incident_inr (e : L × R) (v : R) : incident e (Sum.inr v) ↔ e.2 = v := by
  unfold incident
  constructor
  · rintro (h | h)
    · exact absurd h Sum.inr_ne_inl
    · exact (Sum.inr_injective h).symm
  · intro h; exact Or.inr (by rw [h])


/-- Generic combinatorial core: lowering the rank of `z` keeps `w` ahead of `z`. -/
theorem comb (E : Finset (L × R)) (o o' : ScanOrder L R) (w z : L ⊕ R)
    (hA : ∀ e f, ¬ incident e z → ¬ incident f z →
      (position o' e < position o' f ↔ position o e < position o f))
    (hB : ∀ e f, incident e z → ¬ incident f z → position o e < position o f →
      position o' e < position o' f) :
    matchTime E o' w < matchTime E o' z →
    matchTime E o w < matchTime E o z := by
  classical
  intro hlt
  set S' := greedy E o'.edges with hS'
  set S := greedy E o.edges with hS
  set p := position o
  set p' := position o'
  obtain ⟨e, heS', heu, hpe⟩ := exists_of_matchTime_lt E o' _ _ hlt
  have hv' : ∀ g ∈ S', incident g z → p' e < p' g := by
    intro g hg hgv
    have h1 := matchTime_le E o' z g hg hgv
    rw [← hpe] at hlt
    exact WithTop.coe_lt_coe.1 (lt_of_lt_of_le hlt h1)
  have hev : ¬ incident e z := by
    intro h
    exact lt_irrefl _ (hv' e heS' h)
  have hB' : ∀ g f, incident g z → ¬ incident f z → p' f < p' g → p f < p g := by
    intro g f hg hf hlt'
    by_contra hc
    have hne : g ≠ f := by rintro rfl; exact hf hg
    have hpne : p g ≠ p f := fun h => hne (position_inj o g f h)
    have := hB g f hg hf (lt_of_le_of_ne (not_lt.1 hc) hpne)
    omega
  have key : ∀ n, ∀ f, p f = n → n ≤ p e →
      (¬ incident f z → (f ∈ S ↔ f ∈ S')) ∧ (incident f z → n < p e → f ∉ S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro f hfn hfe
    have IH : ∀ h, p h < p f → (¬ incident h z → (h ∈ S ↔ h ∈ S')) ∧
        (incident h z → h ∉ S) := by
      intro h hh
      have := ih (p h) (hfn ▸ hh) h rfl (by omega)
      exact ⟨this.1, fun hv => this.2 hv (by omega)⟩
    refine ⟨fun hfv => ?_, fun hfv hlt' => ?_⟩
    · rw [greedy_charac E o f, greedy_charac E o' f]
      apply and_congr Iff.rfl
      constructor
      · intro hall h hh hlth
        by_cases hhv : incident h z
        · exfalso
          have hfe' : p' f ≤ p' e := by
            rcases eq_or_ne f e with rfl | hne
            · exact le_rfl
            · have : p f < p e := lt_of_le_of_ne (hfn ▸ hfe)
                (fun h => hne (position_inj o f e h))
              exact ((hA f e hfv hev).2 this).le
          have hl : p' h < p' f := hlth
          have := hv' h hh hhv; omega
        · have hlt2 : p h < p f := (hA h f hhv hfv).1 hlth
          exact hall h ((IH h hlt2).1 hhv |>.2 hh) hlt2
      · intro hall h hh hlth
        by_cases hhv : incident h z
        · exact absurd hh ((IH h hlth).2 hhv)
        · have hlt2 : p' h < p' f := (hA h f hhv hfv).2 hlth
          exact hall h ((IH h hlth).1 hhv |>.1 hh) hlt2
    · have hfe' : p' f < p' e := hB f e hfv hev (hfn ▸ hlt')
      intro hfS
      have hfS' : f ∉ S' := fun h => by have := hv' f h hfv; omega
      have hfE : f ∈ E := ((greedy_charac E o f).1 hfS).1
      rw [greedy_charac E o' f] at hfS'
      push Not at hfS'
      obtain ⟨h, hhS', hlth, hconf⟩ := hfS' hfE
      have hhv : ¬ incident h z := by
        intro hhv; have hl : p' h < p' f := hlth
        have := hv' h hhS' hhv; omega
      have hlt2 : p h < p f := hB' f h hfv hhv hlth
      have hhS : h ∈ S := ((IH h hlt2).1 hhv).2 hhS'
      have := ((greedy_charac E o f).1 hfS).2 h hhS hlt2
      by_cases h1 : h.1 = f.1
      · exact this.1 h1
      · exact this.2 (hconf h1)
  have heS : e ∈ S := ((key (p e) e rfl le_rfl).1 hev).2 heS'
  calc matchTime E o w ≤ (p e : WithTop ℕ) := matchTime_le E o _ e heS heu
    _ < matchTime E o z := by
        apply lt_matchTime
        intro g hg hgi
        have hne : g ≠ e := by rintro rfl; exact hev hgi
        have hpne : p g ≠ p e := fun h => hne (position_inj o g e h)
        by_contra hc
        have hlt' : p g < p e := lt_of_le_of_ne (not_lt.1 hc) hpne
        exact (key (p g) g rfl hlt'.le).2 hgi hlt' hg

/-- Lowering the rank of `z` preserves "`w` is matched earlier than `z`". -/
theorem earlier_mono [DecidableEq (L ⊕ R)] {h : ℝ → ℝ} (G : Instance L R) (τ : TieRule L R)
    (hτ : Admissible h G.weight τ) (r : Ranks L R) (w z : L ⊕ R) (t : Rank)
    (ht : t ≤ r z) :
    earlier G τ (Function.update r z t) w z → earlier G τ r w z := by
  classical
  unfold earlier
  unfold Admissible at hτ
  obtain ⟨-, -, h3⟩ := hτ
  obtain ⟨hA, hB⟩ := h3 r z t ht
  have heq : ∀ (i1 i2 : DecidableEq (L ⊕ R)),
      @Function.update _ _ i1 r z t = @Function.update _ _ i2 r z t := by
    intro i1 i2; congr; exact Subsingleton.elim _ _
  rw [heq _ ‹DecidableEq (L ⊕ R)›] at hA hB
  exact comb G.realized (τ r) (τ (Function.update r z t)) w z hA hB

theorem monoA {h : ℝ → ℝ} (G : Instance L R) (τ : TieRule L R)
    (hτ : Admissible h G.weight τ) (ρ : Ranks L R) (u : L) (v : R) (x t t' : Rank)
    (htt : t ≤ t') :
    earlier G τ (targetRanks ρ u v x t) (Sum.inl u) (Sum.inr v) →
    earlier G τ (targetRanks ρ u v x t') (Sum.inl u) (Sum.inr v) := by
  classical
  have hupd : Function.update (targetRanks ρ u v x t') (Sum.inr v) t =
      targetRanks ρ u v x t := by
    funext a; simp only [targetRanks, Function.update_apply]; split_ifs <;> simp_all
  have hrv : t ≤ targetRanks ρ u v x t' (Sum.inr v) := by
    simp only [targetRanks, Function.update_apply]; simp [htt]
  intro hE
  rw [← hupd] at hE
  exact earlier_mono G τ hτ _ _ _ t hrv hE

theorem monoB {h : ℝ → ℝ} (G : Instance L R) (τ : TieRule L R)
    (hτ : Admissible h G.weight τ) (ρ : Ranks L R) (u : L) (v : R) (y t t' : Rank)
    (htt : t ≤ t') :
    earlier G τ (targetRanks ρ u v t y) (Sum.inr v) (Sum.inl u) →
    earlier G τ (targetRanks ρ u v t' y) (Sum.inr v) (Sum.inl u) := by
  classical
  have hupd : Function.update (targetRanks ρ u v t' y) (Sum.inl u) t =
      targetRanks ρ u v t y := by
    funext a; simp only [targetRanks, Function.update_apply]; split_ifs <;> simp_all
  have hrv : t ≤ targetRanks ρ u v t' y (Sum.inl u) := by
    simp only [targetRanks, Function.update_apply]; simp [htt]
  intro hE
  rw [← hupd] at hE
  exact earlier_mono G τ hτ _ _ _ t hrv hE

/-- Generic infimum facts for a cutoff `sInf (insert 1 {y | ∃ t : Rank, ↑t = y ∧ P t})`. -/
theorem cutoff_facts (P : Rank → Prop) (hP : ∀ t t' : Rank, t ≤ t' → P t → P t') :
    let c := sInf (insert (1 : ℝ) {y : ℝ | ∃ t : Rank, (t : ℝ) = y ∧ P t})
    c ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ y : Rank, (c < y → P y) ∧ ((y : ℝ) < c → ¬ P y) := by
  intro c
  set T := insert (1 : ℝ) {y : ℝ | ∃ t : Rank, (t : ℝ) = y ∧ P t} with hT
  have hne : T.Nonempty := ⟨1, Set.mem_insert _ _⟩
  have hbdd : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro a (rfl | ⟨t, rfl, -⟩)
    · norm_num
    · exact t.2.1
  refine ⟨⟨le_csInf hne ?_, csInf_le hbdd (Set.mem_insert _ _)⟩, fun y => ⟨?_, ?_⟩⟩
  · rintro a (rfl | ⟨t, rfl, -⟩)
    · norm_num
    · exact t.2.1
  · intro hc
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hc
    rcases ha with rfl | ⟨t, rfl, ht⟩
    · exact absurd y.2.2 (not_lt.2 hay.le)
    · exact hP t y (le_of_lt (show (t : ℝ) < y from hay)) ht
  · intro hc hy
    have : c ≤ y := csInf_le hbdd (Set.mem_insert_of_mem _ ⟨y, rfl, hy⟩)
    linarith


/-! ## New material for `cutoff_gain` -/

theorem greedy_sub (E : Finset (L × R)) (o : ScanOrder L R) (e : L × R)
    (he : e ∈ greedy E o.edges) : e ∈ E := ((greedy_charac E o e).1 he).1

theorem greedy_disj (E : Finset (L × R)) (o : ScanOrder L R) (f g : L × R)
    (hf : f ∈ greedy E o.edges) (hg : g ∈ greedy E o.edges) (hne : f ≠ g) :
    f.1 ≠ g.1 ∧ f.2 ≠ g.2 := by
  have hp : position o f ≠ position o g := fun h => hne (position_inj o f g h)
  rcases lt_or_gt_of_ne hp with h | h
  · exact ((greedy_charac E o g).1 hg).2 f hf h
  · have := ((greedy_charac E o f).1 hf).2 g hg h
    exact ⟨this.1.symm, this.2.symm⟩

/-- Greedy only depends on the relative order of the edges of `E`. -/
theorem greedy_congr (E : Finset (L × R)) (o o' : ScanOrder L R)
    (hord : ∀ e ∈ E, ∀ f ∈ E,
      (position o' e < position o' f ↔ position o e < position o f)) :
    ∀ g, g ∈ greedy E o.edges ↔ g ∈ greedy E o'.edges := by
  have key : ∀ n, ∀ g, position o g = n →
      (g ∈ greedy E o.edges ↔ g ∈ greedy E o'.edges) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro g hgn
    rw [greedy_charac E o g, greedy_charac E o' g]
    constructor
    · rintro ⟨hgE, hall⟩
      refine ⟨hgE, fun f hf hlt => ?_⟩
      have hfE := greedy_sub E o' f hf
      have hlt2 : position o f < position o g := (hord f hfE g hgE).1 hlt
      exact hall f ((ih _ (hgn ▸ hlt2) f rfl).2 hf) hlt2
    · rintro ⟨hgE, hall⟩
      refine ⟨hgE, fun f hf hlt => ?_⟩
      have hfE := greedy_sub E o f hf
      exact hall f ((ih _ (hgn ▸ hlt) f rfl).1 hf) ((hord f hfE g hgE).2 hlt)
  exact fun g => key _ g rfl

/-- Edges not incident to `z`. -/
noncomputable def E0 (E : Finset (L × R)) (z : L ⊕ R) : Finset (L × R) := by
  classical exact E.filter (fun e => ¬ incident e z)

omit [Fintype L] [Fintype R] in
theorem mem_E0 (E : Finset (L × R)) (z : L ⊕ R) (e : L × R) :
    e ∈ E0 E z ↔ e ∈ E ∧ ¬ incident e z := by
  classical
  unfold E0
  exact Finset.mem_filter

/-- Before `z` is matched, greedy with and without `z` agree. -/
theorem prefix_agree (E : Finset (L × R)) (o : ScanOrder L R) (z : L ⊕ R) :
    ∀ g, (position o g : WithTop ℕ) < matchTime E o z →
      (g ∈ greedy E o.edges ↔ g ∈ greedy (E0 E z) o.edges) := by
  have key : ∀ n, ∀ g, position o g = n → (position o g : WithTop ℕ) < matchTime E o z →
      (g ∈ greedy E o.edges ↔ g ∈ greedy (E0 E z) o.edges) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro g hgn hgz
    by_cases hinc : incident g z
    · constructor
      · intro hg
        exact absurd (matchTime_le E o z g hg hinc) (not_le.2 hgz)
      · intro hg
        exact absurd hinc ((mem_E0 E z g).1 (greedy_sub _ o g hg)).2
    · rw [greedy_charac E o g, greedy_charac (E0 E z) o g, mem_E0]
      have IH : ∀ f, position o f < position o g →
          (f ∈ greedy E o.edges ↔ f ∈ greedy (E0 E z) o.edges) := fun f hf =>
        ih _ (hgn ▸ hf) f rfl (lt_trans (WithTop.coe_lt_coe.2 hf) hgz)
      constructor
      · rintro ⟨hgE, hall⟩
        exact ⟨⟨hgE, hinc⟩, fun f hf hlt => hall f ((IH f hlt).2 hf) hlt⟩
      · rintro ⟨⟨hgE, -⟩, hall⟩
        exact ⟨hgE, fun f hf hlt => hall f ((IH f hlt).1 hf) hlt⟩
  exact fun g => key _ g rfl

/-- Adding back the vertex `z` can only make vertices of the other side match
no later (along the same scan order). -/
theorem side_better (E : Finset (L × R)) (o : ScanOrder L R) (z : L ⊕ R)
    (π σ : L × R → L ⊕ R)
    (hdisj : ∀ e f : L × R, (e.1 ≠ f.1 ∧ e.2 ≠ f.2) ↔ (π e ≠ π f ∧ σ e ≠ σ f))
    (hinc : ∀ e, incident e z ↔ σ e = z) :
    ∀ g ∈ greedy (E0 E z) o.edges, ∃ e ∈ greedy E o.edges,
      π e = π g ∧ position o e ≤ position o g := by
  have key : ∀ n, ∀ g, position o g = n → g ∈ greedy (E0 E z) o.edges →
      ∃ e ∈ greedy E o.edges, π e = π g ∧ position o e ≤ position o g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro g hgn hg0
    have hgE0 := (mem_E0 E z g).1 (greedy_sub _ o g hg0)
    by_cases hgS : g ∈ greedy E o.edges
    · exact ⟨g, hgS, rfl, le_rfl⟩
    rw [greedy_charac E o g] at hgS
    push Not at hgS
    obtain ⟨f, hfS, hfg, hconf⟩ := hgS hgE0.1
    have hc : ¬ (π f ≠ π g ∧ σ f ≠ σ g) := by
      rw [← hdisj]; intro h; exact h.2 (hconf h.1)
    by_cases hπ : π f = π g
    · exact ⟨f, hfS, hπ, hfg.le⟩
    have hσ : σ f = σ g := by
      by_contra h; exact hc ⟨hπ, h⟩
    have hfE := greedy_sub E o f hfS
    have hfz : ¬ incident f z := by
      rw [hinc, hσ, ← hinc]; exact hgE0.2
    have hfg_ne : f ≠ g := by rintro rfl; exact lt_irrefl _ hfg
    have hf0 : f ∉ greedy (E0 E z) o.edges := by
      intro hf0
      have := (hdisj f g).1 (greedy_disj _ o f g hf0 hg0 hfg_ne)
      exact this.2 hσ
    rw [greedy_charac (E0 E z) o f] at hf0
    push Not at hf0
    obtain ⟨f', hf'0, hf'f, hconf'⟩ := hf0 ((mem_E0 E z f).2 ⟨hfE, hfz⟩)
    have hc' : ¬ (π f' ≠ π f ∧ σ f' ≠ σ f) := by
      rw [← hdisj]; intro h; exact h.2 (hconf' h.1)
    by_cases hπ' : π f' = π f
    · obtain ⟨e', he'S, he'π, he'p⟩ := ih (position o f') (by omega) f' rfl hf'0
      have hne : e' ≠ f := by rintro rfl; omega
      have := (hdisj e' f).1 (greedy_disj E o e' f he'S hfS hne)
      exact absurd (he'π.trans hπ') this.1
    · have hσ' : σ f' = σ f := by
        by_contra h; exact hc' ⟨hπ', h⟩
      have hne : f' ≠ g := by rintro rfl; omega
      have := (hdisj f' g).1 (greedy_disj _ o f' g hf'0 hg0 hne)
      exact absurd (hσ'.trans hσ) this.2
  exact fun g hg => key _ g rfl hg

/-- Changing one rank keeps the relative order of edges avoiding that vertex. -/
theorem ord_update [DecidableEq (L ⊕ R)] {h : ℝ → ℝ} (G : Instance L R) (τ : TieRule L R)
    (hτ : Admissible h G.weight τ) (ρ : Ranks L R) (z : L ⊕ R) (s : Rank) :
    ∀ e f, ¬ incident e z → ¬ incident f z →
      (position (τ (Function.update ρ z s)) e < position (τ (Function.update ρ z s)) f ↔
        position (τ ρ) e < position (τ ρ) f) := by
  unfold Admissible at hτ
  obtain ⟨-, -, h3⟩ := hτ
  intro e f he hf
  rcases le_total s (ρ z) with hs | hs
  · convert (h3 ρ z s hs).1 e f he hf using 4
    all_goals (congr; exact Subsingleton.elim _ _)
  · have hs' : ρ z ≤ Function.update ρ z s z := by simp [hs]
    convert ((h3 (Function.update ρ z s) z (ρ z) hs').1 e f he hf).symm using 4
    all_goals (funext q; by_cases hq : q = z <;> simp_all)

theorem core [DecidableEq (L ⊕ R)] {h : ℝ → ℝ} (G : Instance L R) (τ : TieRule L R)
    (hτ : Admissible h G.weight τ) (ρ : Ranks L R) (z w : L ⊕ R) (s : Rank)
    (π σ : L × R → L ⊕ R)
    (hdisj : ∀ e f : L × R, (e.1 ≠ f.1 ∧ e.2 ≠ f.2) ↔ (π e ≠ π f ∧ σ e ≠ σ f))
    (hincz : ∀ e, incident e z ↔ σ e = z) (hincw : ∀ e, incident e w ↔ π e = w)
    (d : L × R) (hd : d ∈ G.realized) (hdw : π d = w) (hdz : σ d = z)
    (hE : earlier G τ (Function.update ρ z s) w z) :
    ∃ e ∈ selected G τ ρ, π e = w ∧
      priority h G.weight (Function.update ρ z s) d ≤ priority h G.weight ρ e := by
  set rt := Function.update ρ z s with hrt
  unfold earlier at hE
  obtain ⟨et, hetS, hetw, hpet⟩ := exists_of_matchTime_lt G.realized (τ rt) w _ hE
  have hetw' : π et = w := (hincw et).1 hetw
  have hpz : (position (τ rt) et : WithTop ℕ) < matchTime G.realized (τ rt) z := hpet ▸ hE
  have hetz : ¬ incident et z := by
    intro hi
    have := matchTime_le G.realized (τ rt) z et hetS hi
    exact absurd hpz (not_lt.2 this)
  have hetd : position (τ rt) et < position (τ rt) d := by
    have hdS : d ∉ greedy G.realized (τ rt).edges := by
      intro hdS
      by_cases hne : d = et
      · subst hne; exact hetz ((hincz d).2 hdz)
      · have := (hdisj d et).1 (greedy_disj _ _ d et hdS hetS hne)
        exact this.1 (hdw.trans hetw'.symm)
    rw [greedy_charac] at hdS
    push Not at hdS
    obtain ⟨f, hfS, hfd, hconf⟩ := hdS hd
    by_cases hπ : π f = π d
    · have hfe : f = et := by
        by_contra hne
        have := (hdisj f et).1 (greedy_disj _ _ f et hfS hetS hne)
        exact this.1 (hπ.trans (hdw.trans hetw'.symm))
      rw [← hfe]; exact hfd
    · have hσ : σ f = σ d := by
        by_contra hσ
        have h1 := (hdisj f d).2 ⟨hπ, hσ⟩
        exact h1.2 (hconf h1.1)
      have hfz : incident f z := (hincz f).2 (hσ.trans hdz)
      have h1 := matchTime_le G.realized (τ rt) z f hfS hfz
      have h2 : (position (τ rt) et : WithTop ℕ) < position (τ rt) f := lt_of_lt_of_le hpz h1
      exact lt_trans (WithTop.coe_lt_coe.1 h2) hfd
  have hprio1 : priority h G.weight rt d ≤ priority h G.weight rt et := by
    unfold Admissible at hτ; exact hτ.2.1 rt et d hetd
  have het0 : et ∈ greedy (E0 G.realized z) (τ rt).edges :=
    (prefix_agree G.realized (τ rt) z et hpz).1 hetS
  have hord := ord_update G τ hτ ρ z s
  have het0' : et ∈ greedy (E0 G.realized z) (τ ρ).edges := by
    refine (greedy_congr (E0 G.realized z) (τ rt) (τ ρ) ?_ et).1 het0
    intro e he f hf
    exact (hord e f ((mem_E0 _ _ _).1 he).2 ((mem_E0 _ _ _).1 hf).2).symm
  obtain ⟨e, heS, heπ, hep⟩ := side_better G.realized (τ ρ) z π σ hdisj hincz et het0'
  refine ⟨e, heS, heπ.trans hetw', le_trans hprio1 ?_⟩
  have h2 : priority h G.weight rt et = priority h G.weight ρ et := by
    have e1 : rt (Sum.inl et.1) = ρ (Sum.inl et.1) := by
      rw [hrt, Function.update_of_ne]; intro h; exact hetz (Or.inl h.symm)
    have e2 : rt (Sum.inr et.2) = ρ (Sum.inr et.2) := by
      rw [hrt, Function.update_of_ne]; intro h; exact hetz (Or.inr h.symm)
    unfold priority; rw [e1, e2]
  rw [h2]
  rcases eq_or_lt_of_le hep with heq | hlt
  · rw [position_inj _ _ _ heq]
  · unfold Admissible at hτ; exact hτ.2.1 ρ e et hlt

/-! ### Scores and credits -/

theorem gain_eq_real (h : ℝ → ℝ) (a b : ℝ) (ha : a ≠ 1) (hb : b ≠ 1) :
    gain h a b = h b / (h a + h b) := by
  unfold gain
  rw [if_neg ha, if_neg hb]

theorem gain_eq (h : ℝ → ℝ) (a b : Rank) : gain h a b = h b / (h a + h b) :=
  gain_eq_real h a b (ne_of_lt a.2.2) (ne_of_lt b.2.2)

theorem hpos {h : ℝ → ℝ} (hh : IsScore h) (a : Rank) : 0 < h a := hh.1 a a.2

theorem gain_nonneg {h : ℝ → ℝ} (hh : IsScore h) (a b : Rank) : 0 ≤ gain h a b := by
  rw [gain_eq]
  exact div_nonneg (hpos hh b).le (add_pos (hpos hh a) (hpos hh b)).le

theorem credit_nonneg {h : ℝ → ℝ} (hh : IsScore h) (G : Instance L R) (τ : TieRule L R)
    (ρ : Ranks L R) (z : L ⊕ R) : 0 ≤ credit h G τ ρ z := by
  classical
  unfold credit
  refine Finset.sum_nonneg (fun i _ => ?_)
  split_ifs
  · exact mul_nonneg (gain_nonneg hh _ _) (NNReal.coe_nonneg _)
  · exact mul_nonneg (gain_nonneg hh _ _) (NNReal.coe_nonneg _)
  · exact le_refl 0

theorem credit_ge_inl {h : ℝ → ℝ} (hh : IsScore h) (G : Instance L R) (τ : TieRule L R)
    (ρ : Ranks L R) (u : L) (e : L × R) (he : e ∈ selected G τ ρ) (heu : e.1 = u) :
    gain h (ρ (Sum.inl u)) (ρ (Sum.inr e.2)) * (G.weight e : ℝ) ≤
      credit h G τ ρ (Sum.inl u) := by
  classical
  unfold credit
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ => ?_) he)
  all_goals first
    | (rw [if_pos (by rw [heu])])
    | (split_ifs <;> first | exact le_refl 0 | exact mul_nonneg (gain_nonneg hh _ _) (NNReal.coe_nonneg _))

theorem credit_ge_inr {h : ℝ → ℝ} (hh : IsScore h) (G : Instance L R) (τ : TieRule L R)
    (ρ : Ranks L R) (v : R) (e : L × R) (he : e ∈ selected G τ ρ) (hev : e.2 = v) :
    gain h (ρ (Sum.inr v)) (ρ (Sum.inl e.1)) * (G.weight e : ℝ) ≤
      credit h G τ ρ (Sum.inr v) := by
  classical
  unfold credit
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ => ?_) he)
  all_goals first
    | (rw [if_neg Sum.inr_ne_inl, if_pos (by rw [hev])])
    | (split_ifs <;> first | exact le_refl 0 | exact mul_nonneg (gain_nonneg hh _ _) (NNReal.coe_nonneg _))

/-- Passing to the right limit at the cutoff, using right-continuity of `h`. -/
theorem lim_bound {h : ℝ → ℝ} (hh : IsScore h) (x : Rank) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a < 1) (W C : ℝ)
    (hb : ∀ t : Rank, a < t → W * (h t / (h x + h t)) ≤ C) :
    W * (h a / (h x + h a)) ≤ C := by
  have hc : ContinuousWithinAt h (Set.Ioo a 1) a :=
    (hh.2.2 a ⟨ha0, ha1⟩).mono Set.Ioo_subset_Ico_self
  have hden : h x + h a ≠ 0 := (add_pos (hpos hh x) (hh.1 a ⟨ha0, ha1⟩)).ne'
  have hφ : ContinuousWithinAt (fun s => W * (h s / (h x + h s))) (Set.Ioo a 1) a :=
    continuousWithinAt_const.mul (hc.div (continuousWithinAt_const.add hc) hden)
  have hT := hφ.tendsto
  rw [nhdsWithin_Ioo_eq_nhdsGT ha1] at hT
  refine le_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT ha1] with s hs
  exact hb ⟨s, le_of_lt (lt_of_le_of_lt ha0 hs.1), hs.2⟩ hs.1

omit [Fintype L] [Fintype R] in
theorem tr_A [DecidableEq (L ⊕ R)] (ρ : Ranks L R) (u : L) (v : R) (t : Rank) :
    targetRanks ρ u v (ρ (Sum.inl u)) t = Function.update ρ (Sum.inr v) t := by
  funext q
  simp only [targetRanks, Function.update_apply]
  split_ifs <;> simp_all

omit [Fintype L] [Fintype R] in
theorem tr_B [DecidableEq (L ⊕ R)] (ρ : Ranks L R) (u : L) (v : R) (t : Rank) :
    targetRanks ρ u v t (ρ (Sum.inr v)) = Function.update ρ (Sum.inl u) t := by
  funext q
  simp only [targetRanks, Function.update_apply]
  split_ifs <;> simp_all

theorem part_u {h : ℝ → ℝ} (hh : IsScore h) (G : Instance L R)
    (τ : TieRule L R) (hτ : Admissible h G.weight τ)
    (u : L) (v : R) (huv : (u,v) ∈ G.realized) (ρ : Ranks L R) :
    gain h (ρ (Sum.inl u)) (cutoffA G τ ρ u v (ρ (Sum.inl u))) * (G.weight (u,v) : ℝ) ≤
      credit h G τ ρ (Sum.inl u) := by
  classical
  obtain ⟨⟨ha0, ha1⟩, h2⟩ := cutoff_facts
    (fun t => earlier G τ (targetRanks ρ u v (ρ (Sum.inl u)) t) (Sum.inl u) (Sum.inr v))
    (fun t t' htt => monoA G τ hτ ρ u v (ρ (Sum.inl u)) t t' htt)
  have hgt : ∀ t : Rank, cutoffA G τ ρ u v (ρ (Sum.inl u)) < t →
      earlier G τ (targetRanks ρ u v (ρ (Sum.inl u)) t) (Sum.inl u) (Sum.inr v) := fun t ht => (h2 t).1 ht
  have hW : ∀ t : Rank, cutoffA G τ ρ u v (ρ (Sum.inl u)) < t →
      (G.weight (u,v) : ℝ) * (h t / (h (ρ (Sum.inl u)) + h t)) ≤ credit h G τ ρ (Sum.inl u) := by
    intro t ht
    have hE := hgt t ht
    have hrt := tr_A ρ u v t
    rw [hrt] at hE
    obtain ⟨e, heS, heπ, hprio⟩ := core G τ hτ ρ (Sum.inr v) (Sum.inl u) t
      (fun e => Sum.inl e.1) (fun e => Sum.inr e.2) (by intro e f; simp)
      (fun e => by rw [incident_inr, Sum.inr.injEq]) (fun e => by rw [incident_inl, Sum.inl.injEq])
      (u,v) huv rfl rfl hE
    have heu : e.1 = u := Sum.inl_injective heπ
    have hcr := credit_ge_inl hh G τ ρ u e heS heu
    rw [gain_eq] at hcr
    have e1 : priority h G.weight (Function.update ρ (Sum.inr v) t) (u,v) =
        h (ρ (Sum.inl u)) * ((G.weight (u,v) : ℝ) * (h t / (h (ρ (Sum.inl u)) + h t))) := by
      simp only [priority, Function.update_self]
      rw [Function.update_of_ne Sum.inl_ne_inr]
      ring
    have e2 : priority h G.weight ρ e =
        h (ρ (Sum.inl u)) * (h (ρ (Sum.inr e.2)) / (h (ρ (Sum.inl u)) + h (ρ (Sum.inr e.2))) * (G.weight e : ℝ)) := by
      simp only [priority, heu]
      ring
    rw [e1, e2] at hprio
    exact le_trans (le_of_mul_le_mul_left hprio (hpos hh (ρ (Sum.inl u)))) hcr
  by_cases ha : cutoffA G τ ρ u v (ρ (Sum.inl u)) = 1
  · rw [ha]
    have : gain h (ρ (Sum.inl u)) 1 = 0 := by
      unfold gain; rw [if_neg (ne_of_lt (ρ (Sum.inl u)).2.2), if_pos rfl]
    rw [this, zero_mul]
    exact credit_nonneg hh G τ ρ _
  · have ha1' : cutoffA G τ ρ u v (ρ (Sum.inl u)) < 1 := lt_of_le_of_ne ha1 ha
    rw [gain_eq_real h _ _ (ne_of_lt (ρ (Sum.inl u)).2.2) ha, mul_comm]
    exact lim_bound hh (ρ (Sum.inl u)) _ ha0 ha1' _ _ hW

theorem part_v {h : ℝ → ℝ} (hh : IsScore h) (G : Instance L R)
    (τ : TieRule L R) (hτ : Admissible h G.weight τ)
    (u : L) (v : R) (huv : (u,v) ∈ G.realized) (ρ : Ranks L R) :
    gain h (ρ (Sum.inr v)) (cutoffB G τ ρ u v (ρ (Sum.inr v))) * (G.weight (u,v) : ℝ) ≤
      credit h G τ ρ (Sum.inr v) := by
  classical
  obtain ⟨⟨ha0, ha1⟩, h2⟩ := cutoff_facts
    (fun t => earlier G τ (targetRanks ρ u v t (ρ (Sum.inr v))) (Sum.inr v) (Sum.inl u))
    (fun t t' htt => monoB G τ hτ ρ u v (ρ (Sum.inr v)) t t' htt)
  have hgt : ∀ t : Rank, cutoffB G τ ρ u v (ρ (Sum.inr v)) < t →
      earlier G τ (targetRanks ρ u v t (ρ (Sum.inr v))) (Sum.inr v) (Sum.inl u) := fun t ht => (h2 t).1 ht
  have hW : ∀ t : Rank, cutoffB G τ ρ u v (ρ (Sum.inr v)) < t →
      (G.weight (u,v) : ℝ) * (h t / (h (ρ (Sum.inr v)) + h t)) ≤ credit h G τ ρ (Sum.inr v) := by
    intro t ht
    have hE := hgt t ht
    have hrt := tr_B ρ u v t
    rw [hrt] at hE
    obtain ⟨e, heS, heπ, hprio⟩ := core G τ hτ ρ (Sum.inl u) (Sum.inr v) t
      (fun e => Sum.inr e.2) (fun e => Sum.inl e.1) (by intro e f; simp [and_comm])
      (fun e => by rw [incident_inl, Sum.inl.injEq]) (fun e => by rw [incident_inr, Sum.inr.injEq])
      (u,v) huv rfl rfl hE
    have hev : e.2 = v := Sum.inr_injective heπ
    have hcr := credit_ge_inr hh G τ ρ v e heS hev
    rw [gain_eq] at hcr
    have e1 : priority h G.weight (Function.update ρ (Sum.inl u) t) (u,v) =
        h (ρ (Sum.inr v)) * ((G.weight (u,v) : ℝ) * (h t / (h (ρ (Sum.inr v)) + h t))) := by
      simp only [priority, Function.update_self]
      rw [Function.update_of_ne Sum.inr_ne_inl]
      ring
    have e2 : priority h G.weight ρ e =
        h (ρ (Sum.inr v)) * (h (ρ (Sum.inl e.1)) / (h (ρ (Sum.inr v)) + h (ρ (Sum.inl e.1))) * (G.weight e : ℝ)) := by
      simp only [priority, hev]
      ring
    rw [e1, e2] at hprio
    exact le_trans (le_of_mul_le_mul_left hprio (hpos hh (ρ (Sum.inr v)))) hcr
  by_cases ha : cutoffB G τ ρ u v (ρ (Sum.inr v)) = 1
  · rw [ha]
    have : gain h (ρ (Sum.inr v)) 1 = 0 := by
      unfold gain; rw [if_neg (ne_of_lt (ρ (Sum.inr v)).2.2), if_pos rfl]
    rw [this, zero_mul]
    exact credit_nonneg hh G τ ρ _
  · have ha1' : cutoffB G τ ρ u v (ρ (Sum.inr v)) < 1 := lt_of_le_of_ne ha1 ha
    rw [gain_eq_real h _ _ (ne_of_lt (ρ (Sum.inr v)).2.2) ha, mul_comm]
    exact lim_bound hh (ρ (Sum.inr v)) _ ha0 ha1' _ _ hW

theorem part_sel {h : ℝ → ℝ} (hh : IsScore h) (G : Instance L R)
    (τ : TieRule L R) (u : L) (v : R) (ρ : Ranks L R) (hsel : (u,v) ∈ selected G τ ρ) :
    credit h G τ ρ (Sum.inl u) + credit h G τ ρ (Sum.inr v) = (G.weight (u,v) : ℝ) := by
  classical
  have h1 : credit h G τ ρ (Sum.inl u) =
      gain h (ρ (Sum.inl u)) (ρ (Sum.inr v)) * (G.weight (u,v) : ℝ) := by
    unfold credit
    rw [Finset.sum_eq_single (u,v)]
    · rw [if_pos rfl]
    · intro b hb hne
      have := greedy_disj _ _ b (u,v) hb hsel hne
      rw [if_neg (fun h => this.1 (Sum.inl_injective h).symm), if_neg Sum.inl_ne_inr]
    · intro h; exact absurd hsel h
  have h2 : credit h G τ ρ (Sum.inr v) =
      gain h (ρ (Sum.inr v)) (ρ (Sum.inl u)) * (G.weight (u,v) : ℝ) := by
    unfold credit
    rw [Finset.sum_eq_single (u,v)]
    · rw [if_neg Sum.inr_ne_inl, if_pos rfl]
    · intro b hb hne
      have := greedy_disj _ _ b (u,v) hb hsel hne
      rw [if_neg Sum.inr_ne_inl, if_neg (fun h => this.2 (Sum.inr_injective h).symm)]
    · intro h; exact absurd hsel h
  rw [h1, h2, gain_eq, gain_eq]
  have hx := hpos hh (ρ (Sum.inl u))
  have hy := hpos hh (ρ (Sum.inr v))
  field_simp
  ring

end Sol_HR_cutoff_gain

open HarmonicRanking.Main in
theorem solution
    {L R : Type*} [Fintype L] [Fintype R]
    (h : ℝ → ℝ) (hh : IsScore h) (G : Instance L R)
    (τ : TieRule L R) (hτ : Admissible h G.weight τ)
    (u : L) (v : R) (huv : (u,v) ∈ G.realized) (ρ : Ranks L R) :
    ((u,v) ∉ selected G τ ρ →
      gain h (ρ (Sum.inl u)) (cutoffA G τ ρ u v (ρ (Sum.inl u))) * (G.weight (u,v) : ℝ) ≤
        credit h G τ ρ (Sum.inl u) ∧
      gain h (ρ (Sum.inr v)) (cutoffB G τ ρ u v (ρ (Sum.inr v))) * (G.weight (u,v) : ℝ) ≤
        credit h G τ ρ (Sum.inr v)) ∧
    ((u,v) ∈ selected G τ ρ →
      credit h G τ ρ (Sum.inl u) + credit h G τ ρ (Sum.inr v) = (G.weight (u,v) : ℝ)) :=
  ⟨fun _ => ⟨Sol_HR_cutoff_gain.part_u hh G τ hτ u v huv ρ,
      Sol_HR_cutoff_gain.part_v hh G τ hτ u v huv ρ⟩,
    fun hsel => Sol_HR_cutoff_gain.part_sel hh G τ u v ρ hsel⟩
