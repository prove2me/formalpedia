-- Prove2me | solution 1 for FunctionAlgebras.finite_clones_nu
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:05:28.714388+00:00
-- url     : https://prove2.me/submissions/08f167ae-6ce9-4ceb-8366-781f18455260

import Definitions.hex_53.hex_6d.Def_FunctionAlgebras_defs

/-!
Informal proof (Lau, Thm 8.3.1, finiteness clause).
The map `C ↦ Inv C d` sends clones into the finite type `Set (Set (Fin d → A))`, so it suffices
that it is injective on clones containing a `(d+1)`-ary near-unanimity operation. Let `C, C'`
be such clones with `Inv C d = Inv C' d` and `f ∈ C n`; by symmetry it suffices to show
`f ∈ C' n`.
* `n > 0`: every `R ∈ Inv C' d = Inv C d` is preserved by `f`, so by Baker–Pixley Lemma 3.1
  ((a) ⇒ (c), `interp_of_closed`, copied from the `closure_iff_interpolation` proof) `f` is
  interpolated by `C' n` on every set of at most `d` points. Local interpolation
  (`local_interp`, copied from the `local_interpolation` proof, with the near-unanimity
  operation of `C'`) on `D = univ` gives `p ∈ C' n` equal to `f` everywhere.
* `n = 0`: the relation `R` of constant tuples whose value is the value of a nullary member of
  `C'` is in `Inv C' d` (composition), hence in `Inv C d`, so it contains the constant tuple
  of `f`'s value; as `d > 0`, `f` equals a nullary member of `C'`.
-/

section

universe u

open FunctionAlgebras

theorem nu_eq_of_forall_ne {A : Type u} {d : ℕ} {m : (Fin (d + 1) → A) → A}
    (hnu : IsNearUnanimity m) (v : Fin (d + 1) → A) (l : Fin (d + 1)) (a : A)
    (hv : ∀ i, i ≠ l → v i = a) : m v = a := by
  have : v = Function.update (fun _ => a) l (v l) := by
    funext i
    by_cases hi : i = l
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact hv i hi
  rw [this]; exact hnu l a (v l)

theorem nu_extend {A : Type u} {ι : Type*} {d : ℕ} (m : (Fin (d + 1) → A) → A)
    (hnu : IsNearUnanimity m) (R S : Set (ι → A)) (hS : Preserves m S)
    (hproj : ∀ J : Finset ι, J.card ≤ d → ∀ x ∈ R, ∃ s ∈ S, ∀ j ∈ J, s j = x j) :
    ∀ (k : ℕ) (J : Finset ι), J.card = k → ∀ x ∈ R, ∃ s ∈ S, ∀ j ∈ J, s j = x j := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro J hJ x hx
  by_cases hk : k ≤ d
  · exact hproj J (hJ ▸ hk) x hx
  push Not at hk
  obtain ⟨T, hTJ, hTcard⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ J.card by omega)
  let t : Fin (d + 1) → ι := fun i => ((T.equivFinOfCardEq hTcard).symm i : ι)
  have ht_inj : Function.Injective t := by
    intro a b hab
    exact (T.equivFinOfCardEq hTcard).symm.injective (Subtype.ext hab)
  have htJ : ∀ i, t i ∈ J := fun i => hTJ ((T.equivFinOfCardEq hTcard).symm i).2
  have hs : ∀ i, ∃ s ∈ S, ∀ j ∈ J.erase (t i), s j = x j := by
    intro i
    have hc : (J.erase (t i)).card = k - 1 := by
      rw [Finset.card_erase_of_mem (htJ i), hJ]
    exact ih (k - 1) (by omega) _ hc x hx
  choose s hsS hsx using hs
  refine ⟨fun j => m (fun i => s i j), hS s hsS, ?_⟩
  intro j hj
  by_cases hex : ∃ l, t l = j
  · obtain ⟨l, hl⟩ := hex
    apply nu_eq_of_forall_ne hnu _ l
    intro i hi
    apply hsx i j
    refine Finset.mem_erase.mpr ⟨?_, hj⟩
    intro h
    exact hi (ht_inj (h.symm.trans hl.symm))
  · push Not at hex
    apply nu_eq_of_forall_ne hnu _ 0
    intro i _
    exact hsx i j (Finset.mem_erase.mpr ⟨fun h => hex i h.symm, hj⟩)

theorem local_interp {A : Type u} (C : ∀ n : ℕ, Set ((Fin n → A) → A)) (hC : IsClone C) {d : ℕ}
    (hd : 2 ≤ d) (m : (Fin (d + 1) → A) → A) (hm : m ∈ C (d + 1)) (hnu : IsNearUnanimity m)
    {n : ℕ} (hn : 0 < n) (f : (Fin n → A) → A) (D : Finset (Fin n → A))
    (hloc : ∀ E ⊆ D, E.card ≤ d → Interpolates C f ↑E) :
    Interpolates C f ↑D := by
  classical
  let R : Set (D → A) := {fun x : D => f x}
  let S : Set (D → A) := {s | ∃ p ∈ C n, ∀ x : D, s x = p x}
  have hS : Preserves m S := by
    intro rows hrows
    choose p hpC hp using hrows
    refine ⟨fun y => m (fun j => p j y), hC.2 _ _ m p hm hpC, fun x => ?_⟩
    simp only [hp]
  have hproj : ∀ J : Finset D, J.card ≤ d → ∀ x ∈ R, ∃ s ∈ S, ∀ j ∈ J, s j = x j := by
    intro J hJ x hx
    obtain ⟨p, hpC, hp⟩ := hloc (J.map (Function.Embedding.subtype _))
      (fun y hy => by
        obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
        exact z.2)
      (by rw [Finset.card_map]; exact hJ)
    refine ⟨fun y => p y, ⟨p, hpC, fun _ => rfl⟩, fun j hj => ?_⟩
    have hx' : x = fun y : D => f y := hx
    rw [hx']
    exact hp j (Finset.mem_map_of_mem _ hj)
  obtain ⟨s, ⟨p, hpC, hp⟩, hse⟩ :=
    nu_extend m hnu R S hS hproj _ Finset.univ rfl (fun x : D => f x) rfl
  exact ⟨p, hpC, fun x hx => ((hp ⟨x, hx⟩).symm.trans (hse ⟨x, hx⟩ (Finset.mem_univ _)))⟩


theorem interp_of_closed {A : Type u} (C : ∀ n : ℕ, Set ((Fin n → A) → A)) (hC : IsClone C)
    {n k : ℕ} (hn : 0 < n) (f : (Fin n → A) → A) (D : Set (Fin n → A))
    (h1 : ∀ R ∈ Inv C k, ∀ M : Fin n → Fin k → A, (∀ j, M j ∈ R) →
      (∀ i, (fun j => M j i) ∈ D) → (fun i => f (fun j => M j i)) ∈ R) :
    ∀ E : Finset (Fin n → A), (↑E : Set (Fin n → A)) ⊆ D → E.card ≤ k →
      Interpolates C f ↑E := by
  classical
  intro E hED hEk
  rcases E.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨fun x => x ⟨0, hn⟩, hC.1 n _, by simp⟩
  let col : Fin k → Fin n → A := fun i =>
    if h : (i : ℕ) < E.card then (E.equivFin.symm ⟨i, h⟩ : Fin n → A) else x0
  have hcolE : ∀ i, col i ∈ E := by
    intro i
    simp only [col]
    split_ifs
    · exact (E.equivFin.symm _).2
    · exact hx0
  have hcolsurj : ∀ x ∈ E, ∃ i, col i = x := by
    intro x hx
    refine ⟨⟨E.equivFin ⟨x, hx⟩, by have := (E.equivFin ⟨x, hx⟩).2; omega⟩, ?_⟩
    simp [col]
  let R : Set (Fin k → A) := {r | ∃ g ∈ C n, ∀ i, r i = g (col i)}
  have hR : R ∈ Inv C k := by
    intro m p hp rows hrows
    choose g hgC hg using hrows
    refine ⟨fun x => p (fun j => g j x), hC.2 _ _ p g hp hgC, fun i => ?_⟩
    simp only [hg]
  obtain ⟨g, hgC, hg⟩ := h1 R hR (fun j i => col i j)
    (fun j => ⟨fun x => x j, hC.1 n j, fun _ => rfl⟩) (fun i => hED (hcolE i))
  refine ⟨g, hgC, fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := hcolsurj x hx
  exact (hg i).symm

theorem clone_sub {A : Type u} [Finite A] {d : ℕ} (hd : 2 ≤ d)
    (C C' : ∀ n : ℕ, Set ((Fin n → A) → A)) (hC' : IsClone C')
    (m' : (Fin (d + 1) → A) → A) (hm' : m' ∈ C' (d + 1)) (hnu : IsNearUnanimity m')
    (h : ∀ R, R ∈ Inv C' d → R ∈ Inv C d) (n : ℕ) (f : (Fin n → A) → A) (hf : f ∈ C n) :
    f ∈ C' n := by
  have : Fintype A := Fintype.ofFinite A
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let R : Set (Fin d → A) := {x | ∃ g ∈ C' 0, x = fun _ => g Fin.elim0}
    have hR : R ∈ Inv C' d := by
      intro m p hp rows hrows
      choose g hgC hg using hrows
      refine ⟨fun x => p (fun j => g j x), hC'.2 _ _ p g hp hgC, ?_⟩
      funext i
      simp only [hg]
    have hx : ∀ x y : Fin 0 → A, x = y := fun _ _ => funext fun j => j.elim0
    let rows : Fin 0 → Fin d → A := fun j => j.elim0
    obtain ⟨g, hgC, hg⟩ := h R hR 0 f hf rows (fun j => j.elim0)
    have i0 : Fin d := ⟨0, by omega⟩
    have hfg : f = g := by
      funext x
      calc f x = f (fun j => rows j i0) := congrArg f (hx _ _)
        _ = g Fin.elim0 := congrFun hg i0
        _ = g x := congrArg g (hx _ _)
    exact hfg ▸ hgC
  · obtain ⟨p, hpC, hp⟩ := local_interp C' hC' hd m' hm' hnu hn f Finset.univ
      (fun E _ hE => interp_of_closed C' hC' hn f Set.univ
        (fun R hR M hM _ => h R hR n f hf M hM) E (by simp) hE)
    have hpf : p = f := funext fun x => hp x (by simp)
    exact hpf ▸ hpC

theorem solution {A : Type u} [Finite A] {d : ℕ} (hd : 2 ≤ d) :
    {C : ∀ n : ℕ, Set ((Fin n → A) → A) |
      IsClone C ∧ ∃ m ∈ C (d + 1), IsNearUnanimity m}.Finite := by
  have : Fintype A := Fintype.ofFinite A
  classical
  have : Finite (Set (Fin d → A)) := Finite.of_fintype ((Fin d → A) → Prop)
  have : Fintype (Set (Fin d → A)) := Fintype.ofFinite _
  have : Finite (Set (Set (Fin d → A))) := Finite.of_fintype (Set (Fin d → A) → Prop)
  refine Set.Finite.of_finite_image (f := fun C => Inv C d) (Set.finite_univ.subset (Set.subset_univ _)) ?_
  rintro C ⟨hC, m, hm, hnu⟩ C' ⟨hC', m', hm', hnu'⟩ heq
  have heq' : Inv C d = Inv C' d := heq
  funext n
  ext f
  constructor
  · exact clone_sub hd C C' hC' m' hm' hnu' (fun R hR => by rw [heq']; exact hR) n f
  · exact clone_sub hd C' C hC m hm hnu (fun R hR => by rw [← heq']; exact hR) n f

end
