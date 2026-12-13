-- Prove2me | solution 1 for Barbosa2026PropO.critical_iff
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T19:07:30.981147+00:00
-- url     : https://prove2.me/submissions/b21bf7e7-2bd8-4629-9af1-0a4722aa1d2c

import Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace Barbosa2026PropO
section Theory


private lemma propO_mono_V {α : Type*} {k : ℕ} {V V' : Finset α} {E : Finset (Fin k → α)} (h : V ⊆ V')
    (hO : PropO V E) : PropO V' E := fun r hr => hO r (hr.mono (by exact_mod_cast h))

private lemma propO_mono_E {α : Type*} {k : ℕ} {V : Finset α} {E E' : Finset (Fin k → α)} (h : E ⊆ E')
    (hO : PropO V E) : PropO V E' := fun r hr => by
  obtain ⟨e, he, hc⟩ := hO r hr
  exact ⟨e, h he, hc⟩

/-- Deleting a vertex that lies on no diedge preserves Property O. -/
private lemma propO_erase_isolated {α : Type*} [DecidableEq α] {k : ℕ} {V : Finset α}
    {E : Finset (Fin k → α)} (v : α) (hv : ∀ e ∈ E, ∀ i, e i ≠ v) (hO : PropO V E) :
    PropO (V.erase v) E := by
  intro r hr
  set M := (V.erase v).sup r + 1 with hM
  let r' : α → ℕ := fun x => if x = v then M else r x
  have hr' : Set.InjOn r' V := by
    intro x hx y hy hxy
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · rw [hxv, hyv]
    · exfalso
      have hyE : y ∈ V.erase v := Finset.mem_erase.2 ⟨hyv, hy⟩
      have hle : r y ≤ (V.erase v).sup r := Finset.le_sup hyE
      simp only [r', hxv, hyv, if_true, if_false] at hxy
      omega
    · exfalso
      have hxE : x ∈ V.erase v := Finset.mem_erase.2 ⟨hxv, hx⟩
      have hle : r x ≤ (V.erase v).sup r := Finset.le_sup hxE
      simp only [r', hxv, hyv, if_true, if_false] at hxy
      omega
    · simp only [r', hxv, hyv, if_false] at hxy
      exact hr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hxv, hx⟩))
        (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyv, hy⟩)) hxy
  obtain ⟨e, he, hc⟩ := hO r' hr'
  refine ⟨e, he, ?_⟩
  have : r' ∘ e = r ∘ e := by
    funext i
    simp only [Function.comp, r', if_neg (hv e he i)]
  unfold IsConsistent at hc ⊢
  rwa [this] at hc

/-- The characterization of critical `k`-digraphs used for Remarks 12 and 13: Property O, no
isolated vertices, and removing any diedge destroys Property O. -/
theorem critical_iff_arch {α : Type*} [DecidableEq α] (k : ℕ) (V : Finset α) (E : Finset (Fin k → α)) :
    IsCritical k V E ↔ IsKDigraph k V E ∧ PropO V E ∧ (∀ v ∈ V, ∃ e ∈ E, ∃ i, e i = v) ∧
      ∀ e ∈ E, ¬ PropO V (E.erase e) := by
  constructor
  · rintro ⟨hK, hO, hmin⟩
    refine ⟨hK, hO, ?_, ?_⟩
    · intro v hv
      by_contra hno
      push Not at hno
      have hK' : IsKDigraph k (V.erase v) E :=
        ⟨hK.1, fun e he i => Finset.mem_erase.2 ⟨hno e he i, hK.2.1 e he i⟩, hK.2.2⟩
      have hcard : (V.erase v).card + E.card < V.card + E.card := by
        have := Finset.card_erase_lt_of_mem hv
        omega
      exact hmin (V.erase v) (Finset.erase_subset v V) E (subset_refl E) hK' hcard
        (propO_erase_isolated v hno hO)
    · intro e he hO'
      have hK' : IsKDigraph k V (E.erase e) :=
        ⟨fun x hx => hK.1 x (Finset.mem_of_mem_erase hx),
          fun x hx => hK.2.1 x (Finset.mem_of_mem_erase hx),
          fun x hx y hy => hK.2.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
      have hcard : V.card + (E.erase e).card < V.card + E.card := by
        have := Finset.card_erase_lt_of_mem he
        omega
      exact hmin V (subset_refl V) (E.erase e) (Finset.erase_subset e E) hK' hcard hO'
  · rintro ⟨hK, hO, hcov, hdel⟩
    refine ⟨hK, hO, ?_⟩
    intro V' hV' E' hE' hK' hcard hO'
    by_cases hEE : E' = E
    · subst hEE
      have hlt : V'.card < V.card := by omega
      obtain ⟨v, hvV, hvV'⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.2 ⟨hV', fun h => by rw [h] at hlt; omega⟩)
      obtain ⟨e, he, i, hei⟩ := hcov v hvV
      exact hvV' (hei ▸ hK'.2.1 e he i)
    · obtain ⟨e, heE, heE'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hE', hEE⟩)
      have hsub : E' ⊆ E.erase e := fun x hx =>
        Finset.mem_erase.2 ⟨fun h => heE' (h ▸ hx), hE' hx⟩
      exact hdel e heE (propO_mono_E hsub (propO_mono_V hV' hO'))

end Theory

section Fact7


/-- Fact 7: for `k ≥ 3`, a `k`-digraph with a blocking order does not have Property O. -/
theorem fact_7 {α : Type*} {k : ℕ} (hk : 0 < k) (hk3 : 3 ≤ k) (V : Finset α) (E : Finset (Fin k → α))
    (hV : ∀ e ∈ E, ∀ i, e i ∈ V) (r : α → ℕ) (hb : IsBlocking hk V E r) : ¬ PropO V E := by
  intro hO
  obtain ⟨e, he, hc⟩ := hO r hb.1
  have h01 : (⟨0, hk⟩ : Fin k) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have h1l : (⟨1, by omega⟩ : Fin k) < ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
    simp only [Fin.lt_def]; omega
  have a1 := hc h01
  have a2 := hc h1l
  simp only [Function.comp] at a1 a2
  rcases hb.2 e he with hback | ⟨_, hshort⟩
  · unfold first last at hback
    omega
  · exact hshort (e ⟨1, by omega⟩) (hV e he _) ⟨a1, a2⟩

end Fact7

section Lemma8


/-- Lemma 8: in a critical `k`-digraph every vertex is the first vertex of some diedge and
the last vertex of some diedge. -/
theorem lemma_8 {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k) (V : Finset α) (E : Finset (Fin k → α))
    (hc : IsCritical k V E) :
    ∀ v ∈ V, (∃ e ∈ E, first hk e = v) ∧ (∃ e ∈ E, last hk e = v) := by
  obtain ⟨hK, hO, hcov, hdel⟩ := (critical_iff_arch k V E).1 hc
  intro v hv
  obtain ⟨g, hg, i, hgi⟩ := hcov v hv
  have hng := hdel g hg
  unfold PropO at hng
  push Not at hng
  obtain ⟨r, hr, hnone⟩ := hng
  constructor
  · -- move `v` to the first position
    let r' : α → ℕ := fun x => if x = v then 0 else r x + 1
    have hr' : Set.InjOn r' V := by
      intro x hx y hy hxy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · rw [hxv, hyv]
      · simp only [r', hxv, hyv, if_true, if_false] at hxy; omega
      · simp only [r', hxv, hyv, if_true, if_false] at hxy; omega
      · simp only [r', hxv, hyv, if_false] at hxy
        exact hr hx hy (by omega)
    obtain ⟨e, he, hce⟩ := hO r' hr'
    by_cases hve : ∃ j, e j = v
    · obtain ⟨j, hj⟩ := hve
      refine ⟨e, he, ?_⟩
      by_cases hj0 : j = ⟨0, hk⟩
      · unfold first; rw [← hj0, hj]
      · exfalso
        have hlt : (⟨0, hk⟩ : Fin k) < j := by
          have h0 : (j : ℕ) ≠ 0 := fun h => hj0 (Fin.ext h)
          show 0 < (j : ℕ)
          omega
        have := hce hlt
        simp only [Function.comp, r', hj, if_true] at this
        omega
    · push Not at hve
      exfalso
      have hne : e ≠ g := fun h => hve i (h ▸ hgi)
      refine hnone e (Finset.mem_erase.2 ⟨hne, he⟩) ?_
      intro a b hab
      have := hce hab
      simp only [Function.comp, r', if_neg (hve a), if_neg (hve b)] at this
      simp only [Function.comp]
      omega
  · -- move `v` to the last position
    set M := V.sup r + 1 with hM
    let r' : α → ℕ := fun x => if x = v then M else r x
    have hle : ∀ x ∈ V, r x < M := fun x hx => Nat.lt_succ_of_le (Finset.le_sup hx)
    have hr' : Set.InjOn r' V := by
      intro x hx y hy hxy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · rw [hxv, hyv]
      · simp only [r', hxv, hyv, if_true, if_false] at hxy; have := hle y hy; omega
      · simp only [r', hxv, hyv, if_true, if_false] at hxy; have := hle x hx; omega
      · simp only [r', hxv, hyv, if_false] at hxy
        exact hr hx hy hxy
    obtain ⟨e, he, hce⟩ := hO r' hr'
    by_cases hve : ∃ j, e j = v
    · obtain ⟨j, hj⟩ := hve
      refine ⟨e, he, ?_⟩
      by_cases hjl : j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
      · unfold last; rw [← hjl, hj]
      · exfalso
        have hlt : j < (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) := by
          have h0 : (j : ℕ) ≠ k - 1 := fun h => hjl (Fin.ext h)
          have := j.isLt
          show (j : ℕ) < k - 1
          omega
        have h1 := hce hlt
        simp only [Function.comp, r', hj, if_true] at h1
        have hmem := hK.2.1 e he ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
        by_cases hlv : e ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = v
        · rw [if_pos hlv] at h1; omega
        · rw [if_neg hlv] at h1; have := hle _ hmem; omega
    · push Not at hve
      exfalso
      have hne : e ≠ g := fun h => hve i (h ▸ hgi)
      refine hnone e (Finset.mem_erase.2 ⟨hne, he⟩) ?_
      intro a b hab
      have := hce hab
      simp only [Function.comp, r', if_neg (hve a), if_neg (hve b)] at this
      simpa only [Function.comp] using this

end Lemma8

section Theorem3


/-- A functional digraph `x ↦ f x` (defined on `D ⊆ S`, no loops, staying in `S`) has, for any
prescribed `y ∈ S`, an order of `S` starting at `y` in which every arc is backward or goes to
the next rank. -/
private lemma func_blocking {α : Type*} [DecidableEq α] (f : α → α) :
    ∀ n : ℕ, ∀ S D : Finset α, S.card = n → D ⊆ S → (∀ x ∈ D, f x ∈ S ∧ f x ≠ x) →
      ∀ y ∈ S, ∃ r : α → ℕ, Set.InjOn r S ∧ (∀ x ∈ S, r y ≤ r x) ∧
        ∀ x ∈ D, r (f x) < r x ∨ r (f x) = r x + 1 := by
  intro n
  induction n with
  | zero =>
    intro S D hS _ _ y hy
    rw [Finset.card_eq_zero] at hS
    simp [hS] at hy
  | succ n ih =>
    intro S D hS hDS hf y hy
    set S' := S.erase y with hS'
    have hS'c : S'.card = n := by rw [Finset.card_erase_of_mem hy, hS]; rfl
    by_cases hne : S'.Nonempty
    · -- the next vertex: `f y` if `y` has an arc, otherwise any vertex of `S'`
      obtain ⟨y', hy', hy'f⟩ : ∃ y' ∈ S', y ∈ D → f y = y' := by
        by_cases hyD : y ∈ D
        · obtain ⟨h1, h2⟩ := hf y hyD
          exact ⟨f y, Finset.mem_erase.2 ⟨h2, h1⟩, fun _ => rfl⟩
        · obtain ⟨z, hz⟩ := hne
          exact ⟨z, hz, fun h => absurd h hyD⟩
      set D' := (D.erase y).filter (fun x => f x ≠ y) with hD'
      have hD'S : D' ⊆ S' := by
        intro x hx
        rw [hD', Finset.mem_filter, Finset.mem_erase] at hx
        exact Finset.mem_erase.2 ⟨hx.1.1, hDS hx.1.2⟩
      have hf' : ∀ x ∈ D', f x ∈ S' ∧ f x ≠ x := by
        intro x hx
        rw [hD', Finset.mem_filter, Finset.mem_erase] at hx
        exact ⟨Finset.mem_erase.2 ⟨hx.2, (hf x hx.1.2).1⟩, (hf x hx.1.2).2⟩
      obtain ⟨r', hinj, hmin, harc⟩ := ih S' D' hS'c hD'S hf' y' hy'
      refine ⟨fun x => if x = y then r' y' else r' x + 1, ?_, ?_, ?_⟩
      · intro x hx z hz hxz
        simp only at hxz
        by_cases hxy : x = y <;> by_cases hzy : z = y
        · rw [hxy, hzy]
        · exfalso
          rw [if_pos hxy, if_neg hzy] at hxz
          have := hmin z (Finset.mem_erase.2 ⟨hzy, hz⟩)
          omega
        · exfalso
          rw [if_neg hxy, if_pos hzy] at hxz
          have := hmin x (Finset.mem_erase.2 ⟨hxy, hx⟩)
          omega
        · rw [if_neg hxy, if_neg hzy] at hxz
          exact hinj (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hxy, hx⟩))
            (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hzy, hz⟩)) (by omega)
      · intro x hx
        simp only [if_true]
        by_cases hxy : x = y
        · rw [if_pos hxy]
        · rw [if_neg hxy]
          have := hmin x (Finset.mem_erase.2 ⟨hxy, hx⟩)
          omega
      · intro x hx
        simp only
        by_cases hxy : x = y
        · subst hxy
          have hfy := hy'f hx
          have hfyne : f x ≠ x := (hf x hx).2
          rw [if_pos rfl, if_neg hfyne, hfy]
          right; rfl
        · rw [if_neg hxy]
          by_cases hfxy : f x = y
          · rw [if_pos hfxy]
            left
            have := hmin x (Finset.mem_erase.2 ⟨hxy, hDS hx⟩)
            omega
          · rw [if_neg hfxy]
            have hxD' : x ∈ D' := by
              rw [hD', Finset.mem_filter, Finset.mem_erase]
              exact ⟨⟨hxy, hx⟩, hfxy⟩
            rcases harc x hxD' with h | h
            · left; omega
            · right; omega
    · -- `S = {y}`
      have hS1 : S' = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      refine ⟨fun _ => 0, ?_, fun _ _ => le_refl 0, ?_⟩
      · intro x hx z hz _
        have hx' : x = y := by
          by_contra h
          have : x ∈ S' := Finset.mem_erase.2 ⟨h, hx⟩
          rw [hS1] at this
          exact Finset.notMem_empty x this
        have hz' : z = y := by
          by_contra h
          have : z ∈ S' := Finset.mem_erase.2 ⟨h, hz⟩
          rw [hS1] at this
          exact Finset.notMem_empty z this
        rw [hx', hz']
      · intro x hx
        exfalso
        have hmem : ∀ w ∈ S, w = y := by
          intro w hw
          by_contra h
          have : w ∈ S' := Finset.mem_erase.2 ⟨h, hw⟩
          rw [hS1] at this
          exact Finset.notMem_empty w this
        obtain ⟨h1, h2⟩ := hf x hx
        exact h2 ((hmem _ h1).trans (hmem x (hDS hx)).symm)

/-- Lemma 8 packaged as a choice of a diedge starting at each vertex. -/
private lemma choose_first {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k) {V : Finset α} {E : Finset (Fin k → α)}
    (hc : IsCritical k V E) :
    ∃ c : α → Fin k → α, ∀ v ∈ V, c v ∈ E ∧ first hk (c v) = v := by
  have h : ∀ v : α, ∃ e : Fin k → α, v ∈ V → e ∈ E ∧ first hk e = v := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨e, he, hfe⟩ := (lemma_8 hk V E hc v hv).1
      exact ⟨e, fun _ => ⟨he, hfe⟩⟩
    · exact ⟨fun _ => v, fun h => absurd h hv⟩
  choose c hc using h
  exact ⟨c, hc⟩

/-- Corollary 9: every critical `k`-digraph satisfies `|E| ≥ |V|`. -/
theorem corollary_9 {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k) (V : Finset α) (E : Finset (Fin k → α))
    (hc : IsCritical k V E) : V.card ≤ E.card := by
  obtain ⟨c, hcE⟩ := choose_first hk hc
  have hinj : Set.InjOn c V := by
    intro x hx y hy hxy
    rw [← (hcE x hx).2, ← (hcE y hy).2, hxy]
  calc V.card = (V.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ E.card := Finset.card_le_card (fun e he => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
        exact (hcE v hv).1)

/-- Theorem 3: for `k ≥ 3`, every critical `k`-digraph has at least `|V| + 2` diedges. -/
theorem theorem_3 {α : Type*} [DecidableEq α] {k : ℕ} (hk3 : 3 ≤ k) (V : Finset α) (E : Finset (Fin k → α))
    (hc : IsCritical k V E) : V.card + 2 ≤ E.card := by
  have hk : 0 < k := by omega
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hcE⟩ := choose_first hk hc
  have hK := hc.1
  have hO := hc.2.1
  have hinj : Set.InjOn c V := by
    intro x hx y hy hxy
    rw [← (hcE x hx).2, ← (hcE y hy).2, hxy]
  set T := V.image c with hT
  have hTE : T ⊆ E := fun e he => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    exact (hcE v hv).1
  have hTc : T.card = V.card := Finset.card_image_of_injOn hinj
  have hrest : (E \ T).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hTE]; omega
  -- `V` is nonempty
  have hVne : V.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨e, he, _⟩ := hO (fun _ => 0) (by rw [h]; simp)
    have := hK.2.1 e he ⟨0, hk⟩
    rw [h] at this
    exact Finset.notMem_empty _ this
  -- the first vertex of the order
  obtain ⟨y, hyV, hy⟩ : ∃ y ∈ V, ∀ e ∈ E \ T, last hk e = y := by
    by_cases hne : (E \ T).Nonempty
    · obtain ⟨e0, he0⟩ := hne
      refine ⟨last hk e0, hK.2.1 e0 (Finset.mem_sdiff.1 he0).1 _, fun e he => ?_⟩
      rw [Finset.card_le_one.1 hrest e he e0 he0]
    · obtain ⟨v, hv⟩ := hVne
      refine ⟨v, hv, fun e he => absurd ⟨e, he⟩ hne⟩
  have hfl : ∀ e ∈ E, first hk e ≠ last hk e := by
    intro e he h
    have := hK.1 e he h
    simp only [Fin.mk.injEq] at this
    omega
  obtain ⟨r, hr, hmin, harc⟩ := func_blocking (fun x => last hk (c x)) V.card V V rfl
    (subset_refl V) (fun x hx => ⟨hK.2.1 _ (hcE x hx).1 _, fun h => by
      have := hfl (c x) (hcE x hx).1
      rw [(hcE x hx).2] at this
      exact this h.symm⟩) y hyV
  refine fact_7 hk hk3 V E hK.2.1 r ⟨hr, fun e he => ?_⟩ hO
  by_cases heT : e ∈ T
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 heT
    rw [(hcE v hv).2]
    rcases harc v hv with h | h
    · left; exact h
    · right
      refine ⟨by omega, fun x _ hx => by omega⟩
  · left
    have hly := hy e (Finset.mem_sdiff.2 ⟨he, heT⟩)
    have hfV := hK.2.1 e he ⟨0, hk⟩
    have hle := hmin _ hfV
    rw [hly]
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have := hr (Finset.mem_coe.2 hyV) (Finset.mem_coe.2 hfV) h
      exact hfl e he (by unfold first; rw [← this, ← hly])

/-- Lemma 10: for `k ≥ 3`, every critical `k`-digraph has at least `|V| + 1` diedges. -/
theorem lemma_10 {α : Type*} [DecidableEq α] {k : ℕ} (hk3 : 3 ≤ k) (V : Finset α) (E : Finset (Fin k → α))
    (hc : IsCritical k V E) : V.card + 1 ≤ E.card := by
  have := theorem_3 hk3 V E hc
  omega

end Theorem3

section Concrete

private theorem cons3 {β : Type*} (r : β → ℕ) (a b c : β) :
    IsConsistent r ![a, b, c] ↔ r a < r b ∧ r b < r c := by
  unfold IsConsistent
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    · exact h1
    · exact h2

private lemma not_propO_of {n : ℕ} (E : Finset (Fin 3 → Fin n)) (r : Fin n → ℕ)
    (hr : Function.Injective r) (h : ∀ e ∈ E, ¬ (r (e 0) < r (e 1) ∧ r (e 1) < r (e 2))) :
    ¬ PropO (Finset.univ : Finset (Fin n)) E := by
  intro hO
  obtain ⟨e, he, hc⟩ := hO r (hr.injOn)
  exact h e he ⟨hc (show (0 : Fin 3) < 1 by decide), hc (show (1 : Fin 3) < 2 by decide)⟩


private lemma prop11_kd : IsKDigraph 3 (Finset.univ : Finset (Fin 7)) prop11Digraph := by
  refine ⟨?_, fun _ _ _ => Finset.mem_univ _, ?_⟩
  · set_option maxRecDepth 100000 in decide
  · set_option maxRecDepth 100000 in decide

private lemma prop11_propO : PropO (Finset.univ : Finset (Fin 7)) prop11Digraph := by
  intro r hr
  have hne : ∀ i j : Fin 7, i ≠ j → r i ≠ r j := fun i j hij h =>
    hij (hr (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) h)
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with c1 | c1
  · rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with c2 | c2
    · rcases lt_or_gt_of_ne (hne 0 3 (by decide)) with c3 | c3
      · rcases lt_or_gt_of_ne (hne 0 4 (by decide)) with c4 | c4
        · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c5 | c5
          · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c6 | c6
            · exact ⟨![0, 1, 2], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c7 | c7
              · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c8 | c8
                · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with c9 | c9
                · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c10 | c10
                  · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c11 | c11
                    · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                    · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c12 | c12
          · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c13 | c13
            · exact ⟨![0, 1, 2], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c14 | c14
        · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c15 | c15
          · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c16 | c16
            · exact ⟨![0, 1, 2], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
    · rcases lt_or_gt_of_ne (hne 0 3 (by decide)) with c17 | c17
      · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c18 | c18
        · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c19 | c19
          · exact ⟨![2, 0, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 0 4 (by decide)) with c20 | c20
        · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c21 | c21
          · exact ⟨![2, 0, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c22 | c22
          · exact ⟨![2, 0, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
  · rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with c23 | c23
    · rcases lt_or_gt_of_ne (hne 0 3 (by decide)) with c24 | c24
      · exact ⟨![1, 0, 3], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c25 | c25
        · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c26 | c26
          · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c27 | c27
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c28 | c28
              · rcases lt_or_gt_of_ne (hne 3 4 (by decide)) with c29 | c29
                · exact ⟨![1, 3, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![4, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c30 | c30
              · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c31 | c31
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c32 | c32
              · rcases lt_or_gt_of_ne (hne 3 4 (by decide)) with c33 | c33
                · exact ⟨![1, 3, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![4, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c34 | c34
              · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
    · rcases lt_or_gt_of_ne (hne 0 3 (by decide)) with c35 | c35
      · exact ⟨![1, 0, 3], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 0 4 (by decide)) with c36 | c36
        · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c37 | c37
          · exact ⟨![2, 0, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c38 | c38
            · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c39 | c39
              · exact ⟨![1, 3, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c40 | c40
                · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c41 | c41
              · exact ⟨![1, 3, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c42 | c42
                · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c43 | c43
          · exact ⟨![2, 0, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c44 | c44
            · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c45 | c45
              · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with c46 | c46
                · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c47 | c47
                  · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c48 | c48
                    · rcases lt_or_gt_of_ne (hne 3 4 (by decide)) with c49 | c49
                      · exact ⟨![1, 3, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                      · exact ⟨![4, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                    · rcases lt_or_gt_of_ne (hne 3 4 (by decide)) with c50 | c50
                      · exact ⟨![1, 3, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                      · exact ⟨![4, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![4, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c51 | c51
                · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c52 | c52
                  · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c53 | c53
                  · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c54 | c54
              · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c55 | c55
                · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c56 | c56
                  · rcases lt_or_gt_of_ne (hne 3 4 (by decide)) with c57 | c57
                    · exact ⟨![1, 3, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                    · exact ⟨![4, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with c58 | c58
                · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c59 | c59
                  · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c60 | c60
                  · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩

private lemma prop11_del : ∀ e ∈ prop11Digraph, ¬ PropO (Finset.univ : Finset (Fin 7)) (prop11Digraph.erase e) := by
  intro e he
  simp only [prop11Digraph, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_propO_of _ ![0, 1, 3, 4, 2, 5, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![0, 2, 1, 4, 3, 5, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![0, 6, 3, 1, 2, 4, 5] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![4, 6, 0, 1, 2, 3, 5] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![1, 2, 0, 4, 3, 5, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![1, 0, 3, 4, 2, 5, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![5, 0, 1, 2, 3, 4, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![5, 0, 1, 3, 2, 4, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![5, 2, 0, 1, 3, 4, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![6, 5, 0, 1, 2, 3, 4] (by decide)
      (by set_option maxRecDepth 100000 in decide)

private lemma prop11_critical : IsCritical 3 (Finset.univ : Finset (Fin 7)) prop11Digraph :=
  (critical_iff_arch 3 _ _).2 ⟨prop11_kd, prop11_propO, by decide, prop11_del⟩


private lemma kklmt_kd : IsKDigraph 3 (Finset.univ : Finset (Fin 8)) kklmtDigraph := by
  refine ⟨?_, fun _ _ _ => Finset.mem_univ _, ?_⟩
  · set_option maxRecDepth 100000 in decide
  · set_option maxRecDepth 100000 in decide

private lemma kklmt_propO : PropO (Finset.univ : Finset (Fin 8)) kklmtDigraph := by
  intro r hr
  have hne : ∀ i j : Fin 8, i ≠ j → r i ≠ r j := fun i j hij h =>
    hij (hr (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) h)
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with c1 | c1
  · rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with c2 | c2
    · rcases lt_or_gt_of_ne (hne 0 3 (by decide)) with c3 | c3
      · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c4 | c4
        · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c5 | c5
          · exact ⟨![0, 1, 2], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c6 | c6
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c7 | c7
              · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c8 | c8
                · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c9 | c9
                · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c10 | c10
              · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c11 | c11
                · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c12 | c12
        · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c13 | c13
          · exact ⟨![0, 1, 2], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c14 | c14
            · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c15 | c15
              · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
    · rcases lt_or_gt_of_ne (hne 0 3 (by decide)) with c16 | c16
      · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c17 | c17
        · exact ⟨![2, 0, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c18 | c18
        · exact ⟨![2, 0, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · exact ⟨![5, 0, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
  · rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with c19 | c19
    · rcases lt_or_gt_of_ne (hne 0 3 (by decide)) with c20 | c20
      · exact ⟨![1, 0, 3], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c21 | c21
        · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c22 | c22
          · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c23 | c23
            · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c24 | c24
              · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 3 7 (by decide)) with c25 | c25
                · exact ⟨![1, 3, 7], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![7, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c26 | c26
            · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c27 | c27
          · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c28 | c28
            · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c29 | c29
              · exact ⟨![0, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 3 7 (by decide)) with c30 | c30
                · exact ⟨![1, 3, 7], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![7, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c31 | c31
            · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
    · rcases lt_or_gt_of_ne (hne 0 3 (by decide)) with c32 | c32
      · exact ⟨![1, 0, 3], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 0 5 (by decide)) with c33 | c33
        · exact ⟨![2, 0, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c34 | c34
          · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c35 | c35
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c36 | c36
              · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c37 | c37
                · rcases lt_or_gt_of_ne (hne 3 7 (by decide)) with c38 | c38
                  · exact ⟨![1, 3, 7], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![7, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · rcases lt_or_gt_of_ne (hne 3 7 (by decide)) with c39 | c39
                  · exact ⟨![1, 3, 7], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![7, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c40 | c40
              · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c41 | c41
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c42 | c42
              · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c43 | c43
                · rcases lt_or_gt_of_ne (hne 3 7 (by decide)) with c44 | c44
                  · exact ⟨![1, 3, 7], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![7, 3, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 1 6 (by decide)) with c45 | c45
              · exact ⟨![3, 1, 6], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![6, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩

private lemma kklmt_del : ∀ e ∈ kklmtDigraph, ¬ PropO (Finset.univ : Finset (Fin 8)) (kklmtDigraph.erase e) := by
  intro e he
  simp only [kklmtDigraph, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_propO_of _ ![0, 1, 3, 7, 2, 4, 5, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![0, 2, 1, 7, 3, 4, 5, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![0, 6, 3, 1, 2, 4, 5, 7] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![4, 6, 0, 1, 2, 3, 5, 7] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![1, 2, 0, 7, 3, 4, 5, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![1, 0, 3, 7, 2, 4, 5, 6] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![5, 0, 1, 2, 3, 4, 6, 7] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![7, 0, 1, 6, 2, 3, 4, 5] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![5, 2, 0, 1, 3, 4, 6, 7] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![6, 5, 0, 1, 2, 3, 4, 7] (by decide)
      (by set_option maxRecDepth 100000 in decide)

private lemma kklmt_critical : IsCritical 3 (Finset.univ : Finset (Fin 8)) kklmtDigraph :=
  (critical_iff_arch 3 _ _).2 ⟨kklmt_kd, kklmt_propO, by decide, kklmt_del⟩


private lemma control_kd : IsKDigraph 3 (Finset.univ : Finset (Fin 6)) controlDigraph := by
  refine ⟨?_, fun _ _ _ => Finset.mem_univ _, ?_⟩
  · set_option maxRecDepth 100000 in decide
  · set_option maxRecDepth 100000 in decide

private lemma control_propO : PropO (Finset.univ : Finset (Fin 6)) controlDigraph := by
  intro r hr
  have hne : ∀ i j : Fin 6, i ≠ j → r i ≠ r j := fun i j hij h =>
    hij (hr (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) h)
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with c1 | c1
  · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c2 | c2
    · exact ⟨![0, 1, 2], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
    · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c3 | c3
      · exact ⟨![0, 1, 3], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with c4 | c4
        · rcases lt_or_gt_of_ne (hne 1 5 (by decide)) with c5 | c5
          · rcases lt_or_gt_of_ne (hne 2 3 (by decide)) with c6 | c6
            · exact ⟨![2, 3, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![3, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 2 3 (by decide)) with c7 | c7
            · exact ⟨![2, 3, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![3, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · rcases lt_or_gt_of_ne (hne 1 5 (by decide)) with c8 | c8
          · rcases lt_or_gt_of_ne (hne 2 3 (by decide)) with c9 | c9
            · exact ⟨![2, 3, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c10 | c10
              · exact ⟨![3, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · rcases lt_or_gt_of_ne (hne 2 3 (by decide)) with c11 | c11
            · exact ⟨![2, 3, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c12 | c12
              · exact ⟨![3, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![4, 2, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
  · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with c13 | c13
    · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c14 | c14
      · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with c15 | c15
        · rcases lt_or_gt_of_ne (hne 1 5 (by decide)) with c16 | c16
          · rcases lt_or_gt_of_ne (hne 2 3 (by decide)) with c17 | c17
            · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c18 | c18
              · rcases lt_or_gt_of_ne (hne 3 4 (by decide)) with c19 | c19
                · rcases lt_or_gt_of_ne (hne 4 5 (by decide)) with c20 | c20
                  · exact ⟨![3, 4, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![1, 5, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![1, 4, 3], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![1, 4, 3], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c21 | c21
              · exact ⟨![3, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · rcases lt_or_gt_of_ne (hne 3 4 (by decide)) with c22 | c22
                · rcases lt_or_gt_of_ne (hne 4 5 (by decide)) with c23 | c23
                  · exact ⟨![3, 4, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                  · exact ⟨![1, 5, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
                · exact ⟨![1, 4, 3], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · exact ⟨![4, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with c24 | c24
        · rcases lt_or_gt_of_ne (hne 1 5 (by decide)) with c25 | c25
          · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with c26 | c26
            · exact ⟨![3, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · rcases lt_or_gt_of_ne (hne 4 5 (by decide)) with c27 | c27
              · exact ⟨![3, 4, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![1, 5, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · exact ⟨![4, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
    · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with c28 | c28
      · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with c29 | c29
        · rcases lt_or_gt_of_ne (hne 1 5 (by decide)) with c30 | c30
          · rcases lt_or_gt_of_ne (hne 3 4 (by decide)) with c31 | c31
            · rcases lt_or_gt_of_ne (hne 4 5 (by decide)) with c32 | c32
              · exact ⟨![3, 4, 5], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
              · exact ⟨![1, 5, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![1, 4, 3], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · exact ⟨![4, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
      · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with c33 | c33
        · rcases lt_or_gt_of_ne (hne 1 5 (by decide)) with c34 | c34
          · rcases lt_or_gt_of_ne (hne 2 3 (by decide)) with c35 | c35
            · exact ⟨![2, 3, 1], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
            · exact ⟨![3, 2, 4], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
          · exact ⟨![5, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩
        · exact ⟨![4, 1, 0], by decide, (cons3 r _ _ _).2 ⟨by omega, by omega⟩⟩

private lemma control_del : ∀ e ∈ controlDigraph, ¬ PropO (Finset.univ : Finset (Fin 6)) (controlDigraph.erase e) := by
  intro e he
  simp only [controlDigraph, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_propO_of _ ![0, 3, 5, 1, 4, 2] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![0, 3, 1, 4, 2, 5] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![0, 4, 1, 2, 5, 3] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![0, 4, 2, 1, 5, 3] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![1, 0, 2, 3, 4, 5] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![0, 5, 4, 1, 3, 2] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![1, 0, 2, 3, 5, 4] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![1, 0, 2, 4, 3, 5] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![3, 2, 0, 4, 1, 5] (by decide)
      (by set_option maxRecDepth 100000 in decide)
  · exact not_propO_of _ ![3, 2, 0, 4, 5, 1] (by decide)
      (by set_option maxRecDepth 100000 in decide)

private lemma control_critical : IsCritical 3 (Finset.univ : Finset (Fin 6)) controlDigraph :=
  (critical_iff_arch 3 _ _).2 ⟨control_kd, control_propO, by decide, control_del⟩


/-- Proposition 11: the 7-vertex 3-digraph is a 3-digraph with 10 diedges and Property O. -/
theorem proposition_11 : IsKDigraph 3 (Finset.univ : Finset (Fin 7)) prop11Digraph ∧
    PropO (Finset.univ : Finset (Fin 7)) prop11Digraph ∧ prop11Digraph.card = 10 :=
  ⟨prop11_kd, prop11_propO, by decide⟩

/-- `f(3) ≤ 10` (Proposition 11). -/
theorem f3_le_10 : fO 3 ≤ 10 :=
  Nat.sInf_le ⟨7, prop11Digraph, prop11_kd, prop11_propO, by decide⟩

/-- Remark 12: the 3-digraph of Proposition 11 is critical. -/
theorem remark_12 : IsCritical 3 (Finset.univ : Finset (Fin 7)) prop11Digraph :=
  prop11_critical

/-- Remark 13: the 8-vertex construction is critical and has `|E| = |V| + 2`, so Theorem 3 is
best possible for `k = 3`. -/
theorem remark_13 : IsCritical 3 (Finset.univ : Finset (Fin 8)) kklmtDigraph ∧
    kklmtDigraph.card = (Finset.univ : Finset (Fin 8)).card + 2 :=
  ⟨kklmt_critical, by decide⟩

/-- Section 5.3: the 6-vertex example of the control run is critical, has Property O and
10 diedges. -/
theorem control_example : IsCritical 3 (Finset.univ : Finset (Fin 6)) controlDigraph ∧
    controlDigraph.card = 10 :=
  ⟨control_critical, by decide⟩

end Concrete

section Reduction

/-- Every `k`-digraph with Property O contains a critical subdigraph (Section 2). -/
theorem critical_subdigraph_exists {α : Type*} [DecidableEq α] (k : ℕ) (V : Finset α)
    (E : Finset (Fin k → α)) (hK : IsKDigraph k V E) (hO : PropO V E) :
    ∃ V' ⊆ V, ∃ E' ⊆ E, IsCritical k V' E' := by
  induction h : V.card + E.card using Nat.strong_induction_on generalizing V E with
  | _ n ih =>
  by_cases hc : IsCritical k V E
  · exact ⟨V, subset_refl _, E, subset_refl _, hc⟩
  · have hsub : ∃ V' ⊆ V, ∃ E' ⊆ E, IsKDigraph k V' E' ∧
        V'.card + E'.card < V.card + E.card ∧ PropO V' E' := by
      unfold IsCritical at hc
      push Not at hc
      obtain ⟨V', hV', E', hE', hK', hlt, hO'⟩ := hc hK hO
      exact ⟨V', hV', E', hE', hK', hlt, hO'⟩
    obtain ⟨V', hV', E', hE', hK', hlt, hO'⟩ := hsub
    obtain ⟨V'', hV'', E'', hE'', hc''⟩ := ih _ (h ▸ hlt) V' E' hK' hO' rfl
    exact ⟨V'', hV''.trans hV', E'', hE''.trans hE', hc''⟩

/-- The reduction of Section 5.1 (with Theorem 3): if no 3-digraph on `[7]` with at most 9
diedges has Property O (the computer-assisted statement checked by Program B), then
`f(3) ≥ 10`. -/
theorem lower_bound_reduction
    (hsearch : ∀ E : Finset (Fin 3 → Fin 7), IsKDigraph 3 Finset.univ E → E.card ≤ 9 →
      ¬ PropO Finset.univ E) :
    10 ≤ fO 3 := by
  unfold fO
  refine le_csInf ⟨10, 7, prop11Digraph, (proposition_11).1, (proposition_11).2.1,
    (proposition_11).2.2⟩ ?_
  rintro m ⟨n, E, hK, hO, rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨V', -, E', hE', hc⟩ := critical_subdigraph_exists 3 Finset.univ E hK hO
  have hE'9 : E'.card ≤ 9 := by have := Finset.card_le_card hE'; omega
  have hV'7 : V'.card ≤ 7 := by have := theorem_3 (le_refl 3) V' E' hc; omega
  -- an injection of `V'` into `Fin 7`
  let φ : Fin n → Fin 7 := fun x =>
    if hx : x ∈ V' then Fin.castLE hV'7 (V'.equivFin ⟨x, hx⟩) else 0
  have hφ : Set.InjOn φ V' := by
    intro x hx y hy hxy
    simp only [φ, dif_pos (Finset.mem_coe.1 hx), dif_pos (Finset.mem_coe.1 hy)] at hxy
    have := V'.equivFin.injective (Fin.castLE_injective hV'7 hxy)
    exact congrArg Subtype.val this
  obtain ⟨hKinj, hKV, hKset⟩ := hc.1
  set E'' := E'.image (fun e => φ ∘ e) with hE''
  apply hsearch E'' ⟨?_, fun _ _ _ => Finset.mem_univ _, ?_⟩
    ((Finset.card_image_le).trans hE'9)
  · intro r hr
    obtain ⟨e, he, hce⟩ := hc.2.1 (r ∘ φ) (fun x hx y hy hxy => hφ hx hy
      (hr (Finset.mem_coe.2 (Finset.mem_univ _)) (Finset.mem_coe.2 (Finset.mem_univ _)) hxy))
    exact ⟨φ ∘ e, Finset.mem_image.2 ⟨e, he, rfl⟩, hce⟩
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    intro i j hij
    exact hKinj e0 he0 (hφ (Finset.mem_coe.2 (hKV e0 he0 i))
      (Finset.mem_coe.2 (hKV e0 he0 j)) hij)
  · intro e he e' he' himg
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 he'
    have key : ∀ a ∈ E', ∀ b ∈ E', Finset.univ.image (φ ∘ a) = Finset.univ.image (φ ∘ b) →
        Finset.univ.image a ⊆ Finset.univ.image b := by
      intro a ha b hb hab z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      have : (φ ∘ a) i ∈ Finset.univ.image (φ ∘ b) := by
        rw [← hab]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
      have := hφ (Finset.mem_coe.2 (hKV b hb j)) (Finset.mem_coe.2 (hKV a ha i)) hj
      rw [← this]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have := hKset e0 he0 e1 he1 (Finset.Subset.antisymm (key e0 he0 e1 he1 himg)
      (key e1 he1 e0 he0 himg.symm))
    rw [this]

end Reduction

section KTwo

private theorem cons2 {β : Type*} (r : β → ℕ) (a b : β) :
    IsConsistent r ![a, b] ↔ r a < r b := by
  unfold IsConsistent
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · intro h
    exact h 0
  · intro h i
    fin_cases i
    exact h

private def triangle : Finset (Fin 2 → Fin 3) := {![0, 1], ![1, 2], ![2, 0]}

private lemma triangle_kd : IsKDigraph 2 (Finset.univ : Finset (Fin 3)) triangle := by
  refine ⟨?_, fun _ _ _ => Finset.mem_univ _, ?_⟩
  · decide
  · decide

private lemma triangle_propO : PropO (Finset.univ : Finset (Fin 3)) triangle := by
  intro r hr
  have hne : ∀ i j : Fin 3, i ≠ j → r i ≠ r j := fun i j hij h =>
    hij (hr (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) h)
  have h01 := hne 0 1 (by decide)
  have h12 := hne 1 2 (by decide)
  have h02 := hne 0 2 (by decide)
  rcases lt_or_gt_of_ne h01 with c | c
  · exact ⟨![0, 1], by decide, (cons2 r _ _).2 c⟩
  · rcases lt_or_gt_of_ne h12 with d | d
    · exact ⟨![1, 2], by decide, (cons2 r _ _).2 d⟩
    · exact ⟨![2, 0], by decide, (cons2 r _ _).2 (by omega)⟩

/-- Any 2-digraph with at most two diedges lacks Property O. -/
private lemma two_edges_not_propO (n : ℕ) (E : Finset (Fin 2 → Fin n))
    (hK : IsKDigraph 2 Finset.univ E) (hE : E.card ≤ 2) : ¬ PropO Finset.univ E := by
  intro hO
  -- out-degree and depth
  let c : Fin n → ℕ := fun y => (E.filter (fun e => e 0 = y)).card
  let h : Fin n → ℕ := fun x => ∑ e ∈ E.filter (fun e => e 0 = x), (1 + c (e 1))
  have hfl : ∀ e ∈ E, e 0 ≠ e 1 := fun e he h01 => by
    have := hK.1 e he h01; exact absurd this (by decide)
  -- the key fact: an arc out of the head of an arc ends at a sink
  have hsink : ∀ e ∈ E, ∀ e' ∈ E, e' 0 = e 1 → c (e' 1) = 0 := by
    intro e he e' he' h1
    have hee' : e ≠ e' := fun hh => hfl e he (by rw [hh] at h1 ⊢; rw [← h1])
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e'' he'' h2
    by_cases h3 : e'' = e
    · rw [h3] at h2
      -- `e` and `e'` have the same underlying set
      have hset : Finset.univ.image e = Finset.univ.image e' := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact ⟨1, by simpa using h2.symm⟩
          · exact ⟨0, by simpa using h1⟩
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact ⟨1, by simpa using h1.symm⟩
          · exact ⟨0, by simpa using h2⟩
      exact hee' (hK.2.2 _ he _ he' hset)
    · by_cases h4 : e'' = e'
      · subst h4; exact hfl e'' he'' h2
      · have h3E : ({e, e', e''} : Finset (Fin 2 → Fin n)) ⊆ E := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({e, e', e''} : Finset (Fin 2 → Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm h4)]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hee', Ne.symm h3⟩
        have := Finset.card_le_card h3E
        omega
  have hdepth : ∀ e ∈ E, h (e 1) < h (e 0) := by
    intro e he
    have hle : 1 + c (e 1) ≤ h (e 0) :=
      Finset.single_le_sum (f := fun e' => 1 + c (e' 1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨he, rfl⟩ : e ∈ E.filter (fun e' => e' 0 = e 0))
    have heq : h (e 1) = c (e 1) := by
      simp only [h, c]
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro e' he'
      rw [Finset.mem_filter] at he'
      have := hsink e he e' he'.1 he'.2
      simp only [c] at this
      omega
    omega
  let r : Fin n → ℕ := fun x => x.val + (n + 1) * h x
  have hmod : ∀ x, r x % (n + 1) = x.val := fun x => by
    simp only [r]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨e, he, hce⟩ := hO r (fun x _ y _ hxy => Fin.ext (by rw [← hmod x, ← hmod y, hxy]))
  have hlt := hce (show (0 : Fin 2) < 1 by decide)
  simp only [Function.comp, r] at hlt
  have hd := hdepth e he
  have hx1 := (e 1).isLt
  have : (n + 1) * h (e 1) + (n + 1) ≤ (n + 1) * h (e 0) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd
  omega

/-- Section 1: `f(2) = 3`. -/
theorem f2_eq_3 : fO 2 = 3 := by
  unfold fO
  apply le_antisymm
  · exact Nat.sInf_le ⟨3, triangle, triangle_kd, triangle_propO, by decide⟩
  · refine le_csInf ⟨3, 3, triangle, triangle_kd, triangle_propO, by decide⟩ ?_
    rintro m ⟨n, E, hK, hO, rfl⟩
    by_contra hlt
    exact two_edges_not_propO n E hK (by omega) hO

end KTwo

end Barbosa2026PropO



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Barbosa2026PropO in
theorem solution {α : Type*} [DecidableEq α] (k : ℕ) (V : Finset α)
    (E : Finset (Fin k → α)) :
    IsCritical k V E ↔ IsKDigraph k V E ∧ PropO V E ∧ (∀ v ∈ V, ∃ e ∈ E, ∃ i, e i = v) ∧
      ∀ e ∈ E, ¬ PropO V (E.erase e) := by
  apply Barbosa2026PropO.critical_iff_arch <;> assumption
