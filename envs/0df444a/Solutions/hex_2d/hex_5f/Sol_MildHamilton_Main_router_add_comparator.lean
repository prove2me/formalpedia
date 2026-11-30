-- Prove2me | solution 1 for MildHamilton.Main.router_add_comparator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:30:00.352133+00:00
-- url     : https://prove2.me/submissions/11e91b6b-c0db-4bdc-b248-5d9eec12bb4e

import Mathlib
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router

open MildHamilton.Main

namespace MHx_RT

theorem chain_join {V : Type*} {r : V → V → Prop} {l p : List V} {w : V}
    (hl : l.IsChain r) (hp : p.IsChain r) (hlw : l.getLast? = some w) (hpw : p.head? = some w) :
    (l ++ p.tail).IsChain r := by
  rcases p with _ | ⟨x, t⟩
  · simp at hpw
  · simp only [List.head?_cons, Option.some.injEq] at hpw
    subst hpw
    simp only [List.tail_cons]
    refine List.IsChain.append hl hp.tail ?_
    intro y hy z hz
    rw [hlw] at hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hp.rel_head? hz

theorem mem_head_tail {V : Type*} {l : List V} {a v : V} (h : l.head? = some a) (hv : v ∈ l) :
    v = a ∨ v ∈ l.tail := by
  rcases l with _ | ⟨x, t⟩
  · simp at hv
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simpa using hv

theorem rpath_head_mem {V : Type*} {r : V → V → Prop} {u v : V} {l : List V}
    (h : IsRPath r u v l) : u ∈ l := List.mem_of_mem_head? h.2.2.1

theorem rpath_last_mem {V : Type*} {r : V → V → Prop} {u v : V} {l : List V}
    (h : IsRPath r u v l) : v ∈ l := List.mem_of_mem_getLast? h.2.2.2

theorem rpath_head_not_mem_tail {V : Type*} {r : V → V → Prop} {u v : V} {l : List V}
    (h : IsRPath r u v l) : u ∉ l.tail := by
  obtain ⟨_, h2, h3, _⟩ := h
  rcases l with _ | ⟨x, t⟩
  · simp at h3
  · simp only [List.head?_cons, Option.some.injEq] at h3
    subst h3
    exact (List.nodup_cons.1 h2).1

theorem rpath_join {V : Type*} {r : V → V → Prop} {u w v : V} {l p : List V}
    (hl : IsRPath r u w l) (hp : IsRPath r w v p) (hd : ∀ x ∈ l, x ∈ p → x = w) :
    IsRPath r u v (l ++ p.tail) := by
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hl
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  rcases p with _ | ⟨x, t⟩
  · simp at hp3
  simp only [List.head?_cons, Option.some.injEq] at hp3
  subst hp3
  refine ⟨chain_join hl1 hp1 hl4 rfl, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hl2, (List.nodup_cons.1 hp2).2, ?_⟩
    intro a ha b hb hab
    subst hab
    have := hd a ha (List.mem_cons_of_mem _ hb)
    subst this
    exact (List.nodup_cons.1 hp2).1 hb
  · rcases l with _ | ⟨y, l'⟩
    · simp at hl3
    · simpa using hl3
  · simp only [List.tail_cons]
    by_cases ht : t = []
    · subst ht
      simp only [List.getLast?_singleton, Option.some.injEq] at hp4
      subst hp4
      simpa using hl4
    · cases t with
      | nil => exact absurd rfl ht
      | cons y t =>
        rw [List.getLast?_append_of_ne_nil _ ht, ← hp4, List.getLast?_cons_cons]

/-! Function-level description of routers. -/

def FunRoute {V : Type*} (r : V → V → Prop) (W A B : Finset V) (ψ : V → V) : Prop :=
  ∃ (s : V → V) (P : V → List V),
    (∀ a ∈ A, s a ∈ B) ∧ Set.InjOn s A ∧
    (∀ a ∈ A, IsRPath r a (s a) (P a)) ∧
    (∀ v, v ∈ W ↔ ∃ a ∈ A, v ∈ P a) ∧
    (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → List.Disjoint (P a) (P a')) ∧
    (∀ x ∈ A, ∀ y ∈ A, ∃ n : ℕ, (ψ ∘ s)^[n] x = y)

theorem iter_mem {V : Type*} (F : V → V) (A : Finset V) (hF : ∀ c ∈ A, F c ∈ A) :
    ∀ n, ∀ c ∈ A, F^[n] c ∈ A := by
  intro n
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    rw [Function.iterate_succ_apply']
    exact hF _ (ih c hc)

theorem router_iff {V : Type*} [DecidableEq V] (r : V → V → Prop) (W A B : Finset V) :
    IsHamiltonRouter r W A B ↔ (A ⊆ W ∧ B ⊆ W ∧ Disjoint A B ∧ A.card = B.card ∧
      ∀ ψ : V → V, (∀ b ∈ B, ψ b ∈ A) → Set.InjOn ψ B → FunRoute r W A B ψ) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro ψ hψm hψi
    let ψ0 : B → A := fun b => ⟨ψ b, hψm b b.2⟩
    have hψ0 : Function.Bijective ψ0 := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [h4]⟩
      intro x y hxy
      apply Subtype.ext
      exact hψi x.2 y.2 (congrArg Subtype.val hxy)
    let ψe : B ≃ A := Equiv.ofBijective ψ0 hψ0
    obtain ⟨σ, path, hp, hcov, hdj, hcyc⟩ := h5 ψe.symm
    classical
    let s : V → V := fun v => if h : v ∈ A then (σ ⟨v, h⟩ : V) else v
    let P : V → List V := fun v => if h : v ∈ A then path ⟨v, h⟩ else []
    have hs : ∀ (v : V) (h : v ∈ A), s v = σ ⟨v, h⟩ := fun v h => by simp [s, h]
    have hP : ∀ (v : V) (h : v ∈ A), P v = path ⟨v, h⟩ := fun v h => by simp [P, h]
    refine ⟨s, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha; rw [hs a ha]; exact (σ ⟨a, ha⟩).2
    · intro x hx y hy hxy
      rw [hs x hx, hs y hy] at hxy
      have := σ.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
    · intro a ha; rw [hs a ha, hP a ha]; exact hp ⟨a, ha⟩
    · intro v
      rw [hcov v]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a, a.2, by rw [hP a a.2]; exact ha⟩
      · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, by rw [hP a ha] at h; exact h⟩
    · intro a ha a' ha' hne
      rw [hP a ha, hP a' ha']
      exact hdj _ _ (fun h => hne (congrArg Subtype.val h))
    · intro x hx y hy
      have hcyc' := hcyc
      obtain ⟨n, hn⟩ := hcyc'.exists_pow_eq' Set.finite_univ (Set.mem_univ ⟨x, hx⟩)
        (Set.mem_univ ⟨y, hy⟩)
      refine ⟨n, ?_⟩
      have key : ∀ m : ℕ, ∀ (z : V) (hz : z ∈ A),
          (((σ.trans ψe.symm.symm) ^ m) ⟨z, hz⟩ : V) = (ψ ∘ s)^[m] z := by
        intro m
        induction m with
        | zero => intro z hz; simp
        | succ m ih =>
          intro z hz
          rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih z hz]
          set w := ((σ.trans ψe.symm.symm) ^ m) ⟨z, hz⟩
          simp only [Equiv.symm_symm, Equiv.trans_apply, Function.comp_apply]
          rw [hs w w.2]
          rfl
      rw [← key n x hx, hn]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro ϕ
    classical
    let ψ : V → V := fun v => if h : v ∈ B then (ϕ.symm ⟨v, h⟩ : V) else v
    have hψ : ∀ (v : V) (h : v ∈ B), ψ v = ϕ.symm ⟨v, h⟩ := fun v h => by simp [ψ, h]
    have hψm : ∀ b ∈ B, ψ b ∈ A := fun b hb => by rw [hψ b hb]; exact (ϕ.symm _).2
    have hψi : Set.InjOn ψ B := by
      intro x hx y hy hxy
      rw [hψ x hx, hψ y hy] at hxy
      have := ϕ.symm.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
    obtain ⟨s, P, hsB, hsi, hP, hcov, hdj, hcyc⟩ := h5 ψ hψm hψi
    let s0 : A → B := fun a => ⟨s a, hsB a a.2⟩
    have hs0 : Function.Bijective s0 := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [h4]⟩
      intro x y hxy
      apply Subtype.ext
      exact hsi x.2 y.2 (congrArg Subtype.val hxy)
    let σ : A ≃ B := Equiv.ofBijective s0 hs0
    refine ⟨σ, fun a => P a, fun a => hP a a.2, ?_, ?_, ?_⟩
    · intro v
      rw [hcov v]
      constructor
      · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩
      · rintro ⟨a, h⟩; exact ⟨a, a.2, h⟩
    · intro a a' hne
      exact hdj a a.2 a' a'.2 (fun h => hne (Subtype.ext h))
    · refine ⟨Set.bijOn_univ.2 (Equiv.bijective _), ?_⟩
      intro x _ y _
      obtain ⟨n, hn⟩ := hcyc x x.2 y y.2
      refine ⟨n, ?_⟩
      have key : ∀ m : ℕ, ∀ (z : A),
          (((σ.trans ϕ.symm) ^ m) z : V) = (ψ ∘ s)^[m] z := by
        intro m
        induction m with
        | zero => intro z; simp
        | succ m ih =>
          intro z
          rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih z]
          set w := ((σ.trans ϕ.symm) ^ m) z
          simp only [Equiv.trans_apply, Function.comp_apply]
          rw [hψ _ (hsB w w.2)]
          rfl
      rw [zpow_natCast]
      apply Subtype.ext
      rw [key n x, hn]

theorem iter_step {V : Type*} (F G : V → V) (A : Finset V) (j : V → V) (hF : ∀ c ∈ A, F c ∈ A)
    (hstep : ∀ c ∈ A, ∃ m, G^[m] (j c) = j (F c)) :
    ∀ n, ∀ c ∈ A, ∃ m, G^[m] (j c) = j (F^[n] c) := by
  intro n
  induction n with
  | zero => intro c _; exact ⟨0, rfl⟩
  | succ n ih =>
    intro c hc
    obtain ⟨m1, h1⟩ := ih c hc
    obtain ⟨m2, h2⟩ := hstep _ (iter_mem F A hF n c hc)
    refine ⟨m2 + m1, ?_⟩
    rw [Function.iterate_add_apply, h1, h2, Function.iterate_succ_apply']

theorem cyc_relabel {V : Type*} (F G : V → V) (A A' : Finset V) (j : V → V)
    (hF : ∀ c ∈ A, F c ∈ A)
    (hcyc : ∀ x ∈ A, ∀ y ∈ A, ∃ n : ℕ, F^[n] x = y)
    (hj : ∀ y ∈ A', ∃ c ∈ A, j c = y)
    (hstep : ∀ c ∈ A, ∃ m, G^[m] (j c) = j (F c)) :
    ∀ x ∈ A', ∀ y ∈ A', ∃ n : ℕ, G^[n] x = y := by
  intro x hx y hy
  obtain ⟨c, hc, rfl⟩ := hj x hx
  obtain ⟨c', hc', rfl⟩ := hj y hy
  obtain ⟨n, hn⟩ := hcyc c hc c' hc'
  obtain ⟨m, hm⟩ := iter_step F G A j hF hstep n c hc
  exact ⟨m, by rw [hm, hn]⟩

theorem cyc_splice {V : Type*} (F G : V → V) (A A' : Finset V) (j : V → V) (y0 c0 : V)
    (hc0 : c0 ∈ A) (hF : ∀ c ∈ A, F c ∈ A)
    (hcyc : ∀ x ∈ A, ∀ y ∈ A, ∃ n : ℕ, F^[n] x = y)
    (hj : ∀ y ∈ A', y = y0 ∨ ∃ c ∈ A, j c = y)
    (h1 : G (j c0) = y0) (h2 : G y0 = j (F c0))
    (h3 : ∀ c ∈ A, c ≠ c0 → G (j c) = j (F c)) :
    ∀ x ∈ A', ∀ y ∈ A', ∃ n : ℕ, G^[n] x = y := by
  have hstep : ∀ c ∈ A, ∃ m, G^[m] (j c) = j (F c) := by
    intro c hc
    by_cases hcc : c = c0
    · subst hcc
      exact ⟨2, by simp [h1, h2]⟩
    · exact ⟨1, by simp [h3 c hc hcc]⟩
  have reach : ∀ c ∈ A, ∀ c' ∈ A, ∃ m, G^[m] (j c) = j c' := by
    intro c hc c' hc'
    obtain ⟨n, hn⟩ := hcyc c hc c' hc'
    obtain ⟨m, hm⟩ := iter_step F G A j hF hstep n c hc
    exact ⟨m, by rw [hm, hn]⟩
  intro x hx y hy
  rcases hj x hx with rfl | ⟨c, hc, rfl⟩ <;> rcases hj y hy with rfl | ⟨c', hc', rfl⟩
  · exact ⟨0, rfl⟩
  · obtain ⟨m, hm⟩ := reach (F c0) (hF c0 hc0) c' hc'
    exact ⟨m + 1, by rw [Function.iterate_succ_apply, h2, hm]⟩
  · obtain ⟨m, hm⟩ := reach c hc c0 hc0
    exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, h1]⟩
  · exact reach c hc c' hc'

end MHx_RT


open MildHamilton.Main

namespace MHx_RT

theorem add_cmp {V : Type*} [DecidableEq V] (r : V → V → Prop) (W A B K : Finset V)
    (α1 α2 β1 β2 a : V) (hR : IsHamiltonRouter r W A B) (hK : IsComparator r K {α1, α2} {β1, β2})
    (hWK : Disjoint W K) (ha : a ∈ A) (l : List V) (hl : IsRPath r β1 a l)
    (hlint : ∀ x ∈ l, x ≠ β1 → x ≠ a → x ∉ W ∧ x ∉ K) :
    IsHamiltonRouter r (W ∪ K ∪ l.toFinset) (insert α1 (insert α2 (A.erase a))) (insert β2 B) := by
  obtain ⟨hK, hK2⟩ := hK
  rw [router_iff] at hR hK ⊢
  obtain ⟨hAW, hBW, hAB, hcard, hmain⟩ := hR
  obtain ⟨hAKK, hBKK, hABK, hcardK, hmainK⟩ := hK
  have hKW : ∀ x, x ∈ K → x ∈ W → False := fun x hxK hxW =>
    Finset.disjoint_left.1 hWK hxW hxK
  have hα12 : α1 ≠ α2 := by
    intro h; subst h; simp at hK2
  have hβ12 : β1 ≠ β2 := by
    intro h; subst h; rw [hK2] at hcardK; simp at hcardK
  have hα1K : α1 ∈ K := hAKK (by simp)
  have hα2K : α2 ∈ K := hAKK (by simp)
  have hβ1K : β1 ∈ K := hBKK (by simp)
  have hβ2K : β2 ∈ K := hBKK (by simp)
  have hα1W : α1 ∉ W := fun h => hKW _ hα1K h
  have hα2W : α2 ∉ W := fun h => hKW _ hα2K h
  have hβ1W : β1 ∉ W := fun h => hKW _ hβ1K h
  have hβ2W : β2 ∉ W := fun h => hKW _ hβ2K h
  have haW : a ∈ W := hAW ha
  have hβ2B : β2 ∉ B := fun h => hβ2W (hBW h)
  have hβ1l : β1 ∈ l := rpath_head_mem hl
  have hal : a ∈ l := rpath_last_mem hl
  have hlW : ∀ x ∈ l, x ∈ W → x = a := by
    intro x hx hxW
    by_contra h
    have hxb : x ≠ β1 := fun e => hβ1W (e ▸ hxW)
    exact (hlint x hx hxb h).1 hxW
  have hlK : ∀ x ∈ l, x ∈ K → x = β1 := by
    intro x hx hxK
    by_contra h
    have hxa : x ≠ a := fun e => hKW x hxK (e ▸ haW)
    exact (hlint x hx h hxa).2 hxK
  have memA' : ∀ x, x ∈ insert α1 (insert α2 (A.erase a)) ↔
      x = α1 ∨ x = α2 ∨ (x ≠ a ∧ x ∈ A) := by
    intro x; simp [Finset.mem_insert, Finset.mem_erase]
  have memB' : ∀ x, x ∈ insert β2 B ↔ x = β2 ∨ x ∈ B := by
    intro x; simp [Finset.mem_insert]
  have memAK : ∀ x, x ∈ ({α1, α2} : Finset V) ↔ x = α1 ∨ x = α2 := by intro x; simp
  have memBK : ∀ x, x ∈ ({β1, β2} : Finset V) ↔ x = β1 ∨ x = β2 := by intro x; simp
  have hα1n : α1 ∉ insert α2 (A.erase a) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨hα12, fun _ h => hα1W (hAW h)⟩
  have hα2n : α2 ∉ A.erase a := fun h => hα2W (hAW (Finset.mem_of_mem_erase h))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, List.mem_toFinset]
    rcases (memA' x).1 hx with rfl | rfl | ⟨_, hxA⟩
    · exact Or.inl (Or.inr hα1K)
    · exact Or.inl (Or.inr hα2K)
    · exact Or.inl (Or.inl (hAW hxA))
  · intro x hx
    simp only [Finset.mem_union, List.mem_toFinset]
    rcases (memB' x).1 hx with rfl | hxB
    · exact Or.inl (Or.inr hβ2K)
    · exact Or.inl (Or.inl (hBW hxB))
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rcases (memB' x).1 hx' with h2 | hxB
    · rcases (memA' x).1 hx with h | h | ⟨_, hxA⟩
      · exact Finset.disjoint_left.1 hABK (show x ∈ ({α1, α2} : Finset V) by simp [h])
          (show x ∈ ({β1, β2} : Finset V) by simp [h2])
      · exact Finset.disjoint_left.1 hABK (show x ∈ ({α1, α2} : Finset V) by simp [h])
          (show x ∈ ({β1, β2} : Finset V) by simp [h2])
      · exact hβ2W (h2 ▸ hAW hxA)
    · rcases (memA' x).1 hx with h | h | ⟨_, hxA⟩
      · exact hα1W (h ▸ hBW hxB)
      · exact hα2W (h ▸ hBW hxB)
      · exact Finset.disjoint_left.1 hAB hxA hxB
  · rw [Finset.card_insert_of_notMem hα1n, Finset.card_insert_of_notMem hα2n,
      Finset.card_erase_of_mem ha, Finset.card_insert_of_notMem hβ2B, ← hcard]
    have := Finset.card_pos.2 ⟨a, ha⟩
    omega
  intro ψ' hψm hψi
  -- choice of αx, αy
  set p := ψ' β2 with hp_def
  have hpA' : p = α1 ∨ p = α2 ∨ (p ≠ a ∧ p ∈ A) := (memA' p).1 (hψm β2 (by simp))
  let αx : V := if p = α1 then α1 else α2
  let αy : V := if p = α1 then α2 else α1
  have hxy : (αx = α1 ∧ αy = α2) ∨ (αx = α2 ∧ αy = α1) := by
    by_cases h : p = α1
    · left; simp [αx, αy, h]
    · right; simp [αx, αy, h]
  have hαxy : αx ≠ αy := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hα12
    · exact hα12.symm
  have hαyp : αy ≠ p := by
    by_cases h : p = α1
    · simp only [αy, h, if_true]; exact hα12.symm
    · simp only [αy, h, if_false]; exact fun e => h e.symm
  have hpcase : p = αx ∨ (p ≠ a ∧ p ∈ A) := by
    rcases hpA' with h | h | h
    · left; simp [αx, h]
    · left
      have : p ≠ α1 := fun e => hα12 (e.symm.trans h)
      simp [αx, this, h]
    · right; exact h
  have hαxK : αx ∈ K := by rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  have hαyK : αy ∈ K := by rcases hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
  have hαxW : αx ∉ W := fun h => hKW _ hαxK h
  have hαyW : αy ∉ W := fun h => hKW _ hαyK h
  have hαxAK : αx ∈ ({α1, α2} : Finset V) := by
    rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> simp
  have hαyAK : αy ∈ ({α1, α2} : Finset V) := by
    rcases hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> simp
  have memAK' : ∀ x, x ∈ ({α1, α2} : Finset V) → x = αx ∨ x = αy := by
    intro x hx
    rcases (memAK x).1 hx with rfl | rfl <;> rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
    · exact Or.inr h2.symm
    · exact Or.inl h1.symm
  have tri : ∀ z, z ∈ insert α1 (insert α2 (A.erase a)) →
      z = αx ∨ z = αy ∨ (z ≠ αx ∧ z ≠ αy ∧ z ≠ a ∧ z ∈ A) := by
    intro z hz
    rcases (memA' z).1 hz with h | h | ⟨hza, hzA⟩
    · rcases memAK' z (by simp [h]) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rcases memAK' z (by simp [h]) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · refine Or.inr (Or.inr ⟨?_, ?_, hza, hzA⟩)
      · intro e; exact hαxW (e ▸ hAW hzA)
      · intro e; exact hαyW (e ▸ hAW hzA)
  have hαxA' : αx ∈ insert α1 (insert α2 (A.erase a)) := by
    rcases (memAK αx).1 hαxAK with h | h <;> rw [h] <;> simp
  have hαyA' : αy ∈ insert α1 (insert α2 (A.erase a)) := by
    rcases (memAK αy).1 hαyAK with h | h <;> rw [h] <;> simp
  have hcA' : ∀ c ∈ A, c ≠ a → c ∈ insert α1 (insert α2 (A.erase a)) := by
    intro c hc hca; simp [hc, hca]
  -- the contracted map ψ for S
  let κ : V → V := fun v => if v = αx then a else v
  let f : V → V := fun v => if v = αy then κ p else κ v
  let ψ : V → V := fun v => f (ψ' v)
  have hfαx : f αx = a := by simp [f, κ, hαxy]
  have hfαy : f αy = κ p := by simp [f]
  have hfc : ∀ c, c ≠ αx → c ≠ αy → f c = c := by intro c h1 h2; simp [f, κ, h1, h2]
  have hκp : κ p ∈ A ∧ (κ p = a ↔ p = αx) := by
    rcases hpcase with h | ⟨hpa, hpA⟩
    · simp [κ, h, ha]
    · have : p ≠ αx := fun e => hαxW (e ▸ hAW hpA)
      simp [κ, this, hpA, hpa]
  have hψ'B : ∀ v ∈ B, ψ' v ≠ p := by
    intro v hv h
    have := hψi (by simp [hv]) (by simp) h
    exact hβ2B (this ▸ hv)
  have hψ'A' : ∀ v ∈ B, ψ' v ∈ insert α1 (insert α2 (A.erase a)) := fun v hv => hψm v (by simp [hv])
  have hfmaps : ∀ w ∈ insert α1 (insert α2 (A.erase a)), f w ∈ A := by
    intro w hw
    rcases tri w hw with rfl | rfl | ⟨h1, h2, _, hwA⟩
    · rw [hfαx]; exact ha
    · rw [hfαy]; exact hκp.1
    · rw [hfc w h1 h2]; exact hwA
  have hfinj : ∀ w1 ∈ insert α1 (insert α2 (A.erase a)), ∀ w2 ∈ insert α1 (insert α2 (A.erase a)),
      w1 ≠ p → w2 ≠ p → f w1 = f w2 → w1 = w2 := by
    have key1 : ∀ w2, w2 ≠ αx → w2 ≠ αy → w2 ≠ a → f αx ≠ f w2 := by
      intro w2 h1 h2 h3 e; rw [hfαx, hfc w2 h1 h2] at e; exact h3 e.symm
    have key2 : αx ≠ p → f αx ≠ f αy := by
      intro hxp e
      rw [hfαx, hfαy] at e
      exact hxp (hκp.2.1 e.symm).symm
    have key3 : ∀ w2, w2 ≠ αx → w2 ≠ αy → w2 ≠ a → w2 ≠ p → f αy ≠ f w2 := by
      intro w2 h1 h2 h3 h4 e
      rw [hfαy, hfc w2 h1 h2] at e
      rcases hpcase with h | ⟨hpa, hpA⟩
      · rw [hκp.2.2 h] at e; exact h3 e.symm
      · have : p ≠ αx := fun e' => hαxW (e' ▸ hAW hpA)
        simp only [κ, this, if_false] at e
        exact h4 e.symm
    intro w1 hw1 w2 hw2 hp1 hp2 e
    rcases tri w1 hw1 with rfl | rfl | ⟨a1, a2, a3, _⟩ <;>
      rcases tri w2 hw2 with rfl | rfl | ⟨b1, b2, b3, _⟩
    · rfl
    · exact absurd e (key2 hp1)
    · exact absurd e (key1 w2 b1 b2 b3)
    · exact absurd e.symm (key2 hp2)
    · rfl
    · exact absurd e (key3 w2 b1 b2 b3 hp2)
    · exact absurd e.symm (key1 w1 a1 a2 a3)
    · exact absurd e.symm (key3 w1 a1 a2 a3 hp1)
    · rwa [hfc w1 a1 a2, hfc w2 b1 b2] at e
  have hψm2 : ∀ v ∈ B, ψ v ∈ A := fun v hv => hfmaps _ (hψ'A' v hv)
  have hψi2 : Set.InjOn ψ B := by
    intro x hx y hy hxy
    exact hψi (by simp [hx]) (by simp [hy])
      (hfinj _ (hψ'A' x hx) _ (hψ'A' y hy) (hψ'B x hx) (hψ'B y hy) hxy)
  obtain ⟨s, P, hsB, hsi, hP, hcov, hdj, hcyc⟩ := hmain ψ hψm2 hψi2
  have hPW : ∀ c ∈ A, ∀ x ∈ P c, x ∈ W := fun c hc x hx => (hcov x).2 ⟨c, hc, hx⟩
  -- comparator routing
  let ψK : V → V := fun v => if v = β1 then αy else αx
  have hψKm : ∀ v ∈ ({β1, β2} : Finset V), ψK v ∈ ({α1, α2} : Finset V) := by
    intro v _; simp only [ψK]; split_ifs
    · exact hαyAK
    · exact hαxAK
  have hψKi : Set.InjOn ψK ({β1, β2} : Finset V) := by
    intro x hx y hy hxy
    rcases (memBK x).1 hx with rfl | rfl <;> rcases (memBK y).1 hy with rfl | rfl
    · rfl
    · simp [ψK, hβ12.symm] at hxy; exact absurd hxy hαxy.symm
    · simp [ψK, hβ12.symm] at hxy; exact absurd hxy hαxy
    · rfl
  obtain ⟨sK, PK, hsKB, hsKi, hPK, hcovK, hdjK, hcycK⟩ := hmainK ψK hψKm hψKi
  have hPKK : ∀ z ∈ ({α1, α2} : Finset V), ∀ x ∈ PK z, x ∈ K :=
    fun z hz x hx => (hcovK x).2 ⟨z, hz, hx⟩
  have hsKx : sK αx = β1 := by
    rcases (memBK _).1 (hsKB αx hαxAK) with h | h
    · exact h
    · exfalso
      have hfix : (ψK ∘ sK) αx = αx := by simp [ψK, h, hβ12.symm]
      obtain ⟨n, hn⟩ := hcycK αx hαxAK αy hαyAK
      rw [Function.iterate_fixed hfix] at hn
      exact hαxy hn
  have hsKy : sK αy = β2 := by
    rcases (memBK _).1 (hsKB αy hαyAK) with h | h
    · exact absurd (hsKi hαxAK hαyAK (hsKx.trans h.symm)) hαxy
    · exact h
  -- new routing
  let s' : V → V := fun v => if v = αx then s a else if v = αy then β2 else s v
  let P' : V → List V := fun v =>
    if v = αx then (PK αx ++ l.tail) ++ (P a).tail else if v = αy then PK αy else P v
  have hs'x : s' αx = s a := by simp [s']
  have hs'y : s' αy = β2 := by simp [s', hαxy.symm]
  have hs'c : ∀ c, c ≠ αx → c ≠ αy → s' c = s c := fun c h1 h2 => by simp [s', h1, h2]
  have hP'x : P' αx = (PK αx ++ l.tail) ++ (P a).tail := by simp [P']
  have hP'y : P' αy = PK αy := by simp [P', hαxy.symm]
  have hP'c : ∀ c, c ≠ αx → c ≠ αy → P' c = P c := fun c h1 h2 => by simp [P', h1, h2]
  have hβ1PKx : β1 ∈ PK αx := by
    have := rpath_last_mem (hPK αx hαxAK); rwa [hsKx] at this
  have hPKxpath : IsRPath r αx β1 (PK αx) := by have := hPK αx hαxAK; rwa [hsKx] at this
  have hPKypath : IsRPath r αy β2 (PK αy) := by have := hPK αy hαyAK; rwa [hsKy] at this
  have hpathx : IsRPath r αx (s a) ((PK αx ++ l.tail) ++ (P a).tail) := by
    refine rpath_join (rpath_join hPKxpath hl ?_) (hP a ha) ?_
    · intro x hx hxl; exact hlK x hxl (hPKK αx hαxAK x hx)
    · intro x hx hxP
      have hxW := hPW a ha x hxP
      rcases List.mem_append.1 hx with h | h
      · exact absurd hxW (fun hw => hKW x (hPKK αx hαxAK x h) hw)
      · exact hlW x (List.mem_of_mem_tail h) hxW
  have hxy_disj : List.Disjoint ((PK αx ++ l.tail) ++ (P a).tail) (PK αy) := by
    intro x hx hxy'
    have hxK := hPKK αy hαyAK x hxy'
    rcases List.mem_append.1 hx with h | h
    · rcases List.mem_append.1 h with h' | h'
      · exact hdjK αx hαxAK αy hαyAK hαxy h' hxy'
      · have := hlK x (List.mem_of_mem_tail h') hxK
        subst this
        exact hdjK αx hαxAK αy hαyAK hαxy hβ1PKx hxy'
    · exact hKW x hxK (hPW a ha x (List.mem_of_mem_tail h))
  have hxc_disj : ∀ c ∈ A, c ≠ a → List.Disjoint ((PK αx ++ l.tail) ++ (P a).tail) (P c) := by
    intro c hc hca x hx hxc
    have hxW := hPW c hc x hxc
    rcases List.mem_append.1 hx with h | h
    · rcases List.mem_append.1 h with h' | h'
      · exact hKW x (hPKK αx hαxAK x h') hxW
      · have := hlW x (List.mem_of_mem_tail h') hxW
        subst this
        exact hdj x ha c hc (Ne.symm hca) (rpath_head_mem (hP x ha)) hxc
    · exact hdj a ha c hc (Ne.symm hca) (List.mem_of_mem_tail h) hxc
  have hyc_disj : ∀ c ∈ A, List.Disjoint (PK αy) (P c) := by
    intro c hc x hx hxc
    exact hKW x (hPKK αy hαyAK x hx) (hPW c hc x hxc)
  refine ⟨s', P', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases tri v hv with rfl | rfl | ⟨h1, h2, _, hvA⟩
    · rw [hs'x]; simp [hsB a ha]
    · rw [hs'y]; simp
    · rw [hs'c v h1 h2]; simp [hsB v hvA]
  · intro x hx y hy hxy
    rcases tri x hx with rfl | rfl | ⟨a1, a2, a3, a4⟩ <;>
      rcases tri y hy with rfl | rfl | ⟨b1, b2, b3, b4⟩
    · rfl
    · rw [hs'x, hs'y] at hxy; exact absurd (hxy ▸ hsB a ha) hβ2B
    · rw [hs'x, hs'c y b1 b2] at hxy; exact absurd (hsi ha b4 hxy).symm b3
    · rw [hs'x, hs'y] at hxy; exact absurd (hxy ▸ hsB a ha) hβ2B
    · rfl
    · rw [hs'y, hs'c y b1 b2] at hxy; exact absurd (hxy ▸ hsB y b4) hβ2B
    · rw [hs'x, hs'c x a1 a2] at hxy; exact absurd (hsi a4 ha hxy) a3
    · rw [hs'y, hs'c x a1 a2] at hxy; exact absurd (hxy ▸ hsB x a4) hβ2B
    · rw [hs'c x a1 a2, hs'c y b1 b2] at hxy; exact hsi a4 b4 hxy
  · intro v hv
    rcases tri v hv with rfl | rfl | ⟨h1, h2, _, hvA⟩
    · rw [hs'x, hP'x]; exact hpathx
    · rw [hs'y, hP'y]; exact hPKypath
    · rw [hs'c v h1 h2, hP'c v h1 h2]; exact hP v hvA
  · intro v
    simp only [Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro ((hvW | hvK) | hvl)
      · obtain ⟨c, hc, hvc⟩ := (hcov v).1 hvW
        by_cases hca : c = a
        · subst hca
          refine ⟨αx, hαxA', ?_⟩
          rw [hP'x]
          rcases mem_head_tail (hP c hc).2.2.1 hvc with rfl | h
          · apply List.mem_append_left; apply List.mem_append_right
            rcases mem_head_tail hl.2.2.1 hal with h' | h'
            · exact absurd (h' ▸ haW) hβ1W
            · exact h'
          · exact List.mem_append_right _ h
        · have h1 : c ≠ αx := fun e => hαxW (e ▸ hAW hc)
          have h2 : c ≠ αy := fun e => hαyW (e ▸ hAW hc)
          exact ⟨c, hcA' c hc hca, by rw [hP'c c h1 h2]; exact hvc⟩
      · obtain ⟨z, hz, hvz⟩ := (hcovK v).1 hvK
        rcases memAK' z hz with h | h
        · rw [h] at hvz
          exact ⟨αx, hαxA', by rw [hP'x]; simp [hvz]⟩
        · rw [h] at hvz
          exact ⟨αy, hαyA', by rw [hP'y]; exact hvz⟩
      · refine ⟨αx, hαxA', ?_⟩
        rw [hP'x]
        rcases mem_head_tail hl.2.2.1 hvl with rfl | h
        · simp [hβ1PKx]
        · simp [h]
    · rintro ⟨z, hz, hvz⟩
      rcases tri z hz with rfl | rfl | ⟨h1, h2, _, hzA⟩
      · rw [hP'x] at hvz
        rcases List.mem_append.1 hvz with h | h
        · rcases List.mem_append.1 h with h' | h'
          · exact Or.inl (Or.inr (hPKK _ hαxAK v h'))
          · exact Or.inr (List.mem_of_mem_tail h')
        · exact Or.inl (Or.inl (hPW a ha v (List.mem_of_mem_tail h)))
      · rw [hP'y] at hvz; exact Or.inl (Or.inr (hPKK _ hαyAK v hvz))
      · rw [hP'c z h1 h2] at hvz; exact Or.inl (Or.inl (hPW z hzA v hvz))
  · intro x hx y hy hxy
    rcases tri x hx with rfl | rfl | ⟨a1, a2, a3, a4⟩ <;>
      rcases tri y hy with rfl | rfl | ⟨b1, b2, b3, b4⟩
    · exact absurd rfl hxy
    · rw [hP'x, hP'y]; exact hxy_disj
    · rw [hP'x, hP'c y b1 b2]; exact hxc_disj y b4 b3
    · rw [hP'x, hP'y]; exact hxy_disj.symm
    · exact absurd rfl hxy
    · rw [hP'y, hP'c y b1 b2]; exact hyc_disj y b4
    · rw [hP'x, hP'c x a1 a2]; exact (hxc_disj x a4 a3).symm
    · rw [hP'y, hP'c x a1 a2]; exact (hyc_disj x a4).symm
    · rw [hP'c x a1 a2, hP'c y b1 b2]; exact hdj x a4 y b4 hxy
  · -- cycle condition via splicing
    have hcardA' : (insert α1 (insert α2 (A.erase a))).card ≤ (insert β2 B).card := by
      rw [Finset.card_insert_of_notMem hα1n, Finset.card_insert_of_notMem hα2n,
        Finset.card_erase_of_mem ha, Finset.card_insert_of_notMem hβ2B, ← hcard]
      have := Finset.card_pos.2 ⟨a, ha⟩
      omega
    obtain ⟨β', hβ', hβ'eq⟩ := Finset.surj_on_of_inj_on_of_card_le (fun x _ => ψ' x) hψm
      (fun x y hx hy h => hψi hx hy h) hcardA' αy hαyA'
    have hβ'B : β' ∈ B := by
      rcases (memB' β').1 hβ' with h | h
      · subst h; exact absurd hβ'eq hαyp
      · exact h
    obtain ⟨c0, hc0, hc0eq⟩ := Finset.surj_on_of_inj_on_of_card_le (fun x _ => s x) hsB
      (fun x y hx hy h => hsi hx hy h) (le_of_eq hcard.symm) β' hβ'B
    have hc0y : ψ' (s c0) = αy := by rw [← hc0eq]; exact hβ'eq.symm
    let j : V → V := fun c => if c = a then αx else c
    have hja : j a = αx := by simp [j]
    have hjc : ∀ c, c ≠ a → j c = c := fun c h => by simp [j, h]
    have hGj : ∀ c ∈ A, (ψ' ∘ s') (j c) = ψ' (s c) := by
      intro c hc
      by_cases hca : c = a
      · subst hca; simp only [Function.comp_apply]; rw [hja, hs'x]
      · have h1 : c ≠ αx := fun e => hαxW (e ▸ hAW hc)
        have h2 : c ≠ αy := fun e => hαyW (e ▸ hAW hc)
        simp only [Function.comp_apply]; rw [hjc c hca, hs'c c h1 h2]
    have hjκ : ∀ w ∈ insert α1 (insert α2 (A.erase a)), w ≠ αy → j (f w) = w := by
      intro w hw hwy
      rcases tri w hw with rfl | rfl | ⟨h1, h2, h3, _⟩
      · rw [hfαx, hja]
      · exact absurd rfl hwy
      · rw [hfc w h1 h2, hjc w h3]
    apply cyc_splice (ψ ∘ s) (ψ' ∘ s') A _ j αy c0 hc0
    · intro c hc; exact hψm2 _ (hsB c hc)
    · exact hcyc
    · intro y hy
      rcases tri y hy with rfl | rfl | ⟨_, _, h3, hyA⟩
      · exact Or.inr ⟨a, ha, hja⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, hyA, hjc y h3⟩
    · rw [hGj c0 hc0, hc0y]
    · simp only [Function.comp_apply, ψ]
      rw [hs'y, hc0y, hfαy, ← hp_def]
      rcases hpcase with h | ⟨hpa, hpA⟩
      · rw [hκp.2.2 h, hja, h]
      · have : p ≠ αx := fun e => hαxW (e ▸ hAW hpA)
        simp only [κ, this, if_false]
        rw [hjc p hpa]
    · intro c hc hcc0
      rw [hGj c hc]
      simp only [Function.comp_apply, ψ]
      have hne : ψ' (s c) ≠ αy := by
        intro e
        rw [← hc0y] at e
        exact hcc0 (hsi hc hc0 (hψi (by simp [hsB c hc]) (by simp [hsB c0 hc0]) e))
      rw [hjκ _ (hψ'A' _ (hsB c hc)) hne]

end MHx_RT

open MHx_RT in
theorem solution {V : Type*} [DecidableEq V] (r : V → V → Prop) (W A B K : Finset V)
    (α1 α2 β1 β2 a : V) (hR : IsHamiltonRouter r W A B) (hK : IsComparator r K {α1, α2} {β1, β2})
    (hWK : Disjoint W K) (ha : a ∈ A) (l : List V) (hl : IsRPath r β1 a l)
    (hlint : ∀ x ∈ l, x ≠ β1 → x ≠ a → x ∉ W ∧ x ∉ K) :
    IsHamiltonRouter r (W ∪ K ∪ l.toFinset) (insert α1 (insert α2 (A.erase a))) (insert β2 B) :=
  add_cmp r W A B K α1 α2 β1 β2 a hR hK hWK ha l hl hlint
