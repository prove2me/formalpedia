-- Prove2me | solution 1 for MildHamilton.Main.chain_hamiltonian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:49:55.134802+00:00
-- url     : https://prove2.me/submissions/58b368bf-9532-4efd-8c1a-b0e0d845c6a3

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

theorem p42_chain_snoc {V : Type*} {r : V → V → Prop} (seg : ℕ → List V) (pt : ℕ → V)
    (hseg : ∀ k, (seg k ++ [pt (k+1)]).IsChain r) (hhead : ∀ k, (seg k).head? = some (pt k)) :
    ∀ n, (((List.range n).map seg).flatten ++ [pt n]).IsChain r := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    obtain ⟨R, hR⟩ : ∃ R, seg n ++ [pt (n+1)] = pt n :: R := by
      have hh := hhead n
      rcases h : seg n with _ | ⟨x, R⟩
      · rw [h] at hh; simp at hh
      · rw [h] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨R ++ [pt (n+1)], rfl⟩
    have h2 := hseg n
    rw [hR] at h2
    have := List.IsChain.append_overlap ih (l₃ := R) (by simpa using h2) (by simp)
    rw [List.append_assoc, hR]
    simpa using this

theorem p42_head {V : Type*} (seg : ℕ → List V) (pt : ℕ → V)
    (hhead : ∀ k, (seg k).head? = some (pt k)) :
    ∀ n, (((List.range (n+1)).map seg).flatten).head? = some (pt 0) := by
  intro n
  induction n with
  | zero => simp [hhead 0]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.head?_append, ih]
    rfl

theorem prop42 {V : Type*} [Fintype V] [Nonempty V] (r : V → V → Prop) (W A B : Finset V)
    (hS : IsHamiltonRouter r W A B) (τ : B ≃ A) (Q : B → List V)
    (hpath : ∀ b : B, IsRPath r (b : V) (τ b : V) (Q b))
    (hdisj : ∀ b b' : B, b ≠ b' → List.Disjoint (interior (Q b)) (interior (Q b')))
    (hcover : ∀ v, v ∉ W ↔ ∃ b : B, v ∈ interior (Q b)) :
    ∃ l : List V, IsRHamiltonCycle r l := by
  classical
  obtain ⟨hAW, hBW, hAB, hcard, hmain⟩ := hS
  obtain ⟨σ, path, hp, hcov, hdj, hcyc⟩ := hmain τ.symm
  set π : Equiv.Perm A := σ.trans τ.symm.symm with hπ
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨a0⟩ : Nonempty A := by
    by_cases hv : v0 ∈ W
    · exact ⟨((hcov v0).1 hv).choose⟩
    · exact ⟨τ ((hcover v0).1 hv).choose⟩
  have hcycF : π.IsCycleOn ((Finset.univ : Finset A) : Set A) := by
    rw [Finset.coe_univ]; exact hcyc
  set m := Fintype.card A with hm_def
  have hmpos : 0 < m := Fintype.card_pos_iff.2 ⟨a0⟩
  let pt : ℕ → A := fun k => (π ^ k) a0
  have hpt_succ : ∀ k, (pt (k+1) : V) = τ (σ (pt k)) := by
    intro k
    simp only [pt, pow_succ', Equiv.Perm.mul_apply, π, Equiv.trans_apply, Equiv.symm_symm]
  have hptm : pt m = pt 0 := by
    have := hcycF.pow_card_apply (Finset.mem_univ a0)
    rw [Finset.card_univ] at this
    show (π ^ m) a0 = (π ^ 0) a0
    rw [pow_zero]; exact this
  have hinj : ∀ i j, i < m → j < m → pt i = pt j → i = j := by
    intro i j hi hj h
    have := (hcycF.pow_apply_eq_pow_apply (Finset.mem_univ a0)).1 h
    rw [Finset.card_univ] at this
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  have hsurj : ∀ a : A, ∃ k < m, pt k = a := by
    intro a
    obtain ⟨n, hn, h⟩ := hcycF.exists_pow_eq (Finset.mem_univ a0) (Finset.mem_univ a)
    rw [Finset.card_univ] at hn
    exact ⟨n, hn, h⟩
  have hpathW : ∀ (a : A) x, x ∈ path a → x ∈ W := fun a x h => (hcov x).2 ⟨a, h⟩
  have hintW : ∀ (b : B) x, x ∈ interior (Q b) → x ∉ W := fun b x h => (hcover x).2 ⟨b, h⟩
  let seg : ℕ → List V := fun k => path (pt k) ++ interior (Q (σ (pt k)))
  have hhead : ∀ k, (seg k).head? = some (pt k : V) := by
    intro k
    simp only [seg, List.head?_append, (hp (pt k)).2.2.1]
    rfl
  have hseg : ∀ k, (seg k ++ [(pt (k+1) : V)]).IsChain r := by
    intro k
    set b := σ (pt k) with hb
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hpath b
    rcases hQ : Q b with _ | ⟨x, tq⟩
    · rw [hQ] at hq3; simp at hq3
    rw [hQ] at hq1 hq3 hq4
    simp only [List.head?_cons, Option.some.injEq] at hq3
    have htq : tq ≠ [] := by
      intro h
      subst h
      simp only [List.getLast?_singleton, Option.some.injEq] at hq4
      have h1 : (τ b : V) ∈ A := (τ b).2
      have h2 : (b : V) ∈ B := b.2
      rw [← hq4, hq3] at h1
      exact Finset.disjoint_left.1 hAB h1 h2
    have hlast : tq.getLast? = some (τ b : V) := by
      cases tq with
      | nil => exact absurd rfl htq
      | cons y t => rw [← hq4, List.getLast?_cons_cons]
    have hint : interior (Q b) = tq.dropLast := by rw [hQ]; rfl
    have heq : seg k ++ [(pt (k+1) : V)] = path (pt k) ++ (x :: tq).tail := by
      simp only [seg, List.append_assoc, List.tail_cons]
      rw [← hb, hint, hpt_succ k, ← hb, List.dropLast_append_getLast? _ hlast]
    rw [heq]
    exact chain_join (hp (pt k)).1 hq1 (hp (pt k)).2.2.2 (by rw [List.head?_cons, hq3])
  let L := ((List.range m).map seg).flatten
  have hcovL : ∀ v, v ∈ L := by
    intro v
    simp only [L, List.mem_flatten, List.mem_map, List.mem_range]
    by_cases hv : v ∈ W
    · obtain ⟨a, ha⟩ := (hcov v).1 hv
      obtain ⟨k, hk, rfl⟩ := hsurj a
      exact ⟨seg k, ⟨k, hk, rfl⟩, List.mem_append_left _ ha⟩
    · obtain ⟨b, hb⟩ := (hcover v).1 hv
      obtain ⟨k, hk, hka⟩ := hsurj (σ.symm b)
      refine ⟨seg k, ⟨k, hk, rfl⟩, List.mem_append_right _ ?_⟩
      have : σ (pt k) = b := by rw [hka]; simp
      rw [this]; exact hb
  have hnodup : L.Nodup := by
    rw [List.nodup_flatten]
    constructor
    · intro l hl
      simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨k, _, rfl⟩ := hl
      rw [List.nodup_append]
      refine ⟨(hp (pt k)).2.1, ?_, ?_⟩
      · exact (hpath (σ (pt k))).2.1.sublist ((List.dropLast_sublist _).trans (List.tail_sublist _))
      · intro x hx y hy hxy
        subst hxy
        exact hintW _ x hy (hpathW _ x hx)
    · rw [List.pairwise_map]
      refine List.nodup_range.pairwise_of_forall_ne ?_
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      have hne : pt i ≠ pt j := fun h => hij (hinj i j hi hj h)
      have hne' : σ (pt i) ≠ σ (pt j) := fun h => hne (σ.injective h)
      intro x hx hx'
      simp only [seg, List.mem_append] at hx hx'
      rcases hx with h1 | h1 <;> rcases hx' with h2 | h2
      · exact hdj _ _ hne h1 h2
      · exact hintW _ x h2 (hpathW _ x h1)
      · exact hintW _ x h1 (hpathW _ x h2)
      · exact hdisj _ _ hne' h1 h2
  have hc := p42_chain_snoc seg (fun k => (pt k : V)) hseg hhead m
  rw [hptm] at hc
  have hLhead : L.head? = some (pt 0 : V) := by
    have := p42_head seg (fun k => (pt k : V)) hhead (m - 1)
    rwa [Nat.sub_add_cancel hmpos] at this
  refine ⟨L, List.ne_nil_of_mem (hcovL v0), hnodup, hcovL, hc.left_of_append, ?_⟩
  intro x y hx hy
  rw [hLhead, Option.some.injEq] at hy
  subst hy
  exact (List.isChain_append.1 hc).2.2 x hx _ (by simp)

end MHx_RT



open MildHamilton.Main

namespace MHx_RT

theorem walk_of_list {V : Type*} (G : SimpleGraph V) :
    ∀ (l : List V) (u v : V), l.IsChain G.Adj → l.head? = some u → l.getLast? = some v →
      ∃ p : G.Walk u v, p.support = l
  | [], u, v, _, h, _ => by simp at h
  | [x], u, v, _, h1, h2 => by
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
      subst h1; subst h2
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: rest, u, v, hc, h1, h2 => by
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [List.isChain_cons_cons] at hc
      obtain ⟨p, hp⟩ := walk_of_list G (y :: rest) y v hc.2 rfl
        (by rwa [List.getLast?_cons_cons] at h2)
      exact ⟨SimpleGraph.Walk.cons hc.1 p, by simp [hp]⟩

theorem path_endpoint_edge {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hnd : p.support.Nodup) (hlen : 2 ≤ p.length) : s(v, u) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | cons hadj q =>
    intro he
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
      · subst h1
        exact hnd.1 q.end_mem_support
      · subst h1
        have hq : q.IsPath := (SimpleGraph.Walk.isPath_def q).2 hnd.2
        rw [SimpleGraph.Walk.isPath_iff_eq_nil] at hq
        subst hq
        simp at hlen
    · exact hnd.1 (q.snd_mem_support_of_mem_edges he)

theorem ham_of_list {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : List V)
    (hl : IsRHamiltonCycle G.Adj l) (h3 : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  intro _
  obtain ⟨hne, hnd, hall, hch, hcl⟩ := hl
  obtain ⟨u, hu⟩ : ∃ u, l.head? = some u := by
    cases l with
    | nil => exact absurd rfl hne
    | cons x _ => exact ⟨x, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, l.getLast? = some v := ⟨l.getLast hne, List.getLast?_eq_getLast hne⟩
  obtain ⟨p, hp⟩ := walk_of_list G l u v hch hu hv
  have hadj : G.Adj v u := hcl v u hv hu
  have hlen : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 (fun x => by simp [hall])
    rw [this, Finset.card_univ]
  have hpn : p.support.Nodup := by rw [hp]; exact hnd
  refine ⟨v, SimpleGraph.Walk.cons hadj p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨(SimpleGraph.Walk.isPath_def p).2 hpn, ?_⟩
    apply path_endpoint_edge p hpn
    have := p.length_support
    rw [hp] at this
    omega
  · intro a
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, hp]
    exact List.count_eq_one_of_mem hnd (hall a)

def iterL {V : Type*} (Lay : ℕ → Finset V) (f : ∀ i, ↥(Lay i) → ↥(Lay (i + 1))) :
    ∀ i, ↥(Lay 0) → ↥(Lay i)
  | 0 => id
  | i + 1 => f i ∘ iterL Lay f i

theorem chain_map_range' {V : Type*} (R : V → V → Prop) (g : ℕ → V) (N : ℕ)
    (hg : ∀ i, i + 1 < N → R (g i) (g (i + 1))) :
    ∀ n s, s + n ≤ N → ((List.range' s n).map g).IsChain R := by
  intro n
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [List.range'_succ, List.map_cons, List.isChain_cons]
    refine ⟨?_, ih (s + 1) (by omega)⟩
    intro y hy
    cases n with
    | zero => simp at hy
    | succ n =>
      rw [List.range'_succ, List.map_cons, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hy
      subst hy
      exact hg s (by omega)

theorem chain_ham {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W A B : Finset V) (hR : IsHamiltonRouter G.Adj W A B) (t : ℕ)
    (Lay : ℕ → Finset V) (h0 : Lay 0 = B) (hlast : Lay (t + 1) = A)
    (hdisj : ∀ i j, i ≤ t + 1 → j ≤ t + 1 → i ≠ j → Disjoint (Lay i) (Lay j))
    (hcover : ∀ v, v ∉ W ↔ ∃ i, 1 ≤ i ∧ i ≤ t ∧ v ∈ Lay i)
    (f : ∀ i, ↥(Lay i) → ↥(Lay (i + 1))) (hf : ∀ i ≤ t, Function.Bijective (f i))
    (hadj : ∀ i ≤ t, ∀ x : ↥(Lay i), G.Adj (x : V) (f i x : V)) (h3 : 3 ≤ Fintype.card V) :
    G.IsHamiltonian := by
  have hbij : ∀ i ≤ t + 1, Function.Bijective (iterL Lay f i) := by
    intro i
    induction i with
    | zero => intro _; exact Function.bijective_id
    | succ i ih => intro hi; exact (hf i (by omega)).comp (ih (by omega))
  let g : ↥(Lay 0) → ℕ → V := fun x i => (iterL Lay f i x : V)
  have hgmem : ∀ x i, g x i ∈ Lay i := fun x i => (iterL Lay f i x).2
  have hg0 : ∀ x, g x 0 = x := fun x => rfl
  have hgsucc : ∀ x i, g x (i + 1) = f i (iterL Lay f i x) := fun x i => rfl
  have hlay : ∀ x y i j, i ≤ t + 1 → j ≤ t + 1 → g x i = g y j → i = j := by
    intro x y i j hi hj h
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj i j hi hj hne) (hgmem x i) (h ▸ hgmem y j)
  have hginj : ∀ x y i, i ≤ t + 1 → g x i = g y i → x = y := by
    intro x y i hi h
    exact (hbij i hi).1 (Subtype.ext h)
  let b0 : B → ↥(Lay 0) := fun b => ⟨b, by rw [h0]; exact b.2⟩
  have hb0inj : ∀ b b', b0 b = b0 b' → b = b' := by
    intro b b' h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  let τ0 : B → A := fun b => ⟨g (b0 b) (t + 1), by rw [← hlast]; exact hgmem _ _⟩
  have hτ0 : Function.Bijective τ0 := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hR.2.2.2.1]⟩
    intro b b' h
    have h' := congrArg Subtype.val h
    exact hb0inj b b' (hginj _ _ (t + 1) le_rfl h')
  let τ : B ≃ A := Equiv.ofBijective τ0 hτ0
  let Q : B → List V := fun b => (List.range' 0 (t + 2)).map (g (b0 b))
  have hrange : List.range' 0 (t + 2) = 0 :: (List.range' 1 t ++ [t + 1]) := by
    rw [List.range'_succ, List.range'_concat]
    simp [add_comm]
  have hint : ∀ b, interior (Q b) = (List.range' 1 t).map (g (b0 b)) := by
    intro b
    simp only [MildHamilton.Main.interior, Q, hrange, List.map_cons, List.map_append, List.tail_cons,
      List.map_singleton]
    exact List.dropLast_concat
  have hmemint : ∀ b v, v ∈ interior (Q b) ↔ ∃ i, 1 ≤ i ∧ i ≤ t ∧ g (b0 b) i = v := by
    intro b v
    rw [hint, List.mem_map]
    constructor
    · rintro ⟨i, hi, h⟩
      rw [List.mem_range'_1] at hi
      exact ⟨i, hi.1, by omega, h⟩
    · rintro ⟨i, h1, h2, h⟩
      exact ⟨i, by rw [List.mem_range'_1]; omega, h⟩
  have hpath : ∀ b : B, IsRPath G.Adj (b : V) (τ b : V) (Q b) := by
    intro b
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply chain_map_range' G.Adj (g (b0 b)) (t + 2) _ (t + 2) 0 (by omega)
      intro i hi
      rw [hgsucc]
      exact hadj i (by omega) _
    · apply List.Nodup.map_on _ List.nodup_range'
      intro i hi j hj h
      rw [List.mem_range'_1] at hi hj
      exact hlay _ _ i j (by omega) (by omega) h
    · simp only [Q, hrange, List.map_cons, List.head?_cons]
      rfl
    · simp only [Q, hrange, List.map_cons, List.map_append, List.map_singleton]
      rw [List.getLast?_cons, List.getLast?_append]
      simp
      rfl
  have hdisjQ : ∀ b b' : B, b ≠ b' → List.Disjoint (interior (Q b)) (interior (Q b')) := by
    intro b b' hne v hv hv'
    obtain ⟨i, hi1, hi2, rfl⟩ := (hmemint b v).1 hv
    obtain ⟨j, hj1, hj2, hj⟩ := (hmemint b' _).1 hv'
    have hij := hlay _ _ j i (by omega) (by omega) hj
    subst hij
    exact hne (hb0inj _ _ (hginj _ _ j (by omega) hj).symm)
  have hcoverQ : ∀ v, v ∉ W ↔ ∃ b : B, v ∈ interior (Q b) := by
    intro v
    rw [hcover v]
    constructor
    · rintro ⟨i, hi1, hi2, hv⟩
      obtain ⟨x0, hx0⟩ := (hbij i (by omega)).2 ⟨v, hv⟩
      refine ⟨⟨x0, by rw [← h0]; exact x0.2⟩, (hmemint _ v).2 ⟨i, hi1, hi2, ?_⟩⟩
      have : b0 ⟨x0, by rw [← h0]; exact x0.2⟩ = x0 := Subtype.ext rfl
      rw [this]
      exact congrArg Subtype.val hx0
    · rintro ⟨b, hb⟩
      obtain ⟨i, hi1, hi2, rfl⟩ := (hmemint b v).1 hb
      exact ⟨i, hi1, hi2, hgmem _ _⟩
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨l, hl⟩ := prop42 G.Adj W A B hR τ Q hpath hdisjQ hcoverQ
  exact ham_of_list G l hl h3

end MHx_RT

open MHx_RT in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W A B : Finset V) (hR : IsHamiltonRouter G.Adj W A B) (t : ℕ)
    (Lay : ℕ → Finset V) (h0 : Lay 0 = B) (hlast : Lay (t + 1) = A)
    (hdisj : ∀ i j, i ≤ t + 1 → j ≤ t + 1 → i ≠ j → Disjoint (Lay i) (Lay j))
    (hcover : ∀ v, v ∉ W ↔ ∃ i, 1 ≤ i ∧ i ≤ t ∧ v ∈ Lay i)
    (f : ∀ i, ↥(Lay i) → ↥(Lay (i + 1))) (hf : ∀ i ≤ t, Function.Bijective (f i))
    (hadj : ∀ i ≤ t, ∀ x : ↥(Lay i), G.Adj (x : V) (f i x : V)) (h3 : 3 ≤ Fintype.card V) :
    G.IsHamiltonian :=
  chain_ham G W A B hR t Lay h0 hlast hdisj hcover f hf hadj h3
