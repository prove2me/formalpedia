-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.leaf_mem_of_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:05:00.967326+00:00
-- url     : https://prove2.me/submissions/9643c0a6-1685-48c5-ad48-5733e98f2360

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem eb_eq_sum (S T : Finset V) :
    edgesBetween G S T = ∑ u ∈ S, (T.filter (fun v => G.Adj u v)).card := by
  unfold edgesBetween
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.card_filter]

theorem eb_symm (S T : Finset V) : edgesBetween G S T = edgesBetween G T S := by
  unfold edgesBetween
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp; simp at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _ q _ h; simp [Prod.ext_iff] at h ⊢; exact ⟨h.2, h.1⟩
  · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩; simp at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩

theorem degree_split (S : Finset V) (u : V) :
    G.degree u = (S.filter (fun v => G.Adj u v)).card + (Sᶜ.filter (fun v => G.Adj u v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Finset.card_filter, Finset.card_filter]
  exact (Finset.sum_add_sum_compl S _).symm

theorem vol_split (S : Finset V) : vol G S = edgesBetween G S S + edgesBetween G S Sᶜ := by
  rw [eb_eq_sum, eb_eq_sum, ← Finset.sum_add_distrib]
  unfold vol
  exact Finset.sum_congr rfl (fun u _ => degree_split G S u)

theorem vol_compl_split (S : Finset V) :
    vol G Sᶜ = edgesBetween G Sᶜ Sᶜ + edgesBetween G S Sᶜ := by
  have h := vol_split G Sᶜ
  rw [compl_compl, eb_symm G Sᶜ S] at h
  exact h

theorem vol_add_compl (S : Finset V) : vol G S + vol G Sᶜ = 2 * numEdges G := by
  unfold vol numEdges
  rw [Finset.sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges]

theorem mem_properSets (S : Finset V) : S ∈ properSets V ↔ S.Nonempty ∧ S ≠ univ := by
  simp [properSets]

theorem cond_le (S : Finset V) (hS : S ∈ properSets V) : conductance G ≤ condSet G S := by
  unfold conductance
  rw [dif_pos ⟨S, hS⟩]
  exact Finset.inf'_le _ hS

theorem cond_exists (h : (properSets V).Nonempty) :
    ∃ S ∈ properSets V, conductance G = condSet G S := by
  unfold conductance
  rw [dif_pos h]
  obtain ⟨S, hS, e⟩ := Finset.exists_mem_eq_inf' h (condSet G)
  exact ⟨S, hS, e⟩

theorem le_cond (h : (properSets V).Nonempty) (c : ℚ)
    (hc : ∀ S ∈ properSets V, c ≤ condSet G S) : c ≤ conductance G := by
  unfold conductance
  rw [dif_pos h]
  exact (Finset.le_inf'_iff h _).mpr hc

theorem cond_of_empty (h : ¬ (properSets V).Nonempty) : conductance G = 0 := by
  unfold conductance
  rw [dif_neg h]

end BL
end BassanSimonSkermanSpiro2026

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `h_G = 1`, then for every edge `uv` every other edge meets `{u, v}`. -/
theorem edges_meet (h : conductance G = 1) (u v : V) (huv : G.Adj u v) :
    ∀ x y, G.Adj x y → x = u ∨ x = v ∨ y = u ∨ y = v := by
  have hne : u ≠ v := huv.ne
  have hprop : (properSets V).Nonempty := by
    by_contra hc
    rw [cond_of_empty G hc] at h
    norm_num at h
  by_cases hS : ({u, v} : Finset V) = univ
  · intro x y _
    have hx : x ∈ ({u, v} : Finset V) := by rw [hS]; exact mem_univ x
    simp only [mem_insert, mem_singleton] at hx
    tauto
  · have hmem : ({u, v} : Finset V) ∈ properSets V := by
      rw [mem_properSets]; exact ⟨⟨u, by simp⟩, hS⟩
    have hc := cond_le G _ hmem
    rw [h] at hc
    unfold condSet at hc
    rw [← Nat.cast_min] at hc
    have hpos : 0 < min (vol G {u, v}) (vol G ({u, v} : Finset V)ᶜ) := by
      rcases Nat.eq_zero_or_pos (min (vol G {u, v}) (vol G ({u, v} : Finset V)ᶜ)) with h0 | h0
      · rw [h0] at hc; norm_num at hc
      · exact h0
    rw [le_div_iff₀ (by exact_mod_cast hpos), one_mul] at hc
    have hc' : min (vol G {u, v}) (vol G ({u, v} : Finset V)ᶜ) ≤
        edgesBetween G {u, v} ({u, v} : Finset V)ᶜ := by exact_mod_cast hc
    have h1 := vol_split G {u, v}
    have h2 := vol_compl_split G {u, v}
    have h3 : 2 ≤ edgesBetween G {u, v} {u, v} := by
      rw [eb_eq_sum, Finset.sum_pair hne]
      have a1 : 0 < (({u, v} : Finset V).filter (fun w => G.Adj u w)).card :=
        Finset.card_pos.mpr ⟨v, by simp [huv]⟩
      have a2 : 0 < (({u, v} : Finset V).filter (fun w => G.Adj v w)).card :=
        Finset.card_pos.mpr ⟨u, by simp [huv.symm]⟩
      omega
    have h4 : edgesBetween G ({u, v} : Finset V)ᶜ ({u, v} : Finset V)ᶜ = 0 := by
      rcases min_choice (vol G {u, v}) (vol G ({u, v} : Finset V)ᶜ) with hm | hm
      · rw [hm] at hc'; omega
      · rw [hm] at hc'; omega
    intro x y hxy
    by_contra hcon
    have hx : x ∈ ({u, v} : Finset V)ᶜ := by
      simp only [mem_compl, mem_insert, mem_singleton]; tauto
    have hy : y ∈ ({u, v} : Finset V)ᶜ := by
      simp only [mem_compl, mem_insert, mem_singleton]; tauto
    unfold edgesBetween at h4
    rw [Finset.card_eq_zero] at h4
    have : (x, y) ∈ ((({u, v} : Finset V)ᶜ ×ˢ ({u, v} : Finset V)ᶜ).filter
        (fun p => G.Adj p.1 p.2)) := by
      rw [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hx, hy⟩, hxy⟩
    rw [h4] at this
    exact absurd this (Finset.notMem_empty _)

/-- A graph without isolated vertices whose edges pairwise meet is a star or a triangle. -/
theorem star_or_triangle (hG : NoIsolated G) (hV : Nonempty V)
    (hQ : ∀ u v, G.Adj u v → ∀ x y, G.Adj x y → x = u ∨ x = v ∨ y = u ∨ y = v) :
    IsStar G ∨ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3))) := by
  have hnb : ∀ w : V, ∃ y, G.Adj w y := by
    intro w
    have := hG w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at this
    obtain ⟨y, hy⟩ := this
    exact ⟨y, by simpa using hy⟩
  have hstar : ∀ c : V, (∀ x y, G.Adj x y → x = c ∨ y = c) → IsStar G := by
    intro c hc
    refine ⟨c, fun a b => ⟨fun hab => ⟨hab.ne, hc a b hab⟩, ?_⟩⟩
    rintro ⟨hab, rfl | rfl⟩
    · obtain ⟨y, hy⟩ := hnb b
      rcases hc b y hy with h | h
      · exact absurd h.symm hab
      · subst h; exact hy.symm
    · obtain ⟨y, hy⟩ := hnb a
      rcases hc a y hy with h | h
      · exact absurd h hab
      · subst h; exact hy
  obtain ⟨w0⟩ := hV
  obtain ⟨v, huv⟩ := hnb w0
  -- rename: the edge is `u v` with `u = w0`
  generalize w0 = u at huv
  by_cases h1 : ∀ x y, G.Adj x y → x = u ∨ y = u
  · exact Or.inl (hstar u h1)
  by_cases h2 : ∀ x y, G.Adj x y → x = v ∨ y = v
  · exact Or.inl (hstar v h2)
  right
  -- an edge avoiding `u` and an edge avoiding `v`
  have e1 : ∃ w, G.Adj v w ∧ w ≠ u := by
    by_contra hcon
    apply h1
    intro x y hxy
    by_contra hx
    have hxu : x ≠ u := fun h => hx (Or.inl h)
    have hyu : y ≠ u := fun h => hx (Or.inr h)
    rcases hQ u v huv x y hxy with h | h | h | h
    · exact hxu h
    · subst h; exact hcon ⟨y, hxy, hyu⟩
    · exact hyu h
    · subst h; exact hcon ⟨x, hxy.symm, hxu⟩
  have e2 : ∃ w, G.Adj u w ∧ w ≠ v := by
    by_contra hcon
    apply h2
    intro x y hxy
    by_contra hx
    have hxv : x ≠ v := fun h => hx (Or.inl h)
    have hyv : y ≠ v := fun h => hx (Or.inr h)
    rcases hQ u v huv x y hxy with h | h | h | h
    · subst h; exact hcon ⟨y, hxy, hyv⟩
    · exact hxv h
    · subst h; exact hcon ⟨x, hxy.symm, hxv⟩
    · exact hyv h
  obtain ⟨w, hvw, hwu⟩ := e1
  obtain ⟨w', huw', hw'v⟩ := e2
  have huv' : u ≠ v := huv.ne
  have hvw' : v ≠ w := hvw.ne
  have hww : w' = w := by
    rcases hQ v w hvw u w' huw' with h | h | h | h
    · exact absurd h huv'
    · exact absurd h.symm hwu
    · exact absurd h hw'v
    · exact h
  subst hww
  -- every vertex is one of `u, v, w'`
  have hall : ∀ z : V, z = u ∨ z = v ∨ z = w' := by
    intro z
    by_contra hz
    obtain ⟨y, hy⟩ := hnb z
    have a1 := hQ u v huv z y hy
    have a2 := hQ v w' hvw z y hy
    have a3 := hQ u w' huw' z y hy
    have z1 : z ≠ u := fun h => hz (Or.inl h)
    have z2 : z ≠ v := fun h => hz (Or.inr (Or.inl h))
    have z3 : z ≠ w' := fun h => hz (Or.inr (Or.inr h))
    rcases a1 with h | h | h | h
    · exact z1 h
    · exact z2 h
    · subst h
      rcases a2 with h | h | h | h
      · exact z2 h
      · exact z3 h
      · exact huv' h
      · exact hwu h.symm
    · subst h
      rcases a3 with h | h | h | h
      · exact z1 h
      · exact z3 h
      · exact huv' h.symm
      · exact hvw' h
  have htop : G = ⊤ := by
    ext a b
    simp only [SimpleGraph.top_adj]
    constructor
    · exact fun h => h.ne
    · intro hab
      rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact huw'
      · exact huv.symm
      · exact absurd rfl hab
      · exact hvw
      · exact huw'.symm
      · exact hvw.symm
      · exact absurd rfl hab
  have hcard : Fintype.card V = 3 := by
    have huniv : (univ : Finset V) = {u, v, w'} := by
      ext z
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      exact hall z
    rw [← Finset.card_univ, huniv]
    rw [Finset.card_insert_of_notMem (by simp [huv', hwu.symm]),
      Finset.card_insert_of_notMem (by simp [hvw']), Finset.card_singleton]
  subst htop
  exact ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFinOfCardEq hcard)⟩

theorem conductance_eq_one' (hG : NoIsolated G) (h : conductance G = 1) :
    IsStar G ∨ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3))) := by
  have hprop : (properSets V).Nonempty := by
    by_contra hc
    rw [cond_of_empty G hc] at h
    norm_num at h
  obtain ⟨S, hS⟩ := hprop
  rw [mem_properSets] at hS
  obtain ⟨⟨a, _⟩, _⟩ := hS
  exact star_or_triangle G hG ⟨a⟩ (fun u v huv => edges_meet G h u v huv)

end BL
end BassanSimonSkermanSpiro2026

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem star_of_center (hG : NoIsolated G) (c : V) (hc : ∀ x y, G.Adj x y → x = c ∨ y = c) :
    IsStar G := by
  have hnb : ∀ w : V, ∃ y, G.Adj w y := by
    intro w
    have := hG w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at this
    obtain ⟨y, hy⟩ := this
    exact ⟨y, by simpa using hy⟩
  refine ⟨c, fun a b => ⟨fun hab => ⟨hab.ne, hc a b hab⟩, ?_⟩⟩
  rintro ⟨hab, rfl | rfl⟩
  · obtain ⟨y, hy⟩ := hnb b
    rcases hc b y hy with h | h
    · exact absurd h.symm hab
    · subst h; exact hy.symm
  · obtain ⟨y, hy⟩ := hnb a
    rcases hc a y hy with h | h
    · exact absurd h hab
    · subst h; exact hy

theorem leaf_nbr (u v : V) (hu : G.degree u = 1) (huv : G.Adj u v) : ∀ y, G.Adj u y → y = v := by
  intro y hy
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hu
  obtain ⟨w, hw⟩ := hu
  have h1 : v ∈ G.neighborFinset u := by simpa using huv
  have h2 : y ∈ G.neighborFinset u := by simpa using hy
  rw [hw] at h1 h2
  rw [Finset.mem_singleton] at h1 h2
  rw [h1, h2]

/-- A graph with a leaf that is not a star has conductance different from `1`. -/
theorem cond_ne_one_of_leaf (hG : NoIsolated G) (hstar : ¬ IsStar G) (u v : V)
    (hu : G.degree u = 1) (huv : G.Adj u v) : conductance G ≠ 1 := by
  intro h
  apply hstar
  apply star_of_center G hG v
  intro x y hxy
  rcases edges_meet G h u v huv x y hxy with h1 | h1 | h1 | h1
  · subst h1; right; exact leaf_nbr G x v hu huv y hxy
  · left; exact h1
  · subst h1; left; exact leaf_nbr G y v hu huv x hxy.symm
  · right; exact h1

/-- Moving a leaf to the side of its neighbour removes exactly one crossing edge. -/
theorem eb_insert_leaf (S : Finset V) (u v : V) (hnb : ∀ y, G.Adj u y → y = v)
    (huv : G.Adj u v) (hv : v ∈ S) (huS : u ∉ S) :
    edgesBetween G S Sᶜ = edgesBetween G (insert u S) (insert u S)ᶜ + 1 := by
  rw [eb_symm G S Sᶜ, eb_symm G (insert u S) (insert u S)ᶜ, eb_eq_sum, eb_eq_sum,
    Finset.compl_insert]
  rw [← Finset.add_sum_erase Sᶜ _ (by simpa using huS : u ∈ Sᶜ)]
  have h1 : (S.filter (fun x => G.Adj u x)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨v, ?_⟩
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨_, hx⟩; exact hnb x hx
    · rintro rfl; exact ⟨hv, huv⟩
  rw [h1, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  congr 1
  ext x
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨hx, hxy⟩; exact ⟨Or.inr hx, hxy⟩
  · rintro ⟨hx | hx, hxy⟩
    · exfalso
      subst hx
      have hyv := hnb y hxy.symm
      subst hyv
      simp only [mem_erase, mem_compl] at hy
      exact hy.2 hv
    · exact ⟨hx, hxy⟩

theorem leaf_mem' (hG : NoIsolated G) (hstar : ¬ IsStar G) (S : Finset V)
    (hS : S ∈ properSets V) (hopt : condSet G S = conductance G) (u v : V)
    (hu : G.degree u = 1) (huv : G.Adj u v) (hv : v ∈ S) : u ∈ S := by
  by_contra huS
  have hne1 := cond_ne_one_of_leaf G hG hstar u v hu huv
  have hnb := leaf_nbr G u v hu huv
  have ha := vol_split G S
  have hb := vol_compl_split G S
  have hE1 : 1 ≤ edgesBetween G S Sᶜ := by
    unfold edgesBetween
    apply Finset.card_pos.mpr
    exact ⟨(v, u), by simp [hv, huS, huv.symm]⟩
  have hvolS' : vol G (insert u S) = vol G S + 1 := by
    unfold vol; rw [Finset.sum_insert huS, hu]; omega
  have hsum := vol_add_compl G S
  have hsum' := vol_add_compl G (insert u S)
  have hES' := eb_insert_leaf G S u v hnb huv hv huS
  rw [← hopt] at hne1
  unfold condSet at hopt hne1
  rw [← Nat.cast_min] at hopt hne1
  -- abbreviations
  generalize hEdef : edgesBetween G S Sᶜ = E at *
  generalize hadef : vol G S = a at *
  generalize hbdef : vol G Sᶜ = b at *
  generalize hIdef : edgesBetween G Sᶜ Sᶜ = I at *
  generalize hE'def : edgesBetween G (insert u S) (insert u S)ᶜ = E' at *
  generalize hb'def : vol G (insert u S)ᶜ = b' at *
  have hbb : b = b' + 1 := by omega
  by_cases hS' : insert u S = univ
  · -- then `Sᶜ = {u}` and `h_G(S) = 1`
    have hb0 : b' = 0 := by
      rw [← hb'def, hS']; simp [vol]
    apply hne1
    have hb1 : b = 1 := by omega
    have hE : E = 1 := by omega
    have hmin : min a b = 1 := by rw [hb1]; exact min_eq_right (by omega)
    rw [hmin, hE]; norm_num
  · have hmem : insert u S ∈ properSets V := by
      rw [mem_properSets]; exact ⟨⟨u, mem_insert_self u S⟩, hS'⟩
    have hle := cond_le G _ hmem
    unfold condSet at hle
    rw [← Nat.cast_min, hE'def, hvolS', hb'def, ← hopt] at hle
    by_cases hcase : I = 0 ∧ b ≤ a
    · apply hne1
      have hEb : E = b := by omega
      have hmin : min a b = b := min_eq_right hcase.2
      rw [hmin, hEb]
      have : (b : ℚ) ≠ 0 := by
        have : 0 < b := by omega
        exact_mod_cast this.ne'
      exact div_self this
    · -- strict improvement
      have hlt : (E' : ℚ) / ((min (a + 1) b' : ℕ) : ℚ) < (E : ℚ) / ((min a b : ℕ) : ℚ) := by
        rcases Nat.lt_or_ge a b with hab | hab
        · have hmin : min a b = a := min_eq_left hab.le
          have hM : a ≤ min (a + 1) b' := le_min (by omega) (by omega)
          have ha0 : 0 < a := by omega
          rw [hmin, div_lt_div_iff₀ (by exact_mod_cast lt_of_lt_of_le ha0 hM)
            (by exact_mod_cast ha0)]
          have h1 : ((E' : ℕ) : ℚ) * a < (E : ℚ) * a := by
            have : E' < E := by omega
            have h2 : (E' : ℚ) < E := by exact_mod_cast this
            have h3 : (0 : ℚ) < a := by exact_mod_cast ha0
            exact mul_lt_mul_of_pos_right h2 h3
          have h4 : (E : ℚ) * a ≤ (E : ℚ) * ((min (a + 1) b' : ℕ) : ℚ) := by
            have : (a : ℚ) ≤ ((min (a + 1) b' : ℕ) : ℚ) := by exact_mod_cast hM
            exact mul_le_mul_of_nonneg_left this (by positivity)
          linarith
        · have hI : 0 < I := by
            rcases Nat.eq_zero_or_pos I with h0 | h0
            · exact absurd ⟨h0, hab⟩ hcase
            · exact h0
          have hmin : min a b = b := min_eq_right hab
          have hM : min (a + 1) b' = b' := min_eq_right (by omega)
          have hb'0 : 0 < b' := by omega
          have hb0 : 0 < b := by omega
          rw [hmin, hM, div_lt_div_iff₀ (by exact_mod_cast hb'0) (by exact_mod_cast hb0)]
          have : E' * b < E * b' := by
            have e1 : E = E' + 1 := by omega
            subst e1; subst hbb
            have : E' + 1 ≤ b' := by omega
            nlinarith
          exact_mod_cast this
      exact absurd hle (not_le.mpr hlt)

end BL
end BassanSimonSkermanSpiro2026

open BassanSimonSkermanSpiro2026


theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (hstar : ¬ IsStar G) (S : Finset V)
    (hS : S ∈ properSets V) (hopt : condSet G S = conductance G) (u v : V)
    (hu : G.degree u = 1) (huv : G.Adj u v) (hv : v ∈ S) : u ∈ S :=
  BL.leaf_mem' G hG hstar S hS hopt u v hu huv hv
