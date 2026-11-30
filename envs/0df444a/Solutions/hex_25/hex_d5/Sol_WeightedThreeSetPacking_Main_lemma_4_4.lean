-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:00:18.274493+00:00
-- url     : https://prove2.me/submissions/9087180f-5166-4fb0-ae8a-e391827e1652

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis
import Theorems.hex_fe.hex_6b.Thm_WeightedThreeSetPacking_Main_lemma_3_2
import Theorems.hex_04.hex_8c.Thm_WeightedThreeSetPacking_Main_lemma_4_2
import Theorems.hex_86.hex_e1.Thm_WeightedThreeSetPacking_Main_lemma_4_3

open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace L46Aux
variable {V : Type} [Fintype V] [DecidableEq V]

theorem remaining_succ_subset (D : Analysis V) (i : ℕ) :
    remaining D (i+1) ⊆ remaining D i := by
  intro x hx
  simp only [remaining, Finset.mem_filter] at hx
  exact hx.1

theorem remaining_subset_A (D : Analysis V) : ∀ i, remaining D i ⊆ D.A
  | 0 => by simp [remaining]
  | i+1 => (remaining_succ_subset D i).trans (remaining_subset_A D i)

theorem linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hl : linked D i I u w) : linked D i J u w :=
  ⟨h hl.1, h hl.2.1, hl.2.2⟩

theorem linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : linked D i I u w) : linked D i I w u := by
  obtain ⟨hu, hw, e, he, hl, h⟩ := h
  exact ⟨hw, hu, e, he, hl, h.symm⟩

theorem rtg_linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i I) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (linked_symm D i I hbc) ih

theorem rtg_linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hr : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i J) u w := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (linked_mono D i h hbc)

theorem component_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) (v : V) :
    component D i I v ⊆ component D i J v := by
  intro u hu
  simp only [component, Finset.mem_filter] at hu ⊢
  exact ⟨h hu.1, rtg_linked_mono D i h hu.2⟩

theorem component_eq_of_reach (D : Analysis V) (i : ℕ) (I : Finset V) {v w : V}
    (h : Relation.ReflTransGen (linked D i I) v w) :
    component D i I w = component D i I v := by
  ext u
  simp only [component, Finset.mem_filter]
  constructor
  · rintro ⟨hu, h2⟩; exact ⟨hu, h.trans h2⟩
  · rintro ⟨hu, h2⟩; exact ⟨hu, (rtg_linked_symm D i I h).trans h2⟩

theorem remaining_three_eq (D : Analysis V) :
    remaining D 3 = (remaining D 2).filter (fun v =>
      (component D 3 (remaining D 2) v).card < D.cutoff ∧
      (2 = 0 ∨ component D 3 (remaining D 2) v = component D 3 D.A v)) := rfl

theorem mem_remaining_three (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    v ∈ remaining D 2 ∧ (component D 3 (remaining D 2) v).card < D.cutoff ∧
      component D 3 (remaining D 2) v = component D 3 D.A v := by
  rw [remaining_three_eq, Finset.mem_filter] at hv
  exact ⟨hv.1, hv.2.1, hv.2.2.resolve_left (by norm_num)⟩

/-- For a vertex of `remaining D 3`, its layer-3 component inside `remaining D 3`
equals its layer-3 component in all of `A`. -/
theorem component_three_eq (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    component D 3 (remaining D 3) v = component D 3 D.A v := by
  obtain ⟨hv2, hcard, hcomp⟩ := mem_remaining_three D hv
  have hR2A := remaining_subset_A D 2
  have key : ∀ w, Relation.ReflTransGen (linked D 3 (remaining D 2)) v w →
      w ∈ remaining D 3 ∧ Relation.ReflTransGen (linked D 3 (remaining D 3)) v w := by
    intro w hw
    induction hw with
    | refl => exact ⟨hv, Relation.ReflTransGen.refl⟩
    | @tail b c hvb hbc ih =>
      have hc2 : c ∈ remaining D 2 := hbc.2.1
      have hreach : Relation.ReflTransGen (linked D 3 (remaining D 2)) v c := hvb.tail hbc
      have e1 := component_eq_of_reach D 3 _ hreach
      have e2 := component_eq_of_reach D 3 D.A
        (rtg_linked_mono D 3 hR2A hreach)
      have hc3 : c ∈ remaining D 3 := by
        rw [remaining_three_eq, Finset.mem_filter]
        refine ⟨hc2, by rw [e1]; exact hcard, Or.inr (by rw [e1, e2]; exact hcomp)⟩
      exact ⟨hc3, ih.2.tail ⟨ih.1, hc3, hbc.2.2⟩⟩
  apply Finset.Subset.antisymm
  · exact component_mono D 3 (remaining_subset_A D 3) v
  · rw [← hcomp]
    intro u hu
    simp only [component, Finset.mem_filter] at hu ⊢
    exact key u hu.2

theorem finalComponent_spec (D : Analysis V) {T : Finset V} (hT : FinalComponent D T) :
    ∃ v ∈ remaining D 3, T = component D 3 D.A v ∧ T ⊆ D.A ∧ T.card < D.cutoff := by
  obtain ⟨v, hv, rfl⟩ := hT
  obtain ⟨-, hcard, hcomp⟩ := mem_remaining_three D hv
  refine ⟨v, hv, component_three_eq D hv, ?_, ?_⟩
  · intro u hu; exact remaining_subset_A D 3 (Finset.mem_filter.1 hu).1
  · rw [component_three_eq D hv, ← hcomp]; exact hcard

theorem mem_neighbors (D : Analysis V) (X Y : Finset V) (y : V) :
    y ∈ neighbors D X Y ↔ y ∈ Y ∧ (y ∈ X ∨ ∃ x ∈ X, D.graph.Adj x y) := by
  simp [neighbors]

theorem mem_claw (D : Analysis V) (u o : V) :
    o ∈ claw D u ↔ o ∈ D.O ∧ D.center o = u := by
  simp [claw]

/-- Claw members are the center or adjacent to it. -/
theorem claw_adj (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) : u ∈ D.A ∧ (o = u ∨ D.graph.Adj o u) := by
  rw [mem_claw] at ho
  have h := (hvalid.2.2.2.2.2 o ho.1).1
  rw [ho.2, mem_neighbors] at h
  rcases h with ⟨hu, h | ⟨x, hx, hadj⟩⟩
  · exact ⟨hu, Or.inl (Finset.mem_singleton.1 h).symm⟩
  · rw [Finset.mem_singleton] at hx; subst hx; exact ⟨hu, Or.inr hadj⟩

theorem claw_common (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) (hoA : o ∈ D.A) : o = u := by
  obtain ⟨huA, h | h⟩ := claw_adj D hvalid ho
  · exact h
  · exact absurd h (hvalid.2.1 o hoA u huA (D.graph.ne_of_adj h))

theorem claw_card (D : Analysis V) (hvalid : ValidAnalysis D) {u : V} (hu : u ∈ D.A) :
    (claw D u).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) (hvalid.2.2.2.2.1 u hu)
  intro o ho
  have hoO := ((mem_claw D u o).1 ho).1
  rw [mem_neighbors]
  rcases (claw_adj D hvalid ho).2 with h | h
  · exact ⟨hoO, Or.inl (by simp [h])⟩
  · exact ⟨hoO, Or.inr ⟨u, by simp, h.symm⟩⟩

theorem s0_ge : (18 : ℕ) ≤ 3 * s₀ := by
  norm_num [s₀, layerExchangeRadius, Finset.sum_range_succ]

theorem sqm_nonneg_mono (D : Analysis V) {X Y : Finset V} (h : X ⊆ Y) :
    squareMass D X ≤ squareMass D Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

end L46Aux

namespace L44Aux
variable {V : Type} [Fintype V] [DecidableEq V]
open L46Aux

theorem layerParameters_of_fixed (D : Analysis V) (h : FixedParameters D) :
    LayerParameters D := by
  obtain ⟨hcut, hth⟩ := h
  have ha0 : (0 : ℝ) < a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hs1 : Real.sqrt a < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num [a]
  have hss0 : 0 < Real.sqrt (Real.sqrt a) := Real.sqrt_pos.2 hs0
  have hss1 : Real.sqrt (Real.sqrt a) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hs1
  refine ⟨by omega, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hth i hi]
    interval_cases i <;> simp only [kappa]
    · exact ⟨hss0, hss1⟩
    · exact ⟨hs0, hs1⟩
    · exact ⟨ha0, ha1⟩
    · exact ⟨by positivity, by nlinarith⟩
  · rw [hth (i+1) (by omega), hth i (by omega)]
    interval_cases i <;> simp only [kappa]
    · rw [Real.sq_sqrt hs0.le]
    · rw [Real.sq_sqrt ha0.le]

/-- Each vertex of a nonsingleton final component is an endpoint of an internal arc. -/
theorem exists_incident_arc (D : Analysis V) (T : Finset V) (v0 : V)
    (hT : T = component D 3 D.A v0) (h2 : 2 ≤ T.card) (x : V) (hx : x ∈ T) :
    ∃ e ∈ internalArcs D T 4, e.2.1 = x ∨ e.2.2 = x := by
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ T, y ≠ x := by
    by_contra hc; push Not at hc
    have : T ⊆ {x} := fun y hy => Finset.mem_singleton.2 (hc y hy)
    have := Finset.card_le_card this; simp at this; omega
  have hmem : ∀ u, u ∈ T ↔ u ∈ D.A ∧ Relation.ReflTransGen (linked D 3 D.A) v0 u := by
    intro u; rw [hT]; simp [component]
  have hxr := ((hmem x).1 hx).2
  have hyr := ((hmem y).1 hy).2
  have hxy : Relation.ReflTransGen (linked D 3 D.A) x y :=
    (rtg_linked_symm D 3 D.A hxr).trans hyr
  rcases Relation.ReflTransGen.cases_head hxy with h | ⟨x', hl, -⟩
  · exact absurd h.symm hyx
  · obtain ⟨-, hx'A, e, he, hlay, hend⟩ := hl
    have hx'T : x' ∈ T := (hmem x').2 ⟨hx'A, hxr.tail ⟨((hmem x).1 hx).1, hx'A, e, he, hlay, hend⟩⟩
    refine ⟨e, ?_, ?_⟩
    · simp only [internalArcs, Finset.mem_filter]
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨he, h1 ▸ hx, h2 ▸ hx'T, by omega⟩
      · exact ⟨he, h1 ▸ hx'T, h2 ▸ hx, by omega⟩
    · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2

end L44Aux

open L46Aux L44Aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D)
    (hparameters : FixedParameters D) (hgirth : FinalHighGirth D)
    (T : Finset V) (hfinal : FinalComponent D T)
    (hlocal : SquareLocal D s₀)
    (hnonsingleton : 2 ≤ T.card) :
    slackSum D T ≥ layerCredit D T + (c - 3 * delta) * mass D T := by
  have hLP := layerParameters_of_fixed D hparameters
  have hrad : layerExchangeRadius D.cutoff = s₀ := by rw [hparameters.1]; rfl
  have hsub := lemma_4_3 D hvalid hparameters hgirth T hfinal hlocal hnonsingleton
  have h32 := lemma_3_2 D hvalid hLP hgirth (hrad ▸ hlocal) T hfinal hsub
  obtain ⟨-, h42⟩ := lemma_4_2 D hvalid hparameters hgirth T hfinal
  have hk2 : D.threshold 2 = a := hparameters.2 2 (by norm_num)
  rw [hk2] at h32
  obtain ⟨v0, -, hT, hTA, -⟩ := finalComponent_spec D hfinal
  have ha0 : (0 : ℝ) < a := by norm_num [a]
  have hwpos : ∀ u ∈ D.A, 0 < D.w u := fun u hu => hvalid.1 u (Finset.mem_union_left _ hu)
  -- tail-weight bound
  choose f hf hfx using exists_incident_arc D T v0 hT hnonsingleton
  set E := internalArcs D T 4
  have hEnd : ∀ e ∈ E, e.2.1 ∈ T ∧ e.2.2 ∈ T := by
    intro e he; simp only [E, internalArcs, Finset.mem_filter] at he; exact ⟨he.2.1, he.2.2.1⟩
  have htail : mass D T * a ^ 2 ≤ (1 + a ^ 2) * ∑ e ∈ E, D.w e.2.1 := by
    let F := T.attach.image (fun x => f x.1 x.2)
    have hFE : F ⊆ E := by
      intro e he; simp only [F, Finset.mem_image] at he
      obtain ⟨x, -, rfl⟩ := he; exact hf _ _
    have h1 : mass D T = ∑ e ∈ F, ∑ x ∈ T.attach.filter (fun x => f x.1 x.2 = e), D.w x.1 := by
      rw [mass, ← Finset.sum_attach T (fun x => D.w x)]
      exact (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx) _).symm
    have h2 : ∀ e ∈ F, (∑ x ∈ T.attach.filter (fun x => f x.1 x.2 = e), D.w x.1) * a ^ 2
        ≤ (1 + a ^ 2) * D.w e.2.1 := by
      intro e he
      have heE := hFE he
      obtain ⟨hu, hv⟩ := hEnd e heE
      have hw := h42 e heE
      have hpu := hwpos _ (hTA hu)
      have hpv := hwpos _ (hTA hv)
      have hsub : (T.attach.filter (fun x => f x.1 x.2 = e)).image (fun x => x.1) ⊆ {e.2.1, e.2.2} := by
        intro y hy; simp only [Finset.mem_image, Finset.mem_filter] at hy
        obtain ⟨x, ⟨-, hxe⟩, rfl⟩ := hy
        rcases hfx x.1 x.2 with h | h <;> rw [hxe] at h <;> simp [h]
      have hle : ∑ x ∈ T.attach.filter (fun x => f x.1 x.2 = e), D.w x.1 ≤
          ∑ y ∈ ({e.2.1, e.2.2} : Finset V), D.w y := by
        rw [← Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y hy _ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> linarith)
      have hpair : ∑ y ∈ ({e.2.1, e.2.2} : Finset V), D.w y ≤ D.w e.2.1 + D.w e.2.2 := by
        by_cases heq : e.2.1 = e.2.2
        · rw [heq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; simp; linarith
        · rw [Finset.sum_pair heq]
      have : (D.w e.2.1 + D.w e.2.2) * a ^ 2 ≤ (1 + a ^ 2) * D.w e.2.1 := by nlinarith
      nlinarith [sq_nonneg a]
    calc mass D T * a ^ 2
        = ∑ e ∈ F, (∑ x ∈ T.attach.filter (fun x => f x.1 x.2 = e), D.w x.1) * a ^ 2 := by
          rw [h1, Finset.sum_mul]
      _ ≤ ∑ e ∈ F, (1 + a ^ 2) * D.w e.2.1 := Finset.sum_le_sum h2
      _ ≤ ∑ e ∈ E, (1 + a ^ 2) * D.w e.2.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hFE (fun e he _ => by
            have := hwpos _ (hTA (hEnd e he).1); positivity)
      _ = (1 + a ^ 2) * ∑ e ∈ E, D.w e.2.1 := by rw [Finset.mul_sum]
  have hmT : 0 ≤ mass D T := Finset.sum_nonneg (fun u hu => (hwpos u (hTA hu)).le)
  -- numerics
  have hrho : rho (1 - a) - 3 * (1 - a) = -(1 - a) / a := by
    unfold rho
    rw [show (1:ℝ) - (1 - a) = a by ring]
    have : a ≠ 0 := ha0.ne'
    field_simp
    ring
  rw [hrho] at h32
  have hd : delta = 1 - a := rfl
  have hnum : c - 3 * delta + (1 - a) / a ≤ a * (a ^ 2 / (1 + a ^ 2)) := by
    rw [hd]; norm_num [a, c]
  have hS : a ^ 2 / (1 + a ^ 2) * mass D T ≤ ∑ e ∈ E, D.w e.2.1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have key : (c - 3 * delta) * mass D T ≤ -(1 - a) / a * mass D T + a * ∑ e ∈ E, D.w e.2.1 := by
    have h1 : (c - 3 * delta + (1 - a) / a) * mass D T ≤ a * (a ^ 2 / (1 + a ^ 2)) * mass D T :=
      mul_le_mul_of_nonneg_right hnum hmT
    have h2 : a * (a ^ 2 / (1 + a ^ 2) * mass D T) ≤ a * ∑ e ∈ E, D.w e.2.1 :=
      mul_le_mul_of_nonneg_left hS ha0.le
    have h3 : -(1 - a) / a * mass D T = -((1 - a) / a * mass D T) := by ring
    nlinarith
  rw [ge_iff_le] at h32 ⊢
  linarith
