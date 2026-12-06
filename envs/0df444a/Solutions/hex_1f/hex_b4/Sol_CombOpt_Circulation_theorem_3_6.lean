-- Prove2me | solution 1 for CombOpt.Circulation.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:18:01.868631+00:00
-- url     : https://prove2.me/submissions/23c22a79-c528-43da-be0c-8b4947d97177

import Mathlib
import Definitions.hex_5a.hex_90.Def_CombOpt_Circulation_MultiDigraph
import Definitions.hex_36.hex_ff.Def_CombOpt_Circulation_IsFeasibleFlow
import Definitions.hex_19.hex_58.Def_CombOpt_Circulation_IsMaximumFlow
import Definitions.hex_0e.hex_53.Def_CombOpt_Circulation_IsAugmentingPath
import Theorems.hex_ad.hex_06.Thm_CombOpt_Circulation_proposition_3_3

open scoped ENNReal
open CombOpt.Circulation
open scoped ENNReal
private theorem excess_affine {V E : Type*} [Fintype E] [DecidableEq V]
    (G : MultiDigraph V E) (x y : E → ℝ) (t : ℝ) (v : V) :
    excess G (fun e => x e + t * y e) v = excess G x v + t * excess G y v := by
  simp only [excess, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem excess_single {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiDigraph V E) (e₀ : E) (v : V) :
    excess G (fun e => if e = e₀ then (1 : ℝ) else 0) v =
      (if v = G.head e₀ then (1 : ℝ) else 0) - (if v = G.tail e₀ then 1 else 0) := by
  simp [excess, eq_comm]

private theorem solution_small_step {V E : Type*} [Fintype E] [DecidableEq V]
    (G : MultiDigraph V E) (u : E → ℝ≥0∞) {r s : V} {x y : E → ℝ}
    (hx : IsFeasibleFlow G u r s x)
    (hpos : ∀ e, 0 < y e → (x e : EReal) < (u e : EReal))
    (hneg : ∀ e, y e < 0 → 0 < x e) :
    ∃ t : ℝ, 0 < t ∧ ∀ e, 0 ≤ x e + t * y e ∧ ((x e + t * y e : ℝ) : EReal) ≤ u e := by
  classical
  have localBound (e : E) : ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t → t ≤ a →
      0 ≤ x e + t * y e ∧ ((x e + t * y e : ℝ) : EReal) ≤ u e := by
    by_cases hy : 0 < y e
    · by_cases hu : u e = ∞
      · exact ⟨1, zero_lt_one, fun t ht _ =>
          ⟨add_nonneg (hx.2 e).1 (mul_nonneg ht hy.le), by simp [hu]⟩⟩
      · have hg : x e < (u e).toReal := by
          have := hpos e hy
          rwa [← EReal.coe_ennreal_toReal hu, EReal.coe_lt_coe_iff] at this
        refine ⟨((u e).toReal - x e) / y e, div_pos (sub_pos.mpr hg) hy, ?_⟩
        intro t ht hta
        refine ⟨add_nonneg (hx.2 e).1 (mul_nonneg ht hy.le), ?_⟩
        rw [← EReal.coe_ennreal_toReal hu, EReal.coe_le_coe_iff]
        have := (le_div_iff₀ hy).mp hta
        linarith
    · have hyn : y e ≤ 0 := le_of_not_gt hy
      have hcap (t : ℝ) (ht : 0 ≤ t) : ((x e + t * y e : ℝ) : EReal) ≤ u e :=
        (EReal.coe_le_coe_iff.mpr (by linarith [mul_nonpos_of_nonneg_of_nonpos ht hyn])).trans
          (hx.2 e).2
      rcases hyn.lt_or_eq with hl | he
      · refine ⟨x e / (-y e), div_pos (hneg e hl) (neg_pos.mpr hl), ?_⟩
        intro t ht ht'
        have := (le_div_iff₀ (neg_pos.mpr hl)).mp ht'
        exact ⟨by linarith, hcap t ht⟩
      · exact ⟨1, zero_lt_one, fun t ht _ => ⟨by simpa [he] using (hx.2 e).1, hcap t ht⟩⟩
  choose a ha using localBound
  by_cases hempty : IsEmpty E
  · exact ⟨1, zero_lt_one, fun e => (hempty.false e).elim⟩
  · have hn : Nonempty E := not_isEmpty_iff.mp hempty
    obtain ⟨e₀, _, he₀⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    exact ⟨a e₀, (ha e₀).1, fun e => (ha e).2 _ (ha e₀).1.le (he₀ e (Finset.mem_univ _))⟩

theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiDigraph V E) (u : E → ℝ≥0∞) {r s : V} (hrs : r ≠ s) {x : E → ℝ}
    (hx : IsFeasibleFlow G u r s x) :
    IsMaximumFlow G u r s x ↔ ¬ ∃ p, IsAugmentingPath G u x r s p := by
  classical
  constructor
  · intro hmax
    -- The direction carried by a residual walk preserves flow at every interior vertex.
    let Reach (w : V) : Prop := ∃ y : E → ℝ,
      (∀ v, excess G y v = (if v = w then 1 else 0) - (if v = r then 1 else 0)) ∧
      (∀ e, 0 < y e → (x e : EReal) < (u e : EReal)) ∧ (∀ e, y e < 0 → 0 < x e)
    have hr : Reach r := ⟨fun _ => 0, fun v => by simp [excess], by simp, by simp⟩
    have extend (e₀ : E) (ε : ℝ) (v w : V)
        (hv : Reach v)
        (hnet : ∀ z, ε * ((if z = G.head e₀ then 1 else 0) - (if z = G.tail e₀ then 1 else 0)) =
          (if z = w then 1 else 0) - (if z = v then 1 else 0))
        (hf : 0 < ε → (x e₀ : EReal) < (u e₀ : EReal)) (hb : ε < 0 → 0 < x e₀) : Reach w := by
      obtain ⟨y, hy, hp, hn⟩ := hv
      refine ⟨fun e => y e + ε * (if e = e₀ then 1 else 0), fun z => ?_, ?_, ?_⟩
      · rw [excess_affine, hy, excess_single, hnet]
        ring
      · intro e h
        by_cases he : e = e₀
        · subst e
          have h' : 0 < y e₀ + ε := by simpa using h
          by_cases hh : 0 < y e₀
          · exact hp _ hh
          · exact hf (by linarith)
        · exact hp e (by simpa [he] using h)
      · intro e h
        by_cases he : e = e₀
        · subst e
          have h' : y e₀ + ε < 0 := by simpa using h
          by_cases hh : y e₀ < 0
          · exact hn _ hh
          · exact hb (by linarith)
        · exact hn e (by simpa [he] using h)
    have walk {a b : V} {p : List (E × Bool)} (hp : IsPath G a p b) (hi : IsIncrementing u x p) (ha : Reach a) : Reach b := by
      induction p generalizing a with
      | nil => exact (show a = b from hp) ▸ ha
      | cons head tail ih =>
        obtain ⟨e,dir⟩ := head
        have it : IsIncrementing u x tail := fun j => ⟨fun h => (hi j).1 (List.mem_cons_of_mem _ h),fun h => (hi j).2 (List.mem_cons_of_mem _ h)⟩
        cases dir with
        | false =>
          obtain ⟨h,rne,hp⟩ := hp; subst a
          exact ih hp it (extend e (-1) _ _ ha (by intro; ring) (by norm_num) (fun _ => (hi e).2 (by simp)))
        | true =>
          obtain ⟨h,hp⟩ := hp; subst a
          exact ih hp it (extend e 1 _ _ ha (by simp) (fun _ => (hi e).1 (by simp)) (by norm_num))
    rintro ⟨p,hp,hi⟩; obtain ⟨y,hy,hpos,hneg⟩ := walk hp hi hr
    obtain ⟨t,ht,hb⟩ := solution_small_step G u hx hpos hneg
    have flow : IsFeasibleFlow G u r s (fun e => x e+t*y e) := by
      refine ⟨fun v hv1 hv2 => ?_,hb⟩; rw [excess_affine,hx.1 v hv1 hv2,hy]; simp [hv1,hv2]
    have hh := hmax.2 _ flow; rw [excess_affine,hy] at hh; simp [hrs.symm] at hh; linarith
  · intro none
    let S (v : V) := ∃ p, IsAugmentingPath G u x v s p
    let R : Finset V := Finset.univ.filter (fun v => ¬ S v)
    have mem (v : V) : v ∈ R ↔ ¬ S v := by simp [R]
    have hr : r ∈ R := (mem r).mpr none
    have hs : s ∉ R := fun h => (mem s).mp h ⟨[],rfl,by simp [IsIncrementing]⟩
    have inc {p : List (E × Bool)} (hi : IsIncrementing u x p) (e : E) (dir : Bool)
        (hf : dir = true → (x e : EReal) < u e) (hb : dir = false → 0 < x e) : IsIncrementing u x ((e,dir)::p) := by
      intro j; constructor
      · intro h; rcases List.mem_cons.mp h with h|h
        · cases h; exact hf rfl
        · exact (hi j).1 h
      · intro h; rcases List.mem_cons.mp h with h|h
        · cases h; exact hb rfl
        · exact (hi j).2 h
    have sat (e) (he : e ∈ delta G R) : (u e : EReal) ≤ x e := by
      have hends : G.tail e ∈ R ∧ G.head e ∉ R := by simpa [delta] using he
      obtain ⟨p,hp,hi⟩ : S (G.head e) := Classical.byContradiction (fun h => hends.2 ((mem _).mpr h))
      by_contra! bad; exact (mem _).mp hends.1 ⟨(e,true)::p,⟨rfl,hp⟩,inc hi e true (fun _ => bad) (by simp)⟩
    have back (e) (he : e ∈ delta G Rᶜ) : x e = 0 := by
      have hends : G.tail e ∉ R ∧ G.head e ∈ R := by simpa [delta] using he
      obtain ⟨p,hp,hi⟩ : S (G.tail e) := Classical.byContradiction (fun h => hends.1 ((mem _).mpr h))
      have ne : G.tail e ≠ G.head e := fun h => hends.1 (h ▸ hends.2)
      apply le_antisymm _ (hx.2 e).1; by_contra! bad
      exact (mem _).mp hends.2 ⟨(e,false)::p,⟨rfl,ne,hp⟩,inc hi e false (by simp) (fun _ => bad)⟩
    refine ⟨hx,fun y hy => ?_⟩
    rw [← CombOpt.Circulation.proposition_3_3 G hr hs hy.1,← CombOpt.Circulation.proposition_3_3 G hr hs hx.1]
    apply sub_le_sub
    · exact Finset.sum_le_sum fun e he => EReal.coe_le_coe_iff.mp ((hy.2 e).2.trans (sat e he))
    · exact Finset.sum_le_sum fun e he => (back e he).symm ▸ (hy.2 e).1
