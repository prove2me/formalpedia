-- Prove2me | solution 1 for CityIndiff.simAdv_queries
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:20:11.364378+00:00
-- url     : https://prove2.me/submissions/d3bc5672-0e30-4f83-8b42-88702da79408

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

namespace CityIndiff
namespace Sol

/-! ## Averages -/

noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem prob_eq_avg {X : Type*} [Fintype X] (E : X → Prop) [DecidablePred E] :
    prob E = avg (fun x => if E x then (1:ℝ) else 0) := by
  classical
  unfold prob avg
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext; simp

theorem avg_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul, div_div,
    mul_comm (Fintype.card Y : ℝ)]

theorem avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

theorem avg_sub {X : Type*} [Fintype X] (f g : X → ℝ) :
    avg f - avg g = avg (fun x => f x - g x) := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

theorem abs_avg_le {X : Type*} [Fintype X] (f : X → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x, |f x| ≤ ε) : |avg f| ≤ ε := by
  unfold avg
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [h0, hε]
  · have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast hpos
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |∑ x, f x| ≤ ∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : X, ε := Finset.sum_le_sum (fun x _ => h x)
      _ = ε * Fintype.card X := by simp [mul_comm]

theorem prob_congr_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (E : Y → Prop) :
    prob (fun x => E (e x)) = prob E := by
  classical
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact_mod_cast (Finset.card_equiv e (by intro x; simp)).trans rfl

theorem prob_nonneg {X : Type*} [Fintype X] (E : X → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

/-! ## Oracle programs -/

namespace OC
open OComp

variable {Q R α β γ : Type}

@[simp] theorem bind_ret (a : α) (g : α → OComp Q R β) : (OComp.ret a).bind g = g a := rfl
@[simp] theorem bind_query (q : Q) (k : R → OComp Q R α) (g : α → OComp Q R β) :
    (OComp.query q k).bind g = .query q (fun r => (k r).bind g) := rfl

theorem eval_bind (O : Q → R) (A : OComp Q R α) (g : α → OComp Q R β) :
    (A.bind g).eval O = (g (A.eval O)).eval O := by
  induction A with
  | ret a => rfl
  | query q k ih => exact ih (O q)

theorem eval_map (O : Q → R) (A : OComp Q R α) (g : α → β) :
    (A.map g).eval O = g (A.eval O) := by
  unfold OComp.map; rw [eval_bind]; rfl

theorem bind_assoc (A : OComp Q R α) (f : α → OComp Q R β) (g : β → OComp Q R γ) :
    (A.bind f).bind g = A.bind (fun a => (f a).bind g) := by
  induction A with
  | ret a => rfl
  | query q k ih => simp only [bind_query, ih]

theorem sim_bind {Q' R' S : Type} (h : S → Q → OComp Q' R' (R × S)) (A : OComp Q R α)
    (g : α → OComp Q R β) (s : S) :
    (A.bind g).sim h s = (A.sim h s).bind (fun p => (g p.1).sim h p.2) := by
  induction A generalizing s with
  | ret a => simp [OComp.sim]
  | query q k ih =>
    simp only [bind_query, OComp.sim, bind_assoc, ih]

theorem costLE_mono (c : Q → ℕ) (A : OComp Q R α) {n m : ℕ} (h : A.costLE c n) (hnm : n ≤ m) :
    A.costLE c m := by
  induction A generalizing n m with
  | ret a => trivial
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨le_trans h1 hnm, fun r => ih r (h2 r) (Nat.sub_le_sub_right hnm _)⟩

theorem costLE_bind (c : Q → ℕ) (A : OComp Q R α) (g : α → OComp Q R β) {n m : ℕ}
    (hA : A.costLE c n) (hg : ∀ a, (g a).costLE c m) : (A.bind g).costLE c (n + m) := by
  induction A generalizing n with
  | ret a => exact costLE_mono c _ (hg a) (Nat.le_add_left _ _)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hA
    refine ⟨le_trans h1 (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (h2 r)
    rwa [Nat.sub_add_comm h1]

theorem costLE_map (c : Q → ℕ) (A : OComp Q R α) (g : α → β) {n : ℕ}
    (hA : A.costLE c n) : (A.map g).costLE c n := by
  have := costLE_bind c A (fun a => OComp.ret (g a)) (m := 0) hA (fun _ => trivial)
  simpa [OComp.map] using this

end OC

end Sol
end CityIndiff

namespace CityIndiff
namespace Sol

theorem sol_until_bad {Ω : Type} [Fintype Ω] (E₁ E₂ Bad : Ω → Prop)
    (h : ∀ ω, ¬ Bad ω → (E₁ ω ↔ E₂ ω)) :
    |prob E₁ - prob E₂| ≤ prob Bad := by
  classical
  unfold prob
  rw [← sub_div, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have key : ∀ (A B : Ω → Prop), (∀ ω, ¬ Bad ω → (A ω → B ω)) →
      ((Finset.univ.filter A).card : ℝ) ≤ (Finset.univ.filter B).card +
        (Finset.univ.filter Bad).card := by
    intro A B hAB
    have : Finset.univ.filter A ⊆ Finset.univ.filter B ∪ Finset.univ.filter Bad := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
      by_cases hb : Bad ω
      · exact Or.inr hb
      · exact Or.inl (hAB ω hb hω)
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    exact_mod_cast this
  rw [abs_sub_le_iff]
  constructor
  · have := key E₁ E₂ (fun ω hb => (h ω hb).1); linarith
  · have := key E₂ E₁ (fun ω hb => (h ω hb).2); linarith

open OComp in
theorem depthLE_sim {Q R α Q' R' St : Type} (h : St → Q → OComp Q' R' (R × St)) (k : ℕ)
    (hh : ∀ s q, (h s q).depthLE k) (P : OComp Q R α) (n : ℕ) (hP : P.depthLE n) (s : St) :
    (P.sim h s).depthLE (n * k) := by
  induction P generalizing n s with
  | ret a => trivial
  | query q k' ih =>
    obtain ⟨h1, h2⟩ := hP
    simp only [OComp.sim]
    have hb := OC.costLE_bind (fun _ => 1) (h s q) (fun rs => (k' rs.1).sim h rs.2)
      (n := k) (m := (n - 1) * k) (hh s q) (fun rs => ih rs.1 (n - 1) (h2 rs.1) rs.2)
    have : k + (n - 1) * k = n * k := by
      have h1' : 1 ≤ n := h1
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp [Nat.add_mul, Nat.add_comm]
    rw [this] at hb
    exact hb

theorem sol_simAdv_queries {X Y M Z GQ GR : Type} (S : Sim X Y M Z)
    (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (qS qa : ℕ)
    (hS : ∀ ω st x, (S.step ω st x).depthLE qS)
    (hA : ∀ ω st g, (A.step ω st g).depthLE qa) :
    ∀ ω st g, ((simAdv S A).step ω st g).depthLE (qa * max qS 1) := by
  intro ω st g
  apply OC.costLE_map
  apply depthLE_sim
  · intro s q
    cases q with
    | inl m =>
      show (OComp.query m (fun z => OComp.ret (Sum.inl z, s))).costLE _ _
      exact ⟨le_max_right _ _, fun _ => trivial⟩
    | inr x =>
      exact OC.costLE_mono _ _ (OC.costLE_map _ _ _ (hS _ _ _)) (le_max_left _ _)
  · exact hA _ _ _

end Sol
end CityIndiff

open CityIndiff

theorem solution {X Y M Z GQ GR : Type} (S : Sim X Y M Z)
    (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (qS qa : ℕ)
    (hS : ∀ ω st x, (S.step ω st x).depthLE qS)
    (hA : ∀ ω st g, (A.step ω st g).depthLE qa) :
    ∀ ω st g, ((simAdv S A).step ω st g).depthLE (qa * max qS 1) := by
  apply CityIndiff.Sol.sol_simAdv_queries <;> assumption
