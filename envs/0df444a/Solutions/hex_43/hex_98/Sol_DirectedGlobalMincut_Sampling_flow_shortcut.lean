-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.flow_shortcut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:07:23.218256+00:00
-- url     : https://prove2.me/submissions/cb08efc7-65e8-4f16-889a-884db3cd9382

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression

open scoped ENNReal NNReal

namespace FS
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem bal_eq {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (hfst : H.graph.tail = Prod.fst) (hsnd : H.graph.head = Prod.snd)
    (g : V × V → ℝ) (hg : ∀ a, a ∉ H.graph.arcs → g a = 0) (v : V) :
    balance H g v = (∑ u, g (u, v)) - ∑ w, g (v, w) := by
  unfold balance
  rw [hfst, hsnd]
  congr 1
  · rw [Finset.sum_subset (s₂ := Finset.univ.filter (fun e : V × V => e.2 = v))]
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_ite_eq' Finset.univ v (fun w => g (u, w))]
      simp
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)
  · rw [Finset.sum_subset (s₂ := Finset.univ.filter (fun e : V × V => e.1 = v))]
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro w _
        simp [hb]
      · simp
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)

section Elim
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def elimOne (h : V → V → ℝ) (v : V) : V → V → ℝ := fun u w =>
  if u = v ∨ w = v then 0 else h u w + h u v * h v w / (∑ x, h v x)

theorem elimOne_out (h : V → V → ℝ) (v : V) (h0 : ∀ u w, 0 ≤ h u w) (hvv : h v v = 0)
    (hc : ∑ u, h u v = ∑ w, h v w) (x : V) (hx : x ≠ v) :
    ∑ w, elimOne h v x w = ∑ w, h x w := by
  unfold elimOne
  have hsplit : ∀ F : V → ℝ, ∑ w, F w = F v + ∑ w ∈ Finset.univ.erase v, F w := by
    intro F; rw [Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  rw [hsplit (fun w => if x = v ∨ w = v then 0 else _), hsplit (fun w => h x w)]
  simp only [hx, or_true, if_true, false_or, zero_add]
  have : ∀ w ∈ Finset.univ.erase v, (if w = v then (0:ℝ) else h x w + h x v * h v w / ∑ y, h v y)
      = h x w + h x v * h v w / ∑ y, h v y := by
    intro w hw; rw [if_neg (Finset.ne_of_mem_erase hw)]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  have hτ : ∑ w ∈ Finset.univ.erase v, h v w = ∑ y, h v y := by
    rw [hsplit (fun w => h v w), hvv, zero_add]
  rw [← Finset.sum_div, ← Finset.mul_sum, hτ]
  by_cases hz : ∑ y, h v y = 0
  · have : h x v = 0 := by
      have hle : h x v ≤ ∑ u, h u v :=
        Finset.single_le_sum (f := fun u => h u v) (fun u _ => h0 u v) (Finset.mem_univ x)
      rw [hc, hz] at hle; linarith [h0 x v]
    rw [this]; simp
  · rw [mul_div_assoc, div_self hz, mul_one, add_comm]

theorem elimOne_in (h : V → V → ℝ) (v : V) (h0 : ∀ u w, 0 ≤ h u w) (hvv : h v v = 0)
    (hc : ∑ u, h u v = ∑ w, h v w) (x : V) (hx : x ≠ v) :
    ∑ u, elimOne h v u x = ∑ u, h u x := by
  unfold elimOne
  have hsplit : ∀ F : V → ℝ, ∑ w, F w = F v + ∑ w ∈ Finset.univ.erase v, F w := by
    intro F; rw [Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  rw [hsplit (fun u => if u = v ∨ x = v then 0 else _), hsplit (fun u => h u x)]
  simp only [hx, if_true, or_false, zero_add]
  have : ∀ u ∈ Finset.univ.erase v, (if u = v then (0:ℝ) else h u x + h u v * h v x / ∑ y, h v y)
      = h u x + h u v * (h v x / ∑ y, h v y) := by
    intro u hu; rw [if_neg (Finset.ne_of_mem_erase hu), mul_div_assoc]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hτ : ∑ u ∈ Finset.univ.erase v, h u v = ∑ y, h v y := by
    rw [← hc, hsplit (fun u => h u v), hvv, zero_add]
  rw [hτ]
  by_cases hz : ∑ y, h v y = 0
  · have : h v x = 0 := by
      have hle : h v x ≤ ∑ w, h v w :=
        Finset.single_le_sum (f := fun w => h v w) (fun w _ => h0 v w) (Finset.mem_univ x)
      rw [hz] at hle; linarith [h0 v x]
    rw [this]; simp
  · rw [mul_div_cancel₀ _ hz, add_comm]

theorem elim (R : V → V → Prop) (hacyc : ∀ v, ¬ Relation.TransGen R v v)
    (g : V → V → ℝ) (h0 : ∀ u w, 0 ≤ g u w) (hsupp : ∀ u w, g u w ≠ 0 → R u w)
    (I : Finset V) (hc : ∀ v ∈ I, ∑ u, g u v = ∑ w, g v w) :
    ∃ g' : V → V → ℝ, (∀ u w, 0 ≤ g' u w) ∧
      (∀ u w, g' u w ≠ 0 → u ∉ I ∧ w ∉ I ∧ Relation.TransGen R u w) ∧
      (∀ x, x ∉ I → ∑ u, g' u x = ∑ u, g u x) ∧
      (∀ x, x ∉ I → ∑ w, g' x w = ∑ w, g x w) ∧
      (∀ u w, u ∉ I → (∀ x ∈ I, ¬ R u x) → g' u w = g u w) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨g, h0, fun u w h => ⟨by simp, by simp, Relation.TransGen.single (hsupp u w h)⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | insert v J hvJ ih =>
    obtain ⟨h, hh0, hsup, hin, hout, hkeep⟩ :=
      ih (fun x hx => hc x (Finset.mem_insert_of_mem hx))
    have hvv : h v v = 0 := by
      by_contra hne; exact hacyc v (hsup v v hne).2.2
    have hcv : ∑ u, h u v = ∑ w, h v w := by
      rw [hin v hvJ, hout v hvJ]; exact hc v (Finset.mem_insert_self v J)
    have hτ0 : 0 ≤ ∑ x, h v x := Finset.sum_nonneg (fun x _ => hh0 v x)
    refine ⟨elimOne h v, ?_, ?_, ?_, ?_, ?_⟩
    · intro u w; unfold elimOne
      split_ifs
      · exact le_refl _
      · exact add_nonneg (hh0 u w) (div_nonneg (mul_nonneg (hh0 u v) (hh0 v w)) hτ0)
    · intro u w hne
      unfold elimOne at hne
      split_ifs at hne with huv
      · exact absurd rfl hne
      · push Not at huv
        by_cases h1 : h u w = 0
        · rw [h1, zero_add] at hne
          have ha : h u v ≠ 0 := by intro h2; rw [h2] at hne; simp at hne
          have hb : h v w ≠ 0 := by intro h2; rw [h2] at hne; simp at hne
          obtain ⟨hu1, -, hr1⟩ := hsup u v ha
          obtain ⟨-, hw1, hr2⟩ := hsup v w hb
          refine ⟨?_, ?_, hr1.trans hr2⟩
          · simp [huv.1, hu1]
          · simp [huv.2, hw1]
        · obtain ⟨hu1, hw1, hr⟩ := hsup u w h1
          exact ⟨by simp [huv.1, hu1], by simp [huv.2, hw1], hr⟩
    · intro x hx
      simp only [Finset.mem_insert, not_or] at hx
      rw [elimOne_in h v hh0 hvv hcv x hx.1, hin x hx.2]
    · intro x hx
      simp only [Finset.mem_insert, not_or] at hx
      rw [elimOne_out h v hh0 hvv hcv x hx.1, hout x hx.2]
    · intro u w hu hR
      simp only [Finset.mem_insert, not_or] at hu
      have hR' : ∀ x ∈ J, ¬ R u x := fun x hx => hR x (Finset.mem_insert_of_mem hx)
      have huv0 : h u v = 0 := by
        rw [hkeep u v hu.2 hR']
        by_contra hne; exact hR v (Finset.mem_insert_self v J) (hsupp u v hne)
      unfold elimOne
      by_cases hwv : w = v
      · subst hwv; rw [if_pos (Or.inr rfl), ← hkeep u w hu.2 hR', huv0]
      · rw [if_neg (by tauto), huv0, zero_mul, zero_div, add_zero, hkeep u w hu.2 hR']

end Elim

end FS

theorem solution {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (hacyc : ∀ v, ¬ Relation.TransGen R v v)
    (g : V → V → ℝ) (h0 : ∀ u w, 0 ≤ g u w) (hsupp : ∀ u w, g u w ≠ 0 → R u w)
    (I : Finset V) (hc : ∀ v ∈ I, ∑ u, g u v = ∑ w, g v w) :
    ∃ g' : V → V → ℝ, (∀ u w, 0 ≤ g' u w) ∧
      (∀ u w, g' u w ≠ 0 → u ∉ I ∧ w ∉ I ∧ Relation.TransGen R u w) ∧
      (∀ x, x ∉ I → ∑ u, g' u x = ∑ u, g u x) ∧
      (∀ x, x ∉ I → ∑ w, g' x w = ∑ w, g x w) ∧
      (∀ u w, u ∉ I → (∀ x ∈ I, ¬ R u x) → g' u w = g u w) :=
  FS.elim R hacyc g h0 hsupp I hc
