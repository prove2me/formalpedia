-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.sideProb_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:09:05.025102+00:00
-- url     : https://prove2.me/submissions/a364db15-7399-4daf-81ae-d5c4141cee0b

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb
import Theorems.hex_ce.hex_64.Thm_OfflineStochMatch_Attenuation_sideProb_eq_sum

namespace OfflineStochMatch.Attenuation.AntitoneAux

open OfflineStochMatch.Attenuation

variable {E : Type} [DecidableEq E]

/-- `Φ s m x = Σ_{F ⊆ s, |F| + m ≤ n} ∏_F x c ∏_{s \ F} (1 - x u)`. -/
noncomputable def Phi (u c : E → ℝ) (n : ℕ∞) (s : Finset E) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ F ∈ s.powerset.filter (fun F => (F.card : ℕ∞) + m ≤ n),
    (∏ f ∈ F, x * c f) * ∏ f ∈ s \ F, (1 - x * u f)

lemma Phi_empty (u c : E → ℝ) (n : ℕ∞) (m : ℕ) (x : ℝ) :
    Phi u c n ∅ m x = if (m : ℕ∞) ≤ n then 1 else 0 := by
  unfold Phi
  rw [Finset.powerset_empty]
  by_cases h : (m : ℕ∞) ≤ n
  · rw [Finset.filter_singleton, if_pos (by simpa using h), if_pos h]; simp
  · rw [Finset.filter_singleton, if_neg (by simpa using h), if_neg h]; simp

lemma Phi_insert (u c : E → ℝ) (n : ℕ∞) (s : Finset E) (g : E) (hg : g ∉ s) (m : ℕ) (x : ℝ) :
    Phi u c n (insert g s) m x = (1 - x * u g) * Phi u c n s m x + x * c g * Phi u c n s (m + 1) x := by
  unfold Phi
  rw [Finset.powerset_insert, Finset.filter_union, Finset.sum_union]
  · congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F hF
      rw [Finset.mem_filter, Finset.mem_powerset] at hF
      have hgF : g ∉ F := fun h => hg (hF.1 h)
      have : insert g s \ F = insert g (s \ F) := by
        rw [Finset.insert_sdiff_of_notMem _ hgF]
      rw [this, Finset.prod_insert (by simp [hg])]
      ring
    · rw [Finset.filter_image, Finset.sum_image]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr
        · ext F
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            have hgF : g ∉ F := fun h => hg (h1 h)
            rw [Finset.card_insert_of_notMem hgF] at h2
            push_cast at h2 ⊢
            rw [add_assoc, add_comm (1 : ℕ∞)] at h2
            exact h2
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            have hgF : g ∉ F := fun h => hg (h1 h)
            rw [Finset.card_insert_of_notMem hgF]
            push_cast at h2 ⊢
            rw [add_assoc, add_comm (1 : ℕ∞)]
            exact h2
        · intro F hF
          rw [Finset.mem_filter, Finset.mem_powerset] at hF
          have hgF : g ∉ F := fun h => hg (hF.1 h)
          rw [Finset.prod_insert hgF]
          have : insert g s \ insert g F = s \ F := by
            rw [Finset.insert_sdiff_insert]
            exact Finset.sdiff_insert_of_notMem hg F
          rw [this]; ring
      · intro F hF F' hF' h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset] at hF hF'
        have hgF : g ∉ F := fun h => hg (hF.1 h)
        have hgF' : g ∉ F' := fun h => hg (hF'.1 h)
        rw [← Finset.erase_insert hgF, ← Finset.erase_insert hgF']
        exact congrArg (fun S => Finset.erase S g) h
  · rw [Finset.disjoint_left]
    intro F h1 h2
    rw [Finset.mem_filter, Finset.mem_powerset] at h1
    rw [Finset.mem_filter, Finset.mem_image] at h2
    obtain ⟨F', _, rfl⟩ := h2.1
    exact hg (h1.1 (Finset.mem_insert_self g F'))

lemma Phi_props (u c : E → ℝ) (n : ℕ∞) (hu : ∀ f, 0 ≤ u f ∧ u f ≤ 1)
    (hc : ∀ f, 0 ≤ c f ∧ c f ≤ u f) (s : Finset E) :
    ∀ (m : ℕ) (x x' : ℝ), 0 ≤ x → x ≤ x' → x' ≤ 1 →
      0 ≤ Phi u c n s (m + 1) x' ∧ Phi u c n s (m + 1) x' ≤ Phi u c n s m x' ∧
      Phi u c n s m x' ≤ Phi u c n s m x ∧ Phi u c n s m x ≤ 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro m x x' _ _ _
    rw [Phi_empty, Phi_empty, Phi_empty]
    refine ⟨by split_ifs <;> norm_num, ?_, le_refl _, by split_ifs <;> norm_num⟩
    by_cases h1 : ((m + 1 : ℕ) : ℕ∞) ≤ n
    · have h2 : (m : ℕ∞) ≤ n := le_trans (by exact_mod_cast Nat.le_succ m) h1
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; split_ifs <;> norm_num
  | insert g s hg ih =>
    intro m x x' hx hxx' hx'
    rw [Phi_insert u c n s g hg, Phi_insert u c n s g hg, Phi_insert u c n s g hg]
    obtain ⟨a1, a2, a3, a4⟩ := ih m x x' hx hxx' hx'
    obtain ⟨b1, b2, b3, b4⟩ := ih (m + 1) x x' hx hxx' hx'
    have hx1 : x ≤ 1 := le_trans hxx' hx'
    obtain ⟨d1, d2, d3, d4⟩ := ih m x x hx (le_refl _) hx1
    obtain ⟨f1, f2, f3, f4⟩ := ih (m + 1) x x hx (le_refl _) hx1
    have hu0 := (hu g).1; have hu1 := (hu g).2; have hc0 := (hc g).1; have hc1 := (hc g).2
    have hx0' : 0 ≤ x' := le_trans hx hxx'
    have k1 : 0 ≤ 1 - x' * u g := by nlinarith
    have k2 : 0 ≤ 1 - x * u g := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := mul_nonneg k1 a1
      have := mul_nonneg (mul_nonneg hx0' hc0) b1
      linarith
    · have := mul_le_mul_of_nonneg_left a2 k1
      have := mul_le_mul_of_nonneg_left b2 (mul_nonneg hx0' hc0)
      linarith
    · -- antitone in x
      have s1 := mul_le_mul_of_nonneg_left a3 k1
      have s2 := mul_le_mul_of_nonneg_left b3 (mul_nonneg hx0' hc0)
      have hd : 0 ≤ u g * Phi u c n s m x - c g * Phi u c n s (m + 1) x := by
        nlinarith [mul_le_mul_of_nonneg_left d2 hc0, mul_le_mul_of_nonneg_right hc1 d1]
      nlinarith [mul_le_mul_of_nonneg_right hxx' hd]
    · have := mul_le_mul_of_nonneg_left a4 k2
      have := mul_le_mul_of_nonneg_left f4 (mul_nonneg hx hc0)
      nlinarith

end OfflineStochMatch.Attenuation.AntitoneAux

namespace OfflineStochMatch.Attenuation.AntitoneAux
open OfflineStochMatch.Attenuation

theorem sideProb_eq_Phi {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (e : E) (r : V) (x : ℝ) :
    sideProb G p t y aT e r x =
      Phi (fun f => y f * attProb aT p y f) (fun f => y f * attProb aT p y f * (1 - p f)) (t r)
        (otherIncident G e r) 1 x := by
  rw [sideProb_eq_sum]
  unfold Phi
  push_cast
  apply Finset.sum_congr rfl
  intro F _
  congr 1
  · apply Finset.prod_congr rfl; intro f _; ring
  · apply Finset.prod_congr rfl; intro f _; ring

theorem sideProb_antitone_aux {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (ha : ∀ f, 0 ≤ attProb aT p y f ∧ attProb aT p y f ≤ 1) (e : E) (r : V)
    (x x' : ℝ) (hx : 0 ≤ x) (hxx' : x ≤ x') (hx' : x' ≤ 1) :
    0 ≤ sideProb G p t y aT e r x' ∧ sideProb G p t y aT e r x' ≤ sideProb G p t y aT e r x ∧
      sideProb G p t y aT e r x ≤ 1 := by
  rw [sideProb_eq_Phi, sideProb_eq_Phi]
  have hu : ∀ f, 0 ≤ y f * attProb aT p y f ∧ y f * attProb aT p y f ≤ 1 := fun f =>
    ⟨mul_nonneg (hy f).1 (ha f).1, by nlinarith [(hy f).1, (hy f).2, (ha f).1, (ha f).2]⟩
  have hc : ∀ f, 0 ≤ y f * attProb aT p y f * (1 - p f) ∧
      y f * attProb aT p y f * (1 - p f) ≤ y f * attProb aT p y f := fun f =>
    ⟨mul_nonneg (hu f).1 (by linarith [(hp f).2]), by nlinarith [(hu f).1, (hp f).1]⟩
  obtain ⟨a1, a2, a3, a4⟩ := Phi_props _ _ (t r) hu hc (otherIncident G e r) 0 x x' hx hxx' hx'
  obtain ⟨b1, b2, b3, b4⟩ := Phi_props _ _ (t r) hu hc (otherIncident G e r) 1 x x' hx hxx' hx'
  exact ⟨a1, b3, b4⟩

end OfflineStochMatch.Attenuation.AntitoneAux

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (ha : ∀ f, 0 ≤ OfflineStochMatch.Attenuation.attProb aT p y f ∧
      OfflineStochMatch.Attenuation.attProb aT p y f ≤ 1) (e : E) (r : V)
    (x x' : ℝ) (hx : 0 ≤ x) (hxx' : x ≤ x') (hx' : x' ≤ 1) :
    0 ≤ OfflineStochMatch.Attenuation.sideProb G p t y aT e r x' ∧
      OfflineStochMatch.Attenuation.sideProb G p t y aT e r x' ≤
        OfflineStochMatch.Attenuation.sideProb G p t y aT e r x ∧
      OfflineStochMatch.Attenuation.sideProb G p t y aT e r x ≤ 1 :=
  OfflineStochMatch.Attenuation.AntitoneAux.sideProb_antitone_aux G p y t aT hp hy ha e r x x' hx hxx' hx'
