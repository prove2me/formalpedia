-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.cadlag_band_supersolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:25:49.163041+00:00
-- url     : https://prove2.me/submissions/5020effb-cbcb-4ab8-80fb-07053b3381a8

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Set Filter Topology

/-! Adapted from AvramDividend.BailOut.double_barrier_exists_pos, public
Prove2Me submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d (deterministic core). -/

private def Super (y : ℝ → ℝ) (a T : ℝ) : Prop :=
  ∃ L R : ℝ → ℝ, Monotone L ∧ Monotone R ∧ (∀ s, 0 ≤ L s) ∧ (∀ s, 0 ≤ R s) ∧
    ∀ s ≤ T, y s - a ≤ L s - R s ∧ L s - R s ≤ y s

/-- extension of a decomposition by a constant value `c` from `s₀` on -/
private noncomputable def extL (L R : ℝ → ℝ) (s₀ c : ℝ) (s : ℝ) : ℝ :=
  if s < s₀ then L s else L s₀ + max 0 (c - (L s₀ - R s₀))

private noncomputable def extR (L R : ℝ → ℝ) (s₀ c : ℝ) (s : ℝ) : ℝ :=
  if s < s₀ then R s else R s₀ + max 0 ((L s₀ - R s₀) - c)

private theorem ext_props {L R : ℝ → ℝ} (hL : Monotone L) (hR : Monotone R) (hL0 : ∀ s, 0 ≤ L s)
    (hR0 : ∀ s, 0 ≤ R s) (s₀ c : ℝ) :
    Monotone (extL L R s₀ c) ∧ Monotone (extR L R s₀ c) ∧ (∀ s, 0 ≤ extL L R s₀ c s) ∧
      (∀ s, 0 ≤ extR L R s₀ c s) ∧
      (∀ s, s < s₀ → extL L R s₀ c s - extR L R s₀ c s = L s - R s) ∧
      (∀ s, s₀ ≤ s → extL L R s₀ c s - extR L R s₀ c s = c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s' h
    unfold extL
    split_ifs with h1 h2 h2
    · exact hL h
    · have := hL (le_of_lt h1); linarith [le_max_left 0 (c - (L s₀ - R s₀))]
    · exact absurd (lt_of_le_of_lt h h2) h1
    · exact le_rfl
  · intro s s' h
    unfold extR
    split_ifs with h1 h2 h2
    · exact hR h
    · have := hR (le_of_lt h1); linarith [le_max_left 0 ((L s₀ - R s₀) - c)]
    · exact absurd (lt_of_le_of_lt h h2) h1
    · exact le_rfl
  · intro s; unfold extL; split_ifs
    · exact hL0 s
    · linarith [hL0 s₀, le_max_left 0 (c - (L s₀ - R s₀))]
  · intro s; unfold extR; split_ifs
    · exact hR0 s
    · linarith [hR0 s₀, le_max_left 0 ((L s₀ - R s₀) - c)]
  · intro s hs; unfold extL extR; simp [hs]
  · intro s hs; unfold extL extR; simp only [not_lt.2 hs, if_false]
    rcases le_total c (L s₀ - R s₀) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

private theorem super_mono {y : ℝ → ℝ} {a T T' : ℝ} (h : Super y a T) (hT : T' ≤ T) : Super y a T' := by
  obtain ⟨L, R, h1, h2, h3, h4, h5⟩ := h
  exact ⟨L, R, h1, h2, h3, h4, fun s hs => h5 s (hs.trans hT)⟩

private theorem super_ext {y : ℝ → ℝ} {a T s₀ T' c : ℝ} (h : Super y a T) (hs₀ : s₀ ≤ T)
    (hc : ∀ s, s₀ ≤ s → s ≤ T' → y s - a ≤ c ∧ c ≤ y s) : Super y a T' := by
  obtain ⟨L, R, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ext_props h1 h2 h3 h4 s₀ c
  refine ⟨_, _, e1, e2, e3, e4, fun s hs => ?_⟩
  rcases lt_or_ge s s₀ with hlt | hge
  · rw [e5 s hlt]; exact h5 s (le_of_lt (lt_of_lt_of_le hlt hs₀))
  · rw [e6 s hge]; exact hc s hge hs

private theorem super_all (y : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hrc : ∀ t, ContinuousWithinAt y (Ici t) t)
    (hll : ∀ t, ∃ l, Tendsto y (𝓝[<] t) (𝓝 l))
    (hneg : ∀ t < 0, 0 ≤ y t ∧ y t ≤ a) : ∀ T, Super y a T := by
  have hnegS : ∀ T < 0, Super y a T := by
    intro T hT
    refine ⟨fun _ => 0, fun _ => 0, monotone_const, monotone_const, fun _ => le_rfl,
      fun _ => le_rfl, fun s hs => ?_⟩
    have := hneg s (lt_of_le_of_lt hs hT)
    constructor <;> simp <;> linarith
  by_contra hcon
  push Not at hcon
  set S := {T : ℝ | ¬ Super y a T} with hSdef
  have hSne : S.Nonempty := hcon
  have hSbdd : BddBelow S := ⟨0, fun T hT => by
    by_contra h; push Not at h; exact hT (hnegS T h)⟩
  set T₀ := sInf S with hT₀
  have hbelow : ∀ s < T₀, Super y a s := by
    intro s hs; by_contra h
    exact absurd (csInf_le hSbdd h) (not_le.2 hs)
  -- Super at T₀ via left limit
  have hT₀S : Super y a T₀ := by
    obtain ⟨l, hl⟩ := hll T₀
    obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhdsWithin_nhds.1 hl (a / 2) (by linarith)
    have h1 : Super y a (T₀ - δ / 2) := hbelow _ (by linarith)
    have h2 : Super y a (T₀ - δ / 2) := super_ext (s₀ := T₀ - δ / 2) (c := l - a / 2) h1 le_rfl
      (fun s hs1 hs2 => by
        have := hδb (show s < T₀ by linarith) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rw [Real.dist_eq, abs_lt] at this
        constructor <;> linarith)
    -- extend with constant `l - a/2` on `[T₀ - δ/2, T₀)` and `y T₀ - a/2` from `T₀`
    obtain ⟨L, R, e1, e2, e3, e4, e5⟩ := h1
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ext_props e1 e2 e3 e4 (T₀ - δ / 2) (l - a / 2)
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ext_props f1 f2 f3 f4 T₀ (y T₀ - a / 2)
    refine ⟨_, _, g1, g2, g3, g4, fun s hs => ?_⟩
    rcases lt_or_eq_of_le hs with hlt | heq
    · rw [g5 s hlt]
      rcases lt_or_ge s (T₀ - δ / 2) with h3 | h3
      · rw [f5 s h3]; exact e5 s h3.le
      · rw [f6 s h3]
        have := hδb (show s < T₀ from hlt)
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rw [Real.dist_eq, abs_lt] at this
        constructor <;> linarith
    · rw [g6 s heq.ge, heq]; constructor <;> linarith
  -- extension to the right
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hrc T₀) (a / 2) (by linarith)
  have hright : ∀ T, T < T₀ + δ → Super y a T := by
    intro T hT
    rcases lt_or_ge T T₀ with h | h
    · exact hbelow T h
    · exact super_ext (s₀ := T₀) (c := y T₀ - a / 2) hT₀S le_rfl (fun s hs1 hs2 => by
        have := hδb (show s ∈ Ici T₀ from hs1)
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rw [Real.dist_eq, abs_lt] at this
        constructor <;> linarith)
  obtain ⟨T, hTS, hTlt⟩ := exists_lt_of_csInf_lt hSne (show sInf S < T₀ + δ by linarith)
  exact hTS (hright T hTlt)

theorem solution (y : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hrc : ∀ t, ContinuousWithinAt y (Ici t) t)
    (hll : ∀ t, ∃ l, Tendsto y (𝓝[<] t) (𝓝 l))
    (hneg : ∀ t < 0, 0 ≤ y t ∧ y t ≤ a) (T : ℝ) :
    ∃ L R : ℝ → ℝ, Monotone L ∧ Monotone R ∧ (∀ s, 0 ≤ L s) ∧ (∀ s, 0 ≤ R s) ∧
      ∀ s ≤ T, y s - a ≤ L s - R s ∧ L s - R s ≤ y s := by
  exact super_all y a ha hrc hll hneg T
