-- Prove2me | solution 1 for TemporalAgg.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:07:22.192213+00:00
-- url     : https://prove2.me/submissions/ad021d30-d13b-47e1-9d3d-dfd624d2c1bd

import Mathlib
import Definitions.hex_57.hex_b4.Def_TemporalAgg_IsLoadFunction
import Definitions.hex_dc.hex_3b.Def_TemporalAgg_IsGTARun
import Definitions.hex_2a.hex_43.Def_TemporalAgg_jointRealization

open MeasureTheory TemporalAgg
open scoped ENNReal

theorem temporalAgg32_chain (g : ℕ → ℕ) (S : Finset ℕ) :
    S.Nonempty → (∀ x ∈ S, 1 ≤ g x) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * g x < g y ∨ 2 * g y < g x) →
    ∃ x ∈ S, 2 ^ (S.card - 1) ≤ g x := by
  induction S using Finset.induction_on_max_value g with
  | empty => intro h; simp at h
  | insert a s ha hmax ih =>
    intro _ hpos hpair
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, by simp, ?_⟩
      simpa using hpos a (by simp)
    · obtain ⟨x, hx, hxg⟩ := ih hs (fun y hy => hpos y (by simp [hy]))
        (fun y hy z hz => hpair y (by simp [hy]) z (by simp [hz]))
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      have hga : 1 ≤ g a := hpos a (by simp)
      have hlt : 2 * g x < g a := by
        rcases hpair x (by simp [hx]) a (by simp) hxa with h | h
        · exact h
        · have := hmax x hx; omega
      refine ⟨a, by simp, ?_⟩
      rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
      have hc : s.card = (s.card - 1) + 1 := by
        have := hs.card_pos; omega
      rw [hc, pow_succ]
      omega

/-- Lemma 3.1, copied from its accepted proof. -/
theorem temporalAgg32_lemma_3_1 {n : ℕ} (A : ℕ → Finset (Fin n)) (last : ℕ → Fin n → ℕ)
    (alg : ℕ → ℕ) (hrun : IsGTARun A last alg) (t : ℕ) :
    ((Finset.univ.image (last t)).card : ℝ) ≤ Real.logb 2 n + 1 := by
  set S := Finset.univ.image (last t) with hS
  have hlog : 0 ≤ Real.logb 2 n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]; simp; linarith
  have hpos : ∀ x ∈ S, 1 ≤ groupSize (last t) x := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
    unfold groupSize
    exact Finset.card_pos.mpr ⟨u, by simp⟩
  have hle : ∀ x, groupSize (last t) x ≤ n := by
    intro x
    unfold groupSize
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  rcases Nat.eq_zero_or_pos t with ht | ht
  · have hc : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hb
      rw [ht, hrun.1]
    have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  · have hstab : Stable (last t) := by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact (hrun.2 s).2
    have hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        2 * groupSize (last t) x < groupSize (last t) y ∨
          2 * groupSize (last t) y < groupSize (last t) x := by
      intro x hx y hy hxy
      have := hpos x hx; have := hpos y hy
      by_contra h
      push Not at h
      apply hstab x y
      exact ⟨hxy, by omega, by omega, by omega, by omega⟩
    obtain ⟨x, -, hx⟩ := temporalAgg32_chain _ S hne hpos hpair
    have h2 : 2 ^ (S.card - 1) ≤ n := hx.trans (hle x)
    have hn : (0 : ℝ) < n := by
      have : 0 < n := lt_of_lt_of_le (Nat.one_le_two_pow) h2
      exact_mod_cast this
    have key : ((S.card - 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn, Real.rpow_natCast]
      exact_mod_cast h2
    have hc1 : 1 ≤ S.card := hne.card_pos
    push_cast [hc1] at key
    linarith

/-- Every realization at time `t` was sampled at a time `≤ t`. -/
theorem temporalAgg32_last_le {n : ℕ} (A : ℕ → Finset (Fin n)) (last : ℕ → Fin n → ℕ)
    (alg : ℕ → ℕ) (hrun : IsGTARun A last alg) : ∀ t u, last t u ≤ t := by
  intro t
  induction t with
  | zero => intro u; simp [hrun.1]
  | succ t ih =>
    have h := (hrun.2 t).1
    suffices H : ∀ b : (Fin n → ℕ) × ℕ,
        Relation.ReflTransGen (MergeStep (t + 1)) (adversaryStep (t + 1) (A (t + 1)) (last t), 0) b →
        ∀ u, b.1 u ≤ t + 1 from H _ h
    intro b hb
    induction hb with
    | refl =>
      intro u
      simp only [adversaryStep]
      split_ifs
      · exact le_rfl
      · exact (ih u).trans (Nat.le_succ t)
    | tail _ hstep ihb =>
      obtain ⟨t₁, t₂, -, hc, -⟩ := hstep
      intro u
      rw [hc]
      simp only [mergeInto]
      split_ifs
      · exact le_rfl
      · exact ihb u

/-- Lemma 2.1 over a finite set of times. -/
theorem temporalAgg32_splice {U : Type*} {n : ℕ} (f : (Fin n → U) → ℝ) (hf : IsLoadFunction f)
    (x : ℕ → Fin n → U) (L : ℝ) (F : Finset ℕ) (hF : F.Nonempty) :
    (∀ s ∈ F, f (x s) ≤ L) → ∀ z : Fin n → U, (∀ u, ∃ s ∈ F, z u = x s u) →
      f z ≤ (F.card : ℝ) * L := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro hx z hz
    have : z = x a := by
      funext u
      obtain ⟨s, hs, h⟩ := hz u
      rw [Finset.mem_singleton] at hs
      rw [h, hs]
    rw [this]; simpa using hx a (by simp)
  | cons a F ha hF ih =>
    intro hx z hz
    obtain ⟨b, hb⟩ := hF
    set z' : Fin n → U := fun u => if z u = x a u then x b u else z u with hz'
    have h1 : f z' ≤ (F.card : ℝ) * L := by
      apply ih (fun s hs => hx s (Finset.mem_cons_of_mem hs)) z'
      intro u
      by_cases h : z u = x a u
      · exact ⟨b, hb, by simp [hz', h]⟩
      · obtain ⟨s, hs, hs'⟩ := hz u
        rcases Finset.mem_cons.mp hs with rfl | hs
        · exact absurd hs' h
        · exact ⟨s, hs, by rw [hz']; simp only [if_neg h]; exact hs'⟩
    have h2 : f z ≤ f (x a) + f z' := by
      apply hf
      intro u
      by_cases h : z u = x a u
      · exact Or.inl h
      · exact Or.inr (by simp [hz', h])
    have h3 := hx a (Finset.mem_cons_self a F)
    rw [Finset.card_cons]; push_cast
    linarith

theorem solution {U : Type*} {n : ℕ} (f : (Fin n → U) → ℝ) (hf : IsLoadFunction f)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → Fin n → U) (A : Ω → ℕ → Finset (Fin n)) (last : Ω → ℕ → Fin n → ℕ)
    (alg : Ω → ℕ → ℕ) (L : ℝ) (ε : ℝ≥0∞) (T : ℕ)
    (hrun : ∀ ω, IsGTARun (A ω) (last ω) (alg ω))
    (hstatic : ∀ t ≤ T, μ {ω | L < f (S t ω)} ≤ ε) :
    μ {ω | ∃ t ≤ T, (Real.logb 2 n + 1) * L < f (TemporalAgg.jointRealization S last ω t)} ≤
      ((T : ℝ≥0∞) + 1) * ε := by
  have hsub : {ω | ∃ t ≤ T, (Real.logb 2 n + 1) * L < f (TemporalAgg.jointRealization S last ω t)}
      ⊆ ⋃ s ∈ Finset.range (T + 1), {ω | L < f (S s ω)} := by
    intro ω hω
    obtain ⟨t, ht, hbad⟩ := hω
    by_contra hgood
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, not_exists, not_lt] at hgood
    have hgood' : ∀ s ≤ T, f (S s ω) ≤ L := fun s hs => hgood s (by omega)
    have hnn : ∀ x, 0 ≤ f x := fun x => by
      have := hf x x x (fun _ => Or.inl rfl); linarith
    have hL : 0 ≤ L := (hnn _).trans (hgood' 0 (Nat.zero_le _))
    have hle := temporalAgg32_last_le (A ω) (last ω) (alg ω) (hrun ω)
    set F := Finset.univ.image (last ω t) with hF
    rcases F.eq_empty_or_nonempty with he | hne
    · have hn : n = 0 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact h
        · exfalso
          have : last ω t ⟨0, h⟩ ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rw [he] at this; simp at this
      subst hn
      have hR : TemporalAgg.jointRealization S last ω t = S 0 ω := funext (fun u => Fin.elim0 u)
      rw [hR] at hbad
      have := hgood' 0 (Nat.zero_le _)
      simp at hbad
      linarith
    · have h1 := temporalAgg32_splice f hf (fun s => S s ω) L F hne
        (fun s hs => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs
          exact hgood' _ ((hle t u).trans ht))
        (TemporalAgg.jointRealization S last ω t)
        (fun u => ⟨last ω t u, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩)
      have h2 := temporalAgg32_lemma_3_1 (A ω) (last ω) (alg ω) (hrun ω) t
      have := mul_le_mul_of_nonneg_right h2 hL
      linarith
  calc μ _ ≤ μ (⋃ s ∈ Finset.range (T + 1), {ω | L < f (S s ω)}) := measure_mono hsub
    _ ≤ ∑ s ∈ Finset.range (T + 1), μ {ω | L < f (S s ω)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range (T + 1), ε :=
        Finset.sum_le_sum (fun s hs => hstatic s (by simp at hs; omega))
    _ = ((T : ℝ≥0∞) + 1) * ε := by simp [nsmul_eq_mul]
