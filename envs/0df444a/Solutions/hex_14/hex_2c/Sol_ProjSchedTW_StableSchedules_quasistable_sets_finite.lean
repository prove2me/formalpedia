-- Prove2me | solution 1 for ProjSchedTW.StableSchedules.quasistable_sets_finite
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:43:53.417164+00:00
-- url     : https://prove2.me/submissions/0a9676f8-91c7-4694-8529-a1b469ce9da2

import Mathlib
import Definitions.hex_1a.hex_9b.Def_ProjSchedTW_StableSchedules_Project
import Definitions.hex_e6.hex_6d.Def_ProjSchedTW_StableSchedules_Shifts
set_option autoImplicit false
namespace ProjSchedTW.StableSchedules

lemma res_of_order {n : ℕ} {K : Type} (P : Project n K) (T X : Fin (n + 2) → ℝ)
    (hT : T ∈ feasibleSet P) (hX : X ∈ timeFeasibleSet P)
    (h : scheduleOrder P T ⊆ scheduleOrder P X) : X ∈ feasibleSet P := by
  refine ⟨hX, hX.1, hX.2.1, ?_⟩
  intro k t ht
  unfold usage
  by_cases hA : (activeSet P X t).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (activeSet P X t) T hA
    have sub : activeSet P X t ⊆ activeSet P T (T m) := by
      intro i hi
      have hi' := hi
      have hm' := hm
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hm' ⊢
      refine ⟨hmax i hi, ?_⟩
      by_cases him : i = m
      · subst him
        have : (0:ℝ) < P.p i := by linarith [hi'.1, hi'.2]
        linarith
      · by_contra hc
        push Not at hc
        have : (i, m) ∈ scheduleOrder P T := ⟨him, hc⟩
        have h2 := (h this).2
        simp only at h2
        linarith [hi'.2, hm'.1]
    calc ∑ i ∈ activeSet P X t, P.r i k ≤ ∑ i ∈ activeSet P T (T m), P.r i k :=
          Finset.sum_le_sum_of_subset sub
      _ ≤ P.R k := hT.2.2.2 k (T m) (hT.2.2.1 m)
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA]; simp

lemma seg_sub {n : ℕ} {K : Type} (P : Project n K) (T U : Fin (n + 2) → ℝ)
    (hT : T ∈ feasibleSet P) (hU : U ∈ feasibleSet P)
    (h : scheduleOrder P T ⊆ scheduleOrder P U ∨ scheduleOrder P U ⊆ scheduleOrder P T) :
    segment ℝ T U ⊆ feasibleSet P := by
  rintro X ⟨a, b, ha, hb, hab, rfl⟩
  have hp : ∀ q : ℝ, q = a * q + b * q := fun q => by rw [← add_mul, hab, one_mul]
  have htf : (a • T + b • U) ∈ timeFeasibleSet P := by
    refine ⟨?_, ?_, ?_⟩
    · simp [hT.1.1, hU.1.1]
    · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hT.1.2.1 i)) (mul_nonneg hb (hU.1.2.1 i))
    · intro e he
      have h1 := hT.1.2.2 e he
      have h2 := hU.1.2.2 e he
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 h2),
        hp (P.δ e.1 e.2 : ℝ)]
  rcases h with h | h
  · apply res_of_order P T _ hT htf
    intro e he
    have he2 := h he
    refine ⟨he.1, ?_⟩
    have h1 := he.2
    have h2 := he2.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 h2),
      hp (P.p e.1 : ℝ)]
  · apply res_of_order P U _ hU htf
    intro e he
    have he2 := h he
    refine ⟨he.1, ?_⟩
    have h1 := he2.2
    have h2 := he.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 h2),
      hp (P.p e.1 : ℝ)]


lemma pp_shift {n : ℕ} {K : Type} (P : Project n K) (S X : Fin (n + 2) → ℝ)
    (hS : S ∈ feasibleSet P) (hX : X ∈ orderPolytope P (scheduleOrder P S)) :
    X ∈ feasibleSet P ∧ scheduleOrder P S ⊆ scheduleOrder P X := by
  have hsub : scheduleOrder P S ⊆ scheduleOrder P X := fun e he => ⟨he.1, hX.2 e he⟩
  exact ⟨res_of_order P S X hS hX.1 hsub, hsub⟩

lemma loc_of_pres {n : ℕ} {K : Type} (P : Project n K) (S S' : Fin (n + 2) → ℝ)
    (hS : S ∈ feasibleSet P) (h : IsOrderPreservingShift P S S') : IsLocalShift P S S' := by
  refine ⟨h.1, fun τ => S + (τ : ℝ) • (S' - S), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · funext i; simp
  · funext i; simp
  · intro τ
    apply seg_sub P S S' hS h.1.2.1 (Or.inl h.2)
    refine ⟨1 - (τ : ℝ), (τ : ℝ), ?_, τ.2.1, by ring, ?_⟩
    · linarith [τ.2.2]
    · funext i; simp; ring

lemma minc (a b c x y u v : ℝ) (h1 : c ≤ a - x) (h2 : c ≤ b - y) (hx : x ≤ y ∨ y ≤ x)
    (hu : u = min a b) (hv : v = min x y) : c ≤ u - v := by
  subst hu hv
  rcases hx with h | h
  · rw [min_eq_left h]
    have : c + x ≤ min a b := le_min (by linarith) (by linarith)
    linarith
  · rw [min_eq_right h]
    have : c + y ≤ min a b := le_min (by linarith) (by linarith)
    linarith

lemma maxc (a b c x y u v : ℝ) (h1 : c ≤ a - x) (h2 : c ≤ b - y) (hx : x ≤ y ∨ y ≤ x)
    (hu : u = max a b) (hv : v = max x y) : c ≤ u - v := by
  subst hu hv
  rcases hx with h | h
  · rw [max_eq_right h]
    have : max a b ≥ c + y := by
      have : c + y ≤ b := by linarith
      exact le_trans this (le_max_right _ _)
    linarith
  · rw [max_eq_left h]
    have : max a b ≥ c + x := by
      have : c + x ≤ a := by linarith
      exact le_trans this (le_max_left _ _)
    linarith

lemma qas_le {n : ℕ} {K : Type} (P : Project n K) (S T : Fin (n + 2) → ℝ)
    (hS : IsQuasiactive P S) (hT : T ∈ feasibleSet P)
    (hO : scheduleOrder P S ⊆ scheduleOrder P T) : S ≤ T := by
  set M : Fin (n + 2) → ℝ := fun i => min (S i) (T i) with hM
  have hMp : M ∈ orderPolytope P (scheduleOrder P S) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [hM, hS.1.1.1, hT.1.1]
    · intro i; exact le_min (hS.1.1.2.1 i) (hT.1.2.1 i)
    · intro e he
      exact minc _ _ _ _ _ _ _ (by linarith [hS.1.1.2.2 e he]) (by linarith [hT.1.2.2 e he])
        (le_total _ _) rfl rfl
    · intro e he
      have h1 := he.2
      have h2 := (hO he).2
      have := minc (S e.2) (T e.2) (P.p e.1) (S e.1) (T e.1) (M e.2) (M e.1)
        (by linarith) (by linarith) (le_total _ _) rfl rfl
      linarith
  obtain ⟨hMf, _⟩ := pp_shift P S M hS.1 hMp
  by_contra hne
  have hneM : M ≠ S := by
    intro h
    apply hne
    intro i
    have := congrFun h i
    simp only [hM] at this
    exact (min_eq_left_iff.1 this)
  refine hS.2 ⟨M, ⟨⟨hS.1, hMf, hneM⟩, (pp_shift P S M hS.1 hMp).2⟩, ?_, hneM⟩
  intro i; exact min_le_left _ _

lemma anti_ge {n : ℕ} {K : Type} (P : Project n K) (S T : Fin (n + 2) → ℝ)
    (hS : IsAntiactive P S) (hT : T ∈ feasibleSet P)
    (hO : scheduleOrder P S ⊆ scheduleOrder P T) : T ≤ S := by
  set M : Fin (n + 2) → ℝ := fun i => max (S i) (T i) with hM
  have hMp : M ∈ orderPolytope P (scheduleOrder P S) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [hM, hS.1.1.1, hT.1.1]
    · intro i; exact le_trans (hS.1.1.2.1 i) (le_max_left _ _)
    · intro e he
      exact maxc _ _ _ _ _ _ _ (by linarith [hS.1.1.2.2 e he]) (by linarith [hT.1.2.2 e he])
        (le_total _ _) rfl rfl
    · intro e he
      have h1 := he.2
      have h2 := (hO he).2
      have := maxc (S e.2) (T e.2) (P.p e.1) (S e.1) (T e.1) (M e.2) (M e.1)
        (by linarith) (by linarith) (le_total _ _) rfl rfl
      linarith
  obtain ⟨hMf, _⟩ := pp_shift P S M hS.1 hMp
  by_contra hne
  have hneM : M ≠ S := by
    intro h
    apply hne
    intro i
    have := congrFun h i
    simp only [hM] at this
    exact (max_eq_left_iff.1 this)
  refine hS.2 ⟨M, ⟨hS.1, hMf, hneM⟩, ?_⟩
  exact ⟨fun i => le_max_left _ _, hneM⟩

lemma ev_nonneg (a b : ℝ) (ha : 0 ≤ a) (h : a = 0 → b = 0) :
    ∀ᶠ t in nhds (0:ℝ), 0 ≤ a + t * b := by
  by_cases h0 : a = 0
  · have := h h0
    exact Filter.Eventually.of_forall (fun t => by simp [h0, this])
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have hc : Continuous fun t : ℝ => a + t * b := by fun_prop
    have h1 : (0:ℝ) < a + 0 * b := by simpa using hpos
    filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds h1)] with t ht
    exact ht.le

lemma qss_inj {n : ℕ} {K : Type} (P : Project n K) (S T : Fin (n + 2) → ℝ)
    (hS : IsQuasistable P S) (hT : T ∈ feasibleSet P)
    (hO : scheduleOrder P S ⊆ scheduleOrder P T)
    (tE : ∀ e ∈ P.E, S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ) → T e.2 - T e.1 = (P.δ e.1 e.2 : ℝ))
    (tO : ∀ e ∈ scheduleOrder P S, S e.2 - S e.1 = (P.p e.1 : ℝ) → T e.2 - T e.1 = (P.p e.1 : ℝ))
    (tZ : ∀ i, S i = 0 → T i = 0) : T = S := by
  by_contra hne
  have hSf := hS.1
  have h0 : ∀ i, 0 ≤ S i + 0 := fun i => by simpa using hSf.1.2.1 i
  have hev : ∀ᶠ t in nhds (0:ℝ), (S + t • (T - S)) ∈ orderPolytope P (scheduleOrder P S) := by
    have e1 : ∀ᶠ t in nhds (0:ℝ), ∀ i, 0 ≤ S i + t * (T i - S i) := by
      rw [Filter.eventually_all]
      intro i
      exact ev_nonneg _ _ (hSf.1.2.1 i) (fun h => by have := tZ i h; linarith)
    have e2 : ∀ᶠ t in nhds (0:ℝ), ∀ e ∈ P.E,
        (P.δ e.1 e.2 : ℝ) ≤ (S e.2 + t * (T e.2 - S e.2)) - (S e.1 + t * (T e.1 - S e.1)) := by
      rw [Filter.eventually_all_finset]
      intro e he
      have := ev_nonneg (S e.2 - S e.1 - P.δ e.1 e.2) ((T e.2 - S e.2) - (T e.1 - S e.1))
        (by linarith [hSf.1.2.2 e he])
        (fun h => by have := tE e he (by linarith); linarith)
      filter_upwards [this] with t ht
      linarith
    have e3 : ∀ᶠ t in nhds (0:ℝ), ∀ e ∈ scheduleOrder P S,
        (S e.1 + t * (T e.1 - S e.1)) + (P.p e.1 : ℝ) ≤ (S e.2 + t * (T e.2 - S e.2)) := by
      rw [Filter.eventually_all_finite (Set.toFinite _)]
      intro e he
      have := ev_nonneg (S e.2 - (S e.1 + P.p e.1)) ((T e.2 - S e.2) - (T e.1 - S e.1))
        (by linarith [he.2])
        (fun h => by have := tO e he (by linarith); linarith)
      filter_upwards [this] with t ht
      linarith
    filter_upwards [e1, e2, e3] with t h1 h2 h3
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [hSf.1.1, hT.1.1]
    · intro i; simpa using h1 i
    · intro e he; simpa using h2 e he
    · intro e he; simpa using h3 e he
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem := @hs (-(δ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  obtain ⟨hf'', hO''⟩ := pp_shift P S _ hSf hmem
  have hne2 : S + (-(δ / 2)) • (T - S) ≠ S := by
    intro h
    apply hne
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
    have h2 : (δ / 2) * (T i - S i) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exfalso; linarith
    · linarith
  refine hS.2 ⟨T, S + (-(δ / 2)) • (T - S), ⟨⟨hSf, hT, hne⟩, hO⟩, ⟨⟨hSf, hf'', hne2⟩, hO''⟩,
    hne, hne2, -(δ / 2), by linarith, ?_⟩
  funext i; simp

lemma fin_qss {n : ℕ} {K : Type} (P : Project n K) : {S | IsQuasistable P S}.Finite := by
  classical
  let f : (Fin (n + 2) → ℝ) → Set (Fin (n + 2) × Fin (n + 2)) × Set (Fin (n + 2) × Fin (n + 2)) ×
      Set (Fin (n + 2) × Fin (n + 2)) × Set (Fin (n + 2)) := fun S =>
    (scheduleOrder P S, {e | e ∈ P.E ∧ S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ)},
     {e | e ∈ scheduleOrder P S ∧ S e.2 - S e.1 = (P.p e.1 : ℝ)}, {i | S i = 0})
  refine Set.Finite.of_injOn (f := f) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    (Set.toFinite _)
  intro S hS T hT h
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hS' : IsQuasistable P S := hS
  have hT' : IsQuasistable P T := hT
  refine (qss_inj P S T hS' hT'.1 (by rw [h1]) ?_ ?_ ?_).symm
  · intro e he hh
    have : e ∈ {e | e ∈ P.E ∧ T e.2 - T e.1 = (P.δ e.1 e.2 : ℝ)} := by
      rw [← h2]; exact ⟨he, hh⟩
    exact this.2
  · intro e he hh
    have : e ∈ {e | e ∈ scheduleOrder P T ∧ T e.2 - T e.1 = (P.p e.1 : ℝ)} := by
      rw [← h3]; exact ⟨he, hh⟩
    exact this.2
  · intro i hi
    have : i ∈ {i | T i = 0} := by rw [← h4]; exact hi
    exact this

lemma fin_qas {n : ℕ} {K : Type} (P : Project n K) : {S | IsQuasiactive P S}.Finite := by
  refine Set.Finite.of_injOn (f := scheduleOrder P) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    (Set.toFinite _)
  intro S hS T hT h
  have hS' : IsQuasiactive P S := hS
  have hT' : IsQuasiactive P T := hT
  exact le_antisymm (qas_le P S T hS' hT'.1 h.le) (qas_le P T S hT' hS'.1 h.ge)

lemma fin_anti {n : ℕ} {K : Type} (P : Project n K) : {S | IsAntiactive P S}.Finite := by
  refine Set.Finite.of_injOn (f := scheduleOrder P) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    (Set.toFinite _)
  intro S hS T hT h
  have hS' : IsAntiactive P S := hS
  have hT' : IsAntiactive P T := hT
  exact le_antisymm (anti_ge P T S hT' hS'.1 h.ge) (anti_ge P S T hS' hT'.1 h.le)

theorem main {n : ℕ} {K : Type} (P : Project n K) :
    {S | IsQuasistable P S}.Finite ∧ {S | IsPseudostable P S}.Finite ∧
    {S | IsSemistable P S}.Finite ∧ {S | IsStable P S}.Finite ∧
    {S | IsAntiactive P S}.Finite ∧ {S | IsQuasiactive P S}.Finite ∧
    {S | IsPseudoactive P S}.Finite ∧ {S | IsSemiactive P S}.Finite ∧
    {S | IsActive P S}.Finite := by
  have hq := fin_qss P
  have ha := fin_qas P
  refine ⟨hq, hq.subset ?_, hq.subset ?_, hq.subset ?_, fin_anti P, ha, ha.subset ?_,
    ha.subset ?_, ha.subset ?_⟩
  · rintro S ⟨hS, hno⟩
    exact ⟨hS, fun ⟨S', S'', h1, h2, h3⟩ =>
      hno ⟨S', S'', ⟨h1.1, Or.inl h1.2⟩, ⟨h2.1, Or.inl h2.2⟩, h3⟩⟩
  · rintro S ⟨hS, hno⟩
    exact ⟨hS, fun ⟨S', S'', h1, h2, h3⟩ =>
      hno ⟨S', S'', loc_of_pres P S S' hS h1, loc_of_pres P S S'' hS h2, h3⟩⟩
  · rintro S ⟨hS, hno⟩
    exact ⟨hS, fun ⟨S', S'', h1, h2, h3⟩ => hno ⟨S', S'', h1.1, h2.1, h3⟩⟩
  · rintro S ⟨hS, hno⟩
    exact ⟨hS, fun ⟨S', h1, h2⟩ => hno ⟨S', ⟨h1.1, Or.inl h1.2⟩, h2⟩⟩
  · rintro S ⟨hS, hno⟩
    exact ⟨hS, fun ⟨S', h1, h2⟩ => hno ⟨S', loc_of_pres P S S' hS h1, h2⟩⟩
  · rintro S ⟨hS, hno⟩
    exact ⟨hS, fun ⟨S', h1, h2⟩ => hno ⟨S', h1.1, h2⟩⟩

end ProjSchedTW.StableSchedules

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.StableSchedules.Project n K) :
    {S | ProjSchedTW.StableSchedules.IsQuasistable P S}.Finite ∧
    {S | ProjSchedTW.StableSchedules.IsPseudostable P S}.Finite ∧
    {S | ProjSchedTW.StableSchedules.IsSemistable P S}.Finite ∧
    {S | ProjSchedTW.StableSchedules.IsStable P S}.Finite ∧
    {S | ProjSchedTW.StableSchedules.IsAntiactive P S}.Finite ∧
    {S | ProjSchedTW.StableSchedules.IsQuasiactive P S}.Finite ∧
    {S | ProjSchedTW.StableSchedules.IsPseudoactive P S}.Finite ∧
    {S | ProjSchedTW.StableSchedules.IsSemiactive P S}.Finite ∧
    {S | ProjSchedTW.StableSchedules.IsActive P S}.Finite :=
  ProjSchedTW.StableSchedules.main P
