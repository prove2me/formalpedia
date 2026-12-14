-- Prove2me | solution 1 for ProjSchedTW.ObjectiveClasses.exists_stable_optimal_of_quasiconcave
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:05:10.582507+00:00
-- url     : https://prove2.me/submissions/6ea624f1-21e8-492f-87f5-c2750f735861

import Mathlib
import Definitions.hex_c7.hex_c8.Def_ProjSchedTW_ObjectiveClasses_Project
import Definitions.hex_34.hex_f6.Def_ProjSchedTW_ObjectiveClasses_Classes
set_option autoImplicit false
namespace ProjSchedTW.ObjectiveClasses

lemma walk_bound {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hS : S ∈ timeFeasibleSet P) {i j : Fin (n + 2)} {w : ℤ}
    (h : NetworkWalk P.E P.δ i j w) : (w : ℝ) ≤ S j - S i := by
  induction h with
  | refl => simp
  | step hw hm ih =>
    rename_i j l w
    have := hS.2.2 (j, l) hm
    push_cast
    simp only at this
    linarith

lemma poly_bdd {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hT : S ∈ timeFeasibleSet P) (i : Fin (n + 2)) :
    S i ≤ (P.dbar : ℝ) := by
  obtain ⟨w, hw, hwalk⟩ := P.path_to_last i
  have h1 := walk_bound P hT hwalk
  have h2 := hT.2.2 _ P.back_arc
  simp only [P.back_weight, hT.1] at h2
  have h3 : ((P.p i : ℤ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h4 : (0 : ℝ) ≤ (P.p i : ℝ) := Nat.cast_nonneg _
  push_cast at h2 h3
  linarith

lemma poly_feasible {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hS : S ∈ feasibleSet P) : orderPolytope P (scheduleOrder P S) ⊆ feasibleSet P := by
  intro S' hS'
  refine ⟨hS'.1, hS'.1.1, hS'.1.2.1, fun k t ht => ?_⟩
  classical
  by_cases hA : (activeSet P S' t).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (activeSet P S' t) S hA
    have hsub : activeSet P S' t ⊆ activeSet P S (S m) := by
      intro i hi
      have hi' := hi
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hm ⊢
      refine ⟨hmax i hi, ?_⟩
      by_cases him : i = m
      · subst him; exact lt_add_of_pos_right _ (by
          have := lt_of_le_of_lt hi'.1 hi'.2
          have hp : (0 : ℝ) < P.p i := by linarith
          exact hp)
      · by_contra hnot
        push Not at hnot
        have hord : (i, m) ∈ scheduleOrder P S := by
          refine ⟨him, ?_⟩
          simpa using hnot
        have := hS'.2 _ hord
        simp only at this
        linarith [hm.1, hm.2, hi'.1, hi'.2]
    have h0 : 0 ≤ S m := hS.1.2.1 m
    calc usage P S' k t = ∑ i ∈ activeSet P S' t, P.r i k := rfl
      _ ≤ ∑ i ∈ activeSet P S (S m), P.r i k :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ P.R k := hS.2.2.2 k _ h0
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    simp [usage, hA]


lemma good_map {n : ℕ} {K : Type} (P : Project n K) (ψ : ℝ → ℝ) (hm : Monotone ψ) (h0 : ψ 0 = 0)
    (hper : ∀ t : ℝ, ∀ c : ℤ, ψ (t + c) = ψ t + c) {S : Fin (n + 2) → ℝ}
    (hS : S ∈ feasibleSet P) : (fun i => ψ (S i)) ∈ feasibleSet P := by
  have hT : (fun i => ψ (S i)) ∈ timeFeasibleSet P := by
    refine ⟨?_, fun i => ?_, fun e he => ?_⟩
    · simp [hS.1.1, h0]
    · have := hm (hS.1.2.1 i); simpa [h0] using this
    · have h1 := hS.1.2.2 e he
      have h2 := hm (show S e.1 + (P.δ e.1 e.2 : ℝ) ≤ S e.2 by linarith)
      have h3 := hper (S e.1) (P.δ e.1 e.2)
      simp only
      linarith
  have hO : (fun i => ψ (S i)) ∈ orderPolytope P (scheduleOrder P S) := by
    refine ⟨hT, fun e he => ?_⟩
    have h2 := hm he.2
    have h3 := hper (S e.1) (P.p e.1 : ℤ)
    push_cast at h3
    simp only
    linarith
  exact poly_feasible P hS hO

noncomputable def phiMap (a t : ℝ) : ℝ := (⌊t⌋ : ℝ) + max 0 ((Int.fract t - a) / (1 - a))

lemma phiMap_props (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Monotone (phiMap a) ∧ phiMap a 0 = 0 ∧ ∀ t : ℝ, ∀ c : ℤ, phiMap a (t + c) = phiMap a t + c := by
  have h1a : 0 < 1 - a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t s hts
    unfold phiMap
    rcases eq_or_lt_of_le (Int.floor_mono hts) with h | h
    · rw [h]
      have : Int.fract t ≤ Int.fract s := by
        rw [Int.fract, Int.fract, h]; linarith
      have : (Int.fract t - a) / (1 - a) ≤ (Int.fract s - a) / (1 - a) :=
        div_le_div_of_nonneg_right (by linarith) h1a.le
      have := max_le_max (le_refl (0:ℝ)) this
      linarith
    · have h2 : ((⌊t⌋ : ℤ) : ℝ) + 1 ≤ (⌊s⌋ : ℝ) := by exact_mod_cast h
      have h3 : (Int.fract t - a) / (1 - a) < 1 := by
        rw [div_lt_one h1a]; linarith [Int.fract_lt_one t]
      have h4 : max 0 ((Int.fract t - a) / (1 - a)) < 1 := max_lt one_pos h3
      have h5 : 0 ≤ max 0 ((Int.fract s - a) / (1 - a)) := le_max_left _ _
      linarith
  · unfold phiMap
    have : (Int.fract (0:ℝ) - a) / (1 - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp; linarith) h1a.le
    rw [max_eq_left this]; simp
  · intro t c
    unfold phiMap
    rw [Int.floor_add_intCast, Int.fract_add_intCast]
    push_cast; ring

lemma ceil_props : Monotone (fun t : ℝ => ((⌈t⌉ : ℤ) : ℝ)) ∧ (fun t : ℝ => ((⌈t⌉ : ℤ) : ℝ)) 0 = 0 ∧
    ∀ t : ℝ, ∀ c : ℤ, (fun t : ℝ => ((⌈t⌉ : ℤ) : ℝ)) (t + c) = (fun t : ℝ => ((⌈t⌉ : ℤ) : ℝ)) t + c := by
  refine ⟨fun t s h => Int.cast_le.mpr (Int.ceil_mono h), by simp, fun t c => ?_⟩
  simp only [Int.ceil_add_intCast]; push_cast; ring

lemma decomp (a t : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hf : Int.fract t = 0 ∨ a ≤ Int.fract t) :
    a * (⌈t⌉ : ℝ) + (1 - a) * phiMap a t = t := by
  have h1a : 0 < 1 - a := by linarith
  have ht := Int.floor_add_fract t
  unfold phiMap
  rcases hf with h | h
  · have hc : (⌈t⌉ : ℝ) = (⌊t⌋ : ℝ) := by
      have : t = (⌊t⌋ : ℝ) := by linarith
      rw [this]; simp
    have : (Int.fract t - a) / (1 - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) h1a.le
    rw [max_eq_left this, hc]; linarith
  · have hpos : 0 < Int.fract t := lt_of_lt_of_le ha0 h
    have hc : (⌈t⌉ : ℝ) = (⌊t⌋ : ℝ) + 1 := by
      have : ⌈t⌉ = ⌊t⌋ + 1 := by
        rw [Int.ceil_eq_iff]
        constructor
        · push_cast; linarith
        · push_cast; linarith [Int.fract_lt_one t]
      rw [this]; push_cast; ring
    have h0 : 0 ≤ (Int.fract t - a) / (1 - a) := div_nonneg (by linarith) h1a.le
    rw [max_eq_right h0, hc]
    field_simp
    linarith

lemma hull_cover {n : ℕ} {K : Type} (P : Project n K) :
    feasibleSet P ⊆ convexHull ℝ {S | S ∈ feasibleSet P ∧ ∀ i, ∃ z : ℤ, S i = z} := by
  classical
  set F : Set (Fin (n + 2) → ℝ) := {S | S ∈ feasibleSet P ∧ ∀ i, ∃ z : ℤ, S i = z} with hF
  let Fr : (Fin (n + 2) → ℝ) → Finset ℝ := fun S =>
    (Finset.univ.image (fun i => Int.fract (S i))).filter (fun x => 0 < x)
  suffices H : ∀ m : ℕ, ∀ S, S ∈ feasibleSet P → (Fr S).card = m → S ∈ convexHull ℝ F by
    intro S hS; exact H _ S hS rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hS hm
    by_cases h0 : Fr S = ∅
    · apply subset_convexHull ℝ F
      refine ⟨hS, fun i => ⟨⌊S i⌋, ?_⟩⟩
      by_contra hne
      have hp : 0 < Int.fract (S i) := by
        rcases (Int.fract_nonneg (S i)).lt_or_eq with h | h
        · exact h
        · exfalso; apply hne
          have := Int.floor_add_fract (S i)
          rw [← h] at this; linarith
      have : Int.fract (S i) ∈ Fr S := by
        simp only [Fr, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨i, rfl⟩, hp⟩
      rw [h0] at this; simp at this
    · have hne : (Fr S).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      set a := (Fr S).min' hne with ha
      have haM : a ∈ Fr S := Finset.min'_mem _ _
      have ha0 : 0 < a := by
        have := haM; simp only [Fr, Finset.mem_filter] at this; exact this.2
      have ha1 : a < 1 := by
        have := haM
        simp only [Fr, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at this
        obtain ⟨⟨i, hi⟩, _⟩ := this
        rw [← hi]; exact Int.fract_lt_one _
      have hmin : ∀ i, Int.fract (S i) = 0 ∨ a ≤ Int.fract (S i) := by
        intro i
        rcases (Int.fract_nonneg (S i)).lt_or_eq with h | h
        · right
          apply Finset.min'_le
          simp only [Fr, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨i, rfl⟩, h⟩
        · left; exact h.symm
      obtain ⟨hm1, h01, hp1⟩ := ceil_props
      obtain ⟨hm2, h02, hp2⟩ := phiMap_props a ha0 ha1
      have hS1 := good_map P _ hm1 h01 hp1 hS
      have hS2 := good_map P _ hm2 h02 hp2 hS
      have hS1F : (fun i => ((⌈S i⌉ : ℤ) : ℝ)) ∈ F := ⟨hS1, fun i => ⟨⌈S i⌉, rfl⟩⟩
      have hcard : (Fr (fun i => phiMap a (S i))).card < m := by
        have hsub : Fr (fun i => phiMap a (S i)) ⊆
            ((Fr S).erase a).image (fun f => (f - a) / (1 - a)) := by
          intro x hx
          simp only [Fr, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨i, hi⟩, hxpos⟩ := hx
          have hfr : Int.fract (phiMap a (S i)) = max 0 ((Int.fract (S i) - a) / (1 - a)) := by
            unfold phiMap
            rw [Int.fract_intCast_add]
            apply Int.fract_eq_self.mpr
            have h1a : 0 < 1 - a := by linarith
            refine ⟨le_max_left _ _, max_lt one_pos ?_⟩
            rw [div_lt_one h1a]; linarith [Int.fract_lt_one (S i)]
          rw [hfr] at hi
          rw [← hi] at hxpos
          have hpos : 0 < (Int.fract (S i) - a) / (1 - a) := by
            rcases le_or_gt ((Int.fract (S i) - a) / (1 - a)) 0 with h | h
            · rw [max_eq_left h] at hxpos; exact absurd hxpos (lt_irrefl _)
            · exact h
          have h1a : 0 < 1 - a := by linarith
          have hgt : a < Int.fract (S i) := by
            by_contra hh; push Not at hh
            have : (Int.fract (S i) - a) / (1 - a) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) h1a.le
            linarith
          rw [Finset.mem_image]
          refine ⟨Int.fract (S i), ?_, ?_⟩
          · rw [Finset.mem_erase]
            refine ⟨ne_of_gt hgt, ?_⟩
            simp only [Fr, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨⟨i, rfl⟩, lt_trans ha0 hgt⟩
          · rw [← hi, max_eq_right hpos.le]
        calc (Fr (fun i => phiMap a (S i))).card
            ≤ (((Fr S).erase a).image (fun f => (f - a) / (1 - a))).card := Finset.card_le_card hsub
          _ ≤ ((Fr S).erase a).card := Finset.card_image_le
          _ < (Fr S).card := Finset.card_erase_lt_of_mem haM
          _ = m := hm
      have hS2h := ih _ hcard (fun i => phiMap a (S i)) hS2 rfl
      have heq : S = a • (fun i => ((⌈S i⌉ : ℤ) : ℝ)) + (1 - a) • (fun i => phiMap a (S i)) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact (decomp a (S i) ha0 ha1 (hmin i)).symm
      rw [heq]
      exact (convex_convexHull ℝ F) (subset_convexHull ℝ F hS1F) hS2h ha0.le (by linarith)
        (by ring)

lemma F_finite {n : ℕ} {K : Type} (P : Project n K) :
    {S : Fin (n + 2) → ℝ | S ∈ feasibleSet P ∧ ∀ i, ∃ z : ℤ, S i = z}.Finite := by
  refine ((Set.finite_Icc (0 : Fin (n + 2) → ℤ) (fun _ => (P.dbar : ℤ))).image
    (fun g : Fin (n + 2) → ℤ => fun i => (g i : ℝ))).subset ?_
  rintro S ⟨hS, hz⟩
  refine ⟨fun i => ⌊S i⌋, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · exact Int.floor_nonneg.mpr (hS.1.2.1 i)
  · have h1 : (⌊S i⌋ : ℝ) ≤ S i := Int.floor_le _
    have h2 := poly_bdd P hS.1 i
    have : (⌊S i⌋ : ℝ) ≤ ((P.dbar : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · funext i
    obtain ⟨z, hz⟩ := hz i
    simp [hz]

theorem main {n : ℕ} {K : Type} (P : Project n K)
    (f : (Fin (n + 2) → ℝ) → ℝ) (hf : IsQuasiconcave f) (hS : (feasibleSet P).Nonempty) :
    ∃ S : Fin (n + 2) → ℝ, IsStable P S ∧ IsOptimal P f S := by
  classical
  set F : Set (Fin (n + 2) → ℝ) := {S | S ∈ feasibleSet P ∧ ∀ i, ∃ z : ℤ, S i = z} with hF
  have hFfin : F.Finite := F_finite P
  have hcov : feasibleSet P ⊆ convexHull ℝ F := hull_cover P
  set H := convexHull ℝ F with hH
  have hHc : IsCompact H := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFfin)
  have hHconv : Convex ℝ H := convex_convexHull ℝ F
  have hFS : F ⊆ feasibleSet P := fun S hS => hS.1
  have hext : H.extremePoints ℝ ⊆ F := extremePoints_convexHull_subset
  have hextfin : (H.extremePoints ℝ).Finite := hFfin.subset hext
  have hKM : convexHull ℝ (H.extremePoints ℝ) = H := by
    have h1 := closure_convexHull_extremePoints hHc hHconv
    rwa [(Set.Finite.isCompact_convexHull (𝕜 := ℝ) hextfin).isClosed.closure_eq] at h1
  have hHne : H.Nonempty := by
    obtain ⟨S, hS⟩ := hS; exact ⟨S, hcov hS⟩
  have hextne : (H.extremePoints ℝ).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, convexHull_empty (𝕜 := ℝ)] at hKM
    rw [← hKM] at hHne; simp at hHne
  obtain ⟨v, hv, hvmin⟩ := Set.exists_min_image _ f hextfin hextne
  have hvF : v ∈ feasibleSet P := hFS (hext hv)
  have hsl : convexHull ℝ (H.extremePoints ℝ) ⊆ {y | y ∈ orthant n ∧ f v ≤ f y} := by
    apply convexHull_min
    · intro e he
      exact ⟨fun i => (hFS (hext he)).1.2.1 i, hvmin e he⟩
    · intro y1 hy1 y2 hy2 a b ha hb hab
      have hb' : b = 1 - a := by linarith
      subst hb'
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hy1.1 i)) (mul_nonneg hb (hy2.1 i))
      · exact le_trans (le_min hy1.2 hy2.2) (hf y1 hy1.1 y2 hy2.1 a ha (by linarith))
  refine ⟨v, ⟨hvF, ?_⟩, hvF, fun S' hS' => ?_⟩
  · rintro ⟨S', S'', ⟨_, hS'f, hne'⟩, ⟨_, hS''f, hne''⟩, _, _, lam, hlam, hrel⟩
    have hrel' : S'' = v + lam • (S' - v) := by
      have := hrel; rw [sub_eq_iff_eq_add'] at this; exact this
    have hne1 : (1 - lam) ≠ 0 := by linarith
    have hseg : v ∈ openSegment ℝ S' S'' := by
      refine ⟨-lam / (1 - lam), 1 / (1 - lam), ?_, ?_, ?_, ?_⟩
      · exact div_pos (by linarith) (by linarith)
      · exact div_pos one_pos (by linarith)
      · field_simp; ring
      · rw [hrel']
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        field_simp
        ring
    have := (mem_extremePoints.mp hv).2 S' (hcov hS'f) S'' (hcov hS''f) hseg
    exact hne' this.1
  · have := hsl (by rw [hKM]; exact hcov hS')
    exact this.2

end ProjSchedTW.ObjectiveClasses

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.ObjectiveClasses.Project n K)
    (f : (Fin (n + 2) → ℝ) → ℝ) (hf : ProjSchedTW.ObjectiveClasses.IsQuasiconcave f)
    (hS : (ProjSchedTW.ObjectiveClasses.feasibleSet P).Nonempty) :
    ∃ S : Fin (n + 2) → ℝ, ProjSchedTW.ObjectiveClasses.IsStable P S ∧
      ProjSchedTW.ObjectiveClasses.IsOptimal P f S :=
  ProjSchedTW.ObjectiveClasses.main P f hf hS
