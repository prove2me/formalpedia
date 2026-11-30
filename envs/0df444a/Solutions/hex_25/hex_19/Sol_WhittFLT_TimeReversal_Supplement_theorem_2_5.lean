-- Prove2me | solution 1 for WhittFLT.TimeReversal.Supplement.theorem_2_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:57:20.66415+00:00
-- url     : https://prove2.me/submissions/5fb20269-7dc5-45fb-a6c9-0546ecfcedf9

import Mathlib
import Definitions.hex_64.hex_18.Def_WhittFLT_TimeReversal_Supplement_IntegralMetrics

open WhittFLT
open WhittFLT.TimeReversal
open WhittFLT.TimeReversal.Supplement

open Set Filter Topology MeasureTheory
open WhittFLT.Composition
set_option maxHeartbeats 0

theorem solution {S : Type*} [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    {ι : Type*} :
    (∀ a : ℝ, IsPathMetric (Ici a) (metric22 (S := S) a)) ∧
    IsPathMetric univ (metric23 (S := S)) ∧
    (∀ (a : ℝ) (L : Filter ι) (xs : ι → ℝ → S) (x : ℝ → S),
      (∀ i, IsCadlagOn (Ici a) (xs i)) → IsCadlagOn (Ici a) x →
      (Tendsto (fun i => metric22 a (xs i) x) L (𝓝 0) ↔ J1Net (Ici a) L xs x)) ∧
    (∀ (L : Filter ι) (xs : ι → ℝ → S) (x : ℝ → S),
      (∀ i, IsCadlagOn univ (xs i)) → IsCadlagOn univ x →
      (Tendsto (fun i => metric23 (xs i) x) L (𝓝 0) ↔ J1Net univ L xs x)) := by
        all_goals
          classical
          -- the identity is a time change
          have hid : ∀ a b : ℝ, IsTimeChange a b id := fun a b =>
            ⟨strictMonoOn_id, continuousOn_id, image_id _⟩
          -- equal paths have J1 distance zero
          have j1_eq : ∀ (a b : ℝ) (x y : ℝ → S), EqOn x y (Icc a b) → j1Dist a b x y = 0 := by
            intro a b x y h
            refine le_antisymm ?_ (zero_le)
            refine (iInf₂_le id (hid a b)).trans ?_
            refine max_le ?_ ?_
            · refine iSup₂_le fun t _ => ?_
              simp
            · refine iSup₂_le fun t ht => ?_
              simp [h ht]
          -- triangle inequality for j1Dist
          have j1_tri : ∀ (a b : ℝ) (x y z : ℝ → S), j1Dist a b x z ≤ j1Dist a b x y + j1Dist a b y z := by
            intro a b x y z
            have key : ∀ l1, IsTimeChange a b l1 → ∀ l2, IsTimeChange a b l2 →
                j1Dist a b x z ≤ max (supDist a b l1 id) (supDist a b x (y ∘ l1)) +
                  max (supDist a b l2 id) (supDist a b y (z ∘ l2)) := by
              intro l1 hl1 l2 hl2
              have hmaps : MapsTo l1 (Icc a b) (Icc a b) := by
                intro u hu; rw [← hl1.2.2]; exact mem_image_of_mem _ hu
              have hc : IsTimeChange a b (l2 ∘ l1) := by
                refine ⟨fun u hu v hv huv => hl2.1 (hmaps hu) (hmaps hv) (hl1.1 hu hv huv),
                  hl2.2.1.comp hl1.2.1 hmaps, ?_⟩
                rw [image_comp, hl1.2.2, hl2.2.2]
              refine (iInf₂_le (l2 ∘ l1) hc).trans ?_
              have hA : supDist a b (l2 ∘ l1) id ≤ supDist a b l1 id + supDist a b l2 id := by
                refine iSup₂_le fun u hu => ?_
                calc edist ((l2 ∘ l1) u) (id u) ≤ edist (l1 u) (id u) + edist (l2 (l1 u)) (id (l1 u)) := by
                      rw [add_comm]; exact edist_triangle _ _ _
                  _ ≤ _ := add_le_add (le_iSup₂ (f := fun t _ => edist (l1 t) (id t)) u hu)
                        (le_iSup₂ (f := fun t _ => edist (l2 t) (id t)) (l1 u) (hmaps hu))
              have hB : supDist a b x (z ∘ (l2 ∘ l1)) ≤ supDist a b x (y ∘ l1) + supDist a b y (z ∘ l2) := by
                refine iSup₂_le fun u hu => ?_
                calc edist (x u) ((z ∘ (l2 ∘ l1)) u) ≤ edist (x u) ((y ∘ l1) u) + edist (y (l1 u)) ((z ∘ l2) (l1 u)) :=
                      edist_triangle _ _ _
                  _ ≤ _ := add_le_add (le_iSup₂ (f := fun t _ => edist (x t) ((y ∘ l1) t)) u hu)
                        (le_iSup₂ (f := fun t _ => edist (y t) ((z ∘ l2) t)) (l1 u) (hmaps hu))
              exact max_le (hA.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
                (hB.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
            unfold j1Dist
            simp only [ENNReal.iInf_add, ENNReal.add_iInf]
            exact le_iInf₂ fun l1 hl1 => le_iInf₂ fun l2 hl2 => key l2 hl2 l1 hl1
          -- symmetry for j1Dist
          have j1_symm_le : ∀ (a b : ℝ) (x y : ℝ → S), j1Dist a b x y ≤ j1Dist a b y x := by
            intro a b x y
            refine le_iInf₂ fun l hl => ?_
            have hmaps : ∀ u ∈ Icc a b, l u ∈ Icc a b := by
              intro u hu; rw [← hl.2.2]; exact mem_image_of_mem _ hu
            let f : Icc a b → Icc a b := fun u => ⟨l u.1, hmaps u.1 u.2⟩
            have hfm : StrictMono f := fun u v huv => hl.1 u.2 v.2 huv
            have hfs : Function.Surjective f := by
              intro v
              have : v.1 ∈ l '' Icc a b := by rw [hl.2.2]; exact v.2
              obtain ⟨u, hu, hlu⟩ := this
              exact ⟨⟨u, hu⟩, Subtype.ext hlu⟩
            let e := StrictMono.orderIsoOfSurjective f hfm hfs
            let l' : ℝ → ℝ := fun u => if h : u ∈ Icc a b then (e.symm ⟨u, h⟩ : ℝ) else u
            have hl'l : ∀ v ∈ Icc a b, l' (l v) = v := by
              intro v hv
              simp only [l', dif_pos (hmaps v hv)]
              have : (⟨l v, hmaps v hv⟩ : Icc a b) = e ⟨v, hv⟩ := by
                simp [e, f]
              rw [this, OrderIso.symm_apply_apply]
            have hl'mem : ∀ u (h : u ∈ Icc a b), l' u = (e.symm ⟨u, h⟩ : ℝ) := by
              intro u h; simp only [l', dif_pos h]
            have htc : IsTimeChange a b l' := by
              refine ⟨fun u hu v hv huv => ?_, ?_, ?_⟩
              · rw [hl'mem u hu, hl'mem v hv]
                exact e.symm.strictMono (show (⟨u, hu⟩ : Icc a b) < ⟨v, hv⟩ from huv)
              · rw [continuousOn_iff_continuous_domRestrict]
                exact (continuous_subtype_val.comp e.symm.continuous).congr
                  (fun u => (hl'mem u.1 u.2).symm)
              · apply Subset.antisymm
                · rintro _ ⟨u, hu, rfl⟩; rw [hl'mem u hu]; exact (e.symm ⟨u, hu⟩).2
                · intro v hv; exact ⟨l v, hmaps v hv, hl'l v hv⟩
            refine (iInf₂_le l' htc).trans (max_le_max ?_ ?_)
            · refine iSup₂_le fun u hu => ?_
              have : u ∈ l '' Icc a b := by rw [hl.2.2]; exact hu
              obtain ⟨v, hv, rfl⟩ := this
              rw [hl'l v hv, edist_comm]
              exact le_iSup₂ (f := fun t _ => edist (l t) (id t)) v hv
            · refine iSup₂_le fun u hu => ?_
              have : u ∈ l '' Icc a b := by rw [hl.2.2]; exact hu
              obtain ⟨v, hv, rfl⟩ := this
              simp only [Function.comp_apply]
              rw [hl'l v hv, edist_comm]
              exact le_iSup₂ (f := fun t _ => edist (y t) ((x ∘ l) t)) v hv
          have j1_symm : ∀ (a b : ℝ) (x y : ℝ → S), j1Dist a b x y = j1Dist a b y x := fun a b x y =>
            le_antisymm (j1_symm_le a b x y) (j1_symm_le a b y x)
          -- uniform lower bound near a point where the paths differ
          have j1_low : ∀ (x y : ℝ → S) (s : ℝ), ContinuousWithinAt x (Ici s) s →
              ContinuousWithinAt y (Ici s) s → x s ≠ y s →
              ∃ δ : ℝ, 0 < δ ∧ ∀ a' t : ℝ, s ∈ Icc a' t → ENNReal.ofReal δ ≤ j1Dist a' t x y := by
            intro x y s hx hy hne
            set r := dist (x s) (y s) with hr
            have hr0 : 0 < r := dist_pos.2 hne
            obtain ⟨η1, hη1, h1⟩ := Metric.continuousWithinAt_iff.1 hx (r/4) (by linarith)
            obtain ⟨η2, hη2, h2⟩ := Metric.continuousWithinAt_iff.1 hy (r/4) (by linarith)
            refine ⟨min (min η1 η2) (r/4), lt_min (lt_min hη1 hη2) (by linarith), fun a' t hst => ?_⟩
            set δ := min (min η1 η2) (r/4) with hδ
            have hδ1 : δ ≤ η1 := (min_le_left _ _).trans (min_le_left _ _)
            have hδ2 : δ ≤ η2 := (min_le_left _ _).trans (min_le_right _ _)
            have hδ3 : δ ≤ r/4 := min_le_right _ _
            refine le_iInf₂ fun l hl => ?_
            by_contra hcon
            push Not at hcon
            have hA : ∀ u ∈ Icc a' t, dist (l u) u < δ := by
              intro u hu
              have : edist (l u) (id u) < ENNReal.ofReal δ :=
                lt_of_le_of_lt (le_iSup₂ (f := fun t _ => edist (l t) (id t)) u hu)
                  (lt_of_le_of_lt (le_max_left _ _) hcon)
              exact edist_lt_ofReal.1 this
            have hB : ∀ u ∈ Icc a' t, dist (x u) (y (l u)) < δ := by
              intro u hu
              have : edist (x u) ((y ∘ l) u) < ENNReal.ofReal δ :=
                lt_of_le_of_lt (le_iSup₂ (f := fun t _ => edist (x t) ((y ∘ l) t)) u hu)
                  (lt_of_le_of_lt (le_max_right _ _) hcon)
              exact edist_lt_ofReal.1 this
            rcases le_or_gt s (l s) with hs | hs
            · have d1 := hA s hst
              have d2 := hB s hst
              have d3 := h2 (x := l s) (show l s ∈ Ici s from hs) (lt_of_lt_of_le d1 hδ2)
              have := dist_triangle (x s) (y (l s)) (y s)
              linarith
            · have hmem : s ∈ l '' Icc a' t := by rw [hl.2.2]; exact hst
              obtain ⟨u, hu, hlu⟩ := hmem
              have hus : s < u := by
                by_contra hus
                push Not at hus
                have := hl.1.monotoneOn hu hst hus
                linarith
              have d1 := hA u hu
              rw [hlu] at d1
              have d2 := hB u hu
              rw [hlu] at d2
              have d3 := h1 (x := u) (show u ∈ Ici s from hus.le)
                (lt_of_lt_of_le (by rw [dist_comm]; exact d1) hδ1)
              have := dist_triangle (x s) (x u) (y s)
              rw [dist_comm (x s) (x u)] at this
              linarith
          -- min 1 is subadditive along the J1 triangle inequality
          have min_tri : ∀ (a b : ℝ) (x y z : ℝ → S),
              min 1 (j1Dist a b x z) ≤ min 1 (j1Dist a b x y) + min 1 (j1Dist a b y z) := by
            intro a b x y z
            have h := j1_tri a b x y z
            rcases le_total (j1Dist a b x y) 1 with h1 | h1 <;>
              rcases le_total (j1Dist a b y z) 1 with h2 | h2
            · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right _ _).trans h
            · rw [min_eq_left h2]; exact (min_le_left _ _).trans le_add_self
            · rw [min_eq_left h1]; exact (min_le_left _ _).trans le_self_add
            · rw [min_eq_left h1]; exact (min_le_left _ _).trans le_self_add
          -- measurability of the truncated J1 distance in the right endpoint (needed for additivity)
          -- a time change fixes the left endpoint
          have tc_left : ∀ (a b : ℝ) (l : ℝ → ℝ), a ≤ b → IsTimeChange a b l → l a = a := by
            intro a b l hab hl
            have : a ∈ l '' Icc a b := by rw [hl.2.2]; exact ⟨le_rfl, hab⟩
            obtain ⟨u, hu, hlu⟩ := this
            have h1 : l a ∈ Icc a b := by rw [← hl.2.2]; exact mem_image_of_mem _ ⟨le_rfl, hab⟩
            have := hl.1.monotoneOn ⟨le_rfl, hab⟩ hu hu.1
            linarith [h1.1]
          have tc_right : ∀ (a b : ℝ) (l : ℝ → ℝ), a ≤ b → IsTimeChange a b l → l b = b := by
            intro a b l hab hl
            have : b ∈ l '' Icc a b := by rw [hl.2.2]; exact ⟨hab, le_rfl⟩
            obtain ⟨u, hu, hlu⟩ := this
            have h1 : l b ∈ Icc a b := by rw [← hl.2.2]; exact mem_image_of_mem _ ⟨hab, le_rfl⟩
            have := hl.1.monotoneOn hu ⟨hab, le_rfl⟩ hu.2
            linarith [h1.2]
          -- building a time change from strict monotonicity, continuity, endpoints
          have mk_tc : ∀ (a b : ℝ) (l : ℝ → ℝ), a ≤ b → StrictMonoOn l (Icc a b) → ContinuousOn l (Icc a b) →
              l a = a → l b = b → IsTimeChange a b l := by
            intro a b l hab hm hc ha hb
            refine ⟨hm, hc, Subset.antisymm ?_ ?_⟩
            · rintro _ ⟨u, hu, rfl⟩
              refine ⟨?_, ?_⟩
              · rw [← ha]; exact hm.monotoneOn ⟨le_rfl, hab⟩ hu hu.1
              · rw [← hb]; exact hm.monotoneOn hu ⟨hab, le_rfl⟩ hu.2
            · have := intermediate_value_Icc hab hc
              rw [ha, hb] at this; exact this
          have usc : ∀ (a t : ℝ) (x y : ℝ → S), a < t → ContinuousAt x t → ContinuousAt y t →
              ∀ c, j1Dist a t x y < c → ∀ᶠ t' in 𝓝 t, j1Dist a t' x y < c := by
            intro a t x y hat hxt hyt c hc
            obtain ⟨l, hlc⟩ := iInf_lt_iff.1 hc
            obtain ⟨hl, hK⟩ := iInf_lt_iff.1 hlc
            set K := max (supDist a t l id) (supDist a t x (y ∘ l)) with hKdef
            obtain ⟨e, he, hKe⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hK
            have he2 : (0 : ENNReal) < (e : ENNReal) / 2 := by
              apply ENNReal.div_pos_iff.2; exact ⟨by exact_mod_cast he.ne', by simp⟩
            have hlt := tc_right a t l hat.le hl
            have hxy : edist (x t) (y t) ≤ K := by
              refine le_trans ?_ (le_max_right _ _)
              have : edist (x t) ((y ∘ l) t) ≤ supDist a t x (y ∘ l) :=
                le_iSup₂ (f := fun u (_ : u ∈ Icc a t) => edist (x u) ((y ∘ l) u)) t ⟨hat.le, le_rfl⟩
              rwa [Function.comp_apply, hlt] at this
            have hev : ∀ᶠ u in 𝓝 t, edist (x u) (x t) < (e : ENNReal) / 2 ∧ edist (y u) (y t) < (e : ENNReal) / 2 :=
              (EMetric.tendsto_nhds.1 hxt _ he2).and (EMetric.tendsto_nhds.1 hyt _ he2)
            obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 hev
            have hcross : ∀ u v, dist u t < ρ → dist v t < ρ → edist (x u) (y v) ≤ K + e := by
              intro u v hu hv
              have h1 := (hρP hu).1
              have h2 := (hρP hv).2
              calc edist (x u) (y v) ≤ edist (x u) (x t) + edist (x t) (y t) + edist (y t) (y v) :=
                    edist_triangle4 _ _ _ _
                _ ≤ (e : ENNReal) / 2 + K + (e : ENNReal) / 2 := by
                    gcongr; rw [edist_comm]; exact h2.le
                _ = K + e := by rw [add_comm _ K, add_assoc, ENNReal.add_halves]
            have hA : ∀ u ∈ Icc a t, edist (l u) u ≤ K := fun u hu =>
              (le_iSup₂ (f := fun u (_ : u ∈ Icc a t) => edist (l u) (id u)) u hu).trans (le_max_left _ _)
            have hB : ∀ u ∈ Icc a t, edist (x u) (y (l u)) ≤ K := fun u hu =>
              (le_iSup₂ (f := fun u (_ : u ∈ Icc a t) => edist (x u) ((y ∘ l) u)) u hu).trans (le_max_right _ _)
            have hmaps : ∀ u ∈ Icc a t, l u ∈ Icc a t := by
              intro u hu; rw [← hl.2.2]; exact mem_image_of_mem _ hu
            have hKe' : K ≤ K + e := le_self_add
            -- a point p left of t with p and l p close to t
            obtain ⟨δ, hδ, hδP⟩ := Metric.continuousWithinAt_iff.1 (hl.2.1 t ⟨hat.le, le_rfl⟩) ρ hρ
            set p := t - min δ (min ρ (t - a)) / 2 with hp
            have hm0 : 0 < min δ (min ρ (t - a)) := lt_min hδ (lt_min hρ (by linarith))
            have hm1 : min δ (min ρ (t - a)) ≤ δ := min_le_left _ _
            have hm2 : min δ (min ρ (t - a)) ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
            have hm3 : min δ (min ρ (t - a)) ≤ t - a := (min_le_right _ _).trans (min_le_right _ _)
            have hpI : p ∈ Icc a t := ⟨by linarith, by linarith⟩
            have hpt : p < t := by linarith
            have hlp : t - ρ < l p := by
              have := hδP hpI (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
              rw [hlt, Real.dist_eq, abs_lt] at this; linarith
            have hlpt : l p < t := by
              have := hl.1 hpI ⟨hat.le, le_rfl⟩ hpt; rwa [hlt] at this
            have hpa : a < p := by linarith
            rw [Metric.eventually_nhds_iff]
            refine ⟨min (t - max p (l p)) ρ, lt_min (by simp [hpt, hlpt]) hρ, fun t' ht' => ?_⟩
            rw [Real.dist_eq, abs_lt] at ht'
            have ht'1 : t - (t - max p (l p)) < t' := by linarith [min_le_left (t - max p (l p)) ρ]
            have ht'2 : t' < t + ρ := by linarith [min_le_right (t - max p (l p)) ρ]
            have ht'3 : t - ρ < t' := by linarith [min_le_right (t - max p (l p)) ρ]
            have hpt' : p < t' := by linarith [le_max_left p (l p)]
            have hlpt' : l p < t' := by linarith [le_max_right p (l p)]
            rcases lt_trichotomy t' t with hlt' | heq | hgt
            · -- shrink
              set l' : ℝ → ℝ := fun u => if u ≤ p then l u else l p + (u - p) / (t' - p) * (t' - l p) with hl'
              have hq : 0 < t' - p := by linarith
              have hseg : ∀ u, p ≤ u → u ≤ t' → l' u = l p + (u - p) / (t' - p) * (t' - l p) := by
                intro u h1 h2
                rcases eq_or_lt_of_le h1 with h | h
                · subst h; simp [hl']
                · simp [hl', not_le.2 h]
              have hθ : ∀ u, p ≤ u → u ≤ t' → 0 ≤ (u - p) / (t' - p) ∧ (u - p) / (t' - p) ≤ 1 := by
                intro u h1 h2
                exact ⟨div_nonneg (by linarith) hq.le, (div_le_one hq).2 (by linarith)⟩
              have hseg2 : ∀ u, p ≤ u → u ≤ t' → l p ≤ l' u ∧ l' u ≤ t' := by
                intro u h1 h2
                rw [hseg u h1 h2]
                obtain ⟨h3, h4⟩ := hθ u h1 h2
                constructor <;> nlinarith
              have htc : IsTimeChange a t' l' := by
                refine mk_tc a t' l' (by linarith) ?_ ?_ ?_ ?_
                · intro u hu v hv huv
                  by_cases hv' : v ≤ p
                  · have hu' : u ≤ p := by linarith
                    simp only [hl', if_pos hu', if_pos hv']
                    exact hl.1 ⟨hu.1, by linarith⟩ ⟨hv.1, by linarith⟩ huv
                  · push Not at hv'
                    rw [hseg v hv'.le hv.2]
                    by_cases hu' : u ≤ p
                    · simp only [hl', if_pos hu']
                      have h1 : l u ≤ l p := hl.1.monotoneOn ⟨hu.1, by linarith⟩ hpI hu'
                      have : 0 < (v - p) / (t' - p) * (t' - l p) :=
                        mul_pos (div_pos (by linarith) hq) (by linarith)
                      linarith
                    · push Not at hu'
                      rw [hseg u hu'.le hu.2]
                      have : (u - p) / (t' - p) < (v - p) / (t' - p) := div_lt_div_of_pos_right (by linarith) hq
                      nlinarith
                · have h1 : ContinuousOn l' (Icc a p) :=
                    (hl.2.1.mono (Icc_subset_Icc_right hpt.le)).congr fun u hu => by simp [hl', hu.2]
                  have h2 : ContinuousOn l' (Icc p t') := by
                    refine ContinuousOn.congr (f := fun u => l p + (u - p) / (t' - p) * (t' - l p)) ?_ ?_
                    · fun_prop
                    · intro u hu; exact hseg u hu.1 hu.2
                  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
                  rwa [Icc_union_Icc_eq_Icc hpa.le hpt'.le] at this
                · simp only [hl', if_pos hpa.le]; exact tc_left a t l hat.le hl
                · rw [hseg t' hpt'.le le_rfl]; field_simp; ring
              refine lt_of_le_of_lt (iInf₂_le l' htc) (lt_of_le_of_lt ?_ hKe)
              refine max_le ?_ ?_
              · refine iSup₂_le fun u hu => ?_
                by_cases hu' : u ≤ p
                · simp only [hl', if_pos hu', id]; exact (hA u ⟨hu.1, by linarith⟩).trans hKe'
                · push Not at hu'
                  rw [hseg u hu'.le hu.2, id]
                  refine le_trans ?_ ((hA p hpI).trans hKe')
                  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
                  apply ENNReal.ofReal_le_ofReal
                  obtain ⟨h3, h4⟩ := hθ u hu'.le hu.2
                  have : l p + (u - p) / (t' - p) * (t' - l p) - u = (1 - (u - p) / (t' - p)) * (l p - p) := by
                    field_simp; ring
                  rw [this, abs_mul, abs_of_nonneg (by linarith)]
                  nlinarith [abs_nonneg (l p - p)]
              · refine iSup₂_le fun u hu => ?_
                simp only [Function.comp_apply]
                by_cases hu' : u ≤ p
                · simp only [hl', if_pos hu']; exact (hB u ⟨hu.1, by linarith⟩).trans hKe'
                · push Not at hu'
                  obtain ⟨h3, h4⟩ := hseg2 u hu'.le hu.2
                  refine hcross u (l' u) ?_ ?_
                  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2]
                  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
            · subst heq; exact hc
            · -- extend by the identity
              set l' : ℝ → ℝ := fun u => if u ≤ t then l u else u with hl'
              have htc : IsTimeChange a t' l' := by
                refine mk_tc a t' l' (by linarith) ?_ ?_ ?_ ?_
                · intro u hu v hv huv
                  by_cases hv' : v ≤ t
                  · have hu' : u ≤ t := by linarith
                    simp only [hl', if_pos hu', if_pos hv']
                    exact hl.1 ⟨hu.1, hu'⟩ ⟨hv.1, hv'⟩ huv
                  · push Not at hv'
                    simp only [hl', if_neg (not_le.2 hv')]
                    by_cases hu' : u ≤ t
                    · simp only [if_pos hu']; exact lt_of_le_of_lt (hmaps u ⟨hu.1, hu'⟩).2 hv'
                    · simp only [if_neg hu']; exact huv
                · have h1 : ContinuousOn l' (Icc a t) :=
                    hl.2.1.congr fun u hu => by simp [hl', hu.2]
                  have h2 : ContinuousOn l' (Icc t t') := by
                    refine ContinuousOn.congr (f := id) continuousOn_id ?_
                    intro u hu
                    rcases eq_or_lt_of_le hu.1 with h | h
                    · subst h; simp [hl', hlt]
                    · simp [hl', not_le.2 h]
                  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
                  rwa [Icc_union_Icc_eq_Icc hat.le hgt.le] at this
                · simp only [hl', if_pos hat.le]; exact tc_left a t l hat.le hl
                · simp [hl', not_le.2 hgt]
              refine lt_of_le_of_lt (iInf₂_le l' htc) (lt_of_le_of_lt ?_ hKe)
              refine max_le ?_ ?_
              · refine iSup₂_le fun u hu => ?_
                by_cases hu' : u ≤ t
                · simp only [hl', if_pos hu', id]; exact (hA u ⟨hu.1, hu'⟩).trans hKe'
                · simp [hl', hu']
              · refine iSup₂_le fun u hu => ?_
                simp only [Function.comp_apply]
                by_cases hu' : u ≤ t
                · simp only [hl', if_pos hu']; exact (hB u ⟨hu.1, hu'⟩).trans hKe'
                · push Not at hu'
                  simp only [hl', if_neg (not_le.2 hu')]
                  have : dist u t < ρ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2]
                  exact hcross u u this this
          -- discontinuities of a cadlag path are countable
          have disc_count : ∀ (a : ℝ) (x : ℝ → S), IsCadlagOn (Ici a) x →
              {t | a < t ∧ ¬ ContinuousAt x t}.Countable := by
            intro a x hx
            let A : ℕ → Set ℝ := fun n => {t | a < t ∧ ∀ η > 0, ∃ u ∈ Ioo (t - η) t, 1 / ((n:ℝ) + 1) ≤ dist (x u) (x t)}
            have hrc : ∀ t, a < t → ∀ ε > 0, ∃ η > 0, ∀ u, t ≤ u → u < t + η → dist (x u) (x t) < ε := by
              intro t ht ε hε
              have h := (hx t ht.le).1
              rw [show Ici a ∩ Ici t = Ici t by rw [Ici_inter_Ici, max_eq_right ht.le]] at h
              obtain ⟨η, hη, hP⟩ := Metric.continuousWithinAt_iff.1 h ε hε
              exact ⟨η, hη, fun u h1 h2 => hP h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
            have hA : ∀ n, (A n).Countable := by
              intro n
              refine (countable_setOfPred_isolated_right_within (s := A n)).mono ?_
              intro t0 ht0
              refine ⟨ht0, ?_⟩
              obtain ⟨η, hη, hP⟩ := hrc t0 ht0.1 (1 / ((n:ℝ) + 1) / 2) (by positivity)
              rw [← empty_mem_iff_bot, mem_nhdsWithin]
              refine ⟨Ioo (t0 - 1) (t0 + η), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
              rintro t ⟨⟨_, ht2⟩, htA, ht3⟩
              obtain ⟨u, hu, hd⟩ := htA.2 (t - t0) (by simpa using ht3)
              have h1 := hP u (by linarith [hu.1]) (by linarith [hu.2])
              have h2 := hP t (le_of_lt ht3) ht2
              have := dist_triangle (x u) (x t0) (x t)
              rw [dist_comm (x t0) (x t)] at this
              linarith
            refine (countable_iUnion hA).mono ?_
            rintro t ⟨ht, hnc⟩
            by_contra hnot
            simp only [mem_iUnion, not_exists] at hnot
            apply hnc
            rw [Metric.continuousAt_iff]
            intro ε hε
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
            have : ¬ (∀ η > 0, ∃ u ∈ Ioo (t - η) t, 1 / ((n:ℝ) + 1) ≤ dist (x u) (x t)) :=
              fun h => hnot n ⟨ht, h⟩
            push Not at this
            obtain ⟨η, hη, hP⟩ := this
            obtain ⟨η', hη', hP'⟩ := hrc t ht ε hε
            refine ⟨min η η', lt_min hη hη', fun u hu => ?_⟩
            rw [Real.dist_eq, abs_lt] at hu
            rcases lt_or_ge u t with h | h
            · exact (hP u ⟨by linarith [min_le_left η η'], h⟩).trans hn
            · exact hP' u h (by linarith [min_le_right η η'])
          have j1_empty : ∀ (a t : ℝ) (x y : ℝ → S), t < a → j1Dist a t x y = 0 := by
            intro a t x y h
            refine le_antisymm ((iInf₂_le id (hid a t)).trans ?_) (zero_le)
            simp [supDist, Icc_eq_empty (not_le.2 h)]
          have meas : ∀ (a : ℝ) (x y : ℝ → S), IsCadlagOn (Ici a) x → IsCadlagOn (Ici a) y →
              Measurable (fun t => j1Dist a t x y) := by
            intro a x y hx hy
            set C := ({a} : Set ℝ) ∪ {t | a < t ∧ ¬ ContinuousAt x t} ∪ {t | a < t ∧ ¬ ContinuousAt y t}
            have hC : C.Countable := ((countable_singleton a).union (disc_count a x hx)).union (disc_count a y hy)
            refine measurable_of_Iio fun c => ?_
            set U := (fun t => j1Dist a t x y) ⁻¹' Iio c
            have : U = interior U ∪ (U \ interior U) := (union_sdiff_cancel interior_subset).symm
            rw [this]
            refine isOpen_interior.measurableSet.union (hC.mono ?_).measurableSet
            rintro t ⟨htU, htI⟩
            by_contra htC
            apply htI
            rw [mem_interior_iff_mem_nhds]
            rcases lt_trichotomy t a with h | h | h
            · have hc0 : 0 < c := lt_of_le_of_lt (zero_le) htU
              filter_upwards [Iio_mem_nhds h] with t' ht'
              show j1Dist a t' x y < c
              rw [j1_empty a t' x y ht']; exact hc0
            · exact absurd (Or.inl (Or.inl h)) htC
            · have hxc : ContinuousAt x t := by
                by_contra h'; exact htC (Or.inl (Or.inr ⟨h, h'⟩))
              have hyc : ContinuousAt y t := by
                by_contra h'; exact htC (Or.inr ⟨h, h'⟩)
              exact usc a t x y h hxc hyc c htU
          have rev_le : ∀ (a b : ℝ) (x y : ℝ → S),
              j1Dist (-b) (-a) (fun u => x (-u)) (fun u => y (-u)) ≤ j1Dist a b x y := by
            intro a b x y
            refine le_iInf₂ fun l hl => ?_
            let k : ℝ → ℝ := fun u => -(l (-u))
            have hneg : ∀ u ∈ Icc (-b) (-a), -u ∈ Icc a b := by
              intro u hu; constructor <;> linarith [hu.1, hu.2]
            have hk : IsTimeChange (-b) (-a) k := by
              refine ⟨fun u hu v hv huv => ?_, ?_, ?_⟩
              · dsimp [k]; exact neg_lt_neg (hl.1 (hneg v hv) (hneg u hu) (neg_lt_neg huv))
              · exact (hl.2.1.comp continuous_neg.continuousOn hneg).neg
              · apply Subset.antisymm
                · rintro _ ⟨u, hu, rfl⟩
                  have : l (-u) ∈ Icc a b := by rw [← hl.2.2]; exact mem_image_of_mem _ (hneg u hu)
                  dsimp [k]; constructor <;> linarith [this.1, this.2]
                · intro u hu
                  have : -u ∈ l '' Icc a b := by rw [hl.2.2]; exact hneg u hu
                  obtain ⟨v, hv, he⟩ := this
                  refine ⟨-v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
                  simp [k, he]
            refine (iInf₂_le k hk).trans (max_le_max ?_ ?_)
            · refine iSup₂_le fun u hu => ?_
              have := le_iSup₂ (f := fun t _ => edist (l t) (id t)) (-u) (hneg u hu)
              change edist (-l (-u)) u ≤ supDist a b l id
              have he : edist (-l (-u)) u = edist (l (-u)) (-u) := by
                simpa only [neg_neg] using edist_neg_neg (l (-u)) (-u)
              rw [he]
              exact this
            · refine iSup₂_le fun u hu => ?_
              have := le_iSup₂ (f := fun t _ => edist (x t) ((y ∘ l) t)) (-u) (hneg u hu)
              change edist (x (-u)) (y (-k u)) ≤ supDist a b x (y ∘ l)
              simp only [k, neg_neg]
              exact this
          have rev_eq : ∀ (a b : ℝ) (x y : ℝ → S),
              j1Dist (-b) (-a) (fun u => x (-u)) (fun u => y (-u)) = j1Dist a b x y := by
            intro a b x y
            refine le_antisymm (rev_le a b x y) ?_
            simpa using rev_le (-b) (-a) (fun u => x (-u)) (fun u => y (-u))
          have cut_right : ∀ (c b : ℝ) (x : ℝ → S), c < b → ContinuousAt x b →
              ∀ ε > 0, ∃ δ > 0, ∀ (A B : ℝ) (y : ℝ → S), A ≤ c → b ≤ B →
                j1Dist A B y x < ENNReal.ofReal δ → j1Dist A b y x < ENNReal.ofReal ε := by
            intro c b x hcb hx ε hε
            obtain ⟨η, hη, hηP⟩ := Metric.continuousAt_iff.1 hx (ε / 4) (by positivity)
            let d := min (min (η / 4) ((b - c) / 4)) (ε / 4)
            have hd : 0 < d := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
            have hdη : d ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
            have hdc : d ≤ (b - c) / 4 := (min_le_left _ _).trans (min_le_right _ _)
            have hdε : d ≤ ε / 4 := min_le_right _ _
            refine ⟨d, hd, fun A B y hAc hbB hdist => ?_⟩
            obtain ⟨l, hl⟩ := iInf_lt_iff.1 hdist
            obtain ⟨hl, hcost⟩ := iInf_lt_iff.1 hl
            have hA : ∀ u ∈ Icc A B, dist (l u) u < d := by
              intro u hu
              exact edist_lt_ofReal.1 ((le_iSup₂ (f := fun t _ => edist (l t) (id t)) u hu).trans_lt
                ((le_max_left _ _).trans_lt hcost))
            have hB : ∀ u ∈ Icc A B, dist (y u) (x (l u)) < d := by
              intro u hu
              exact edist_lt_ofReal.1 ((le_iSup₂ (f := fun t _ => edist (y t) ((x ∘ l) t)) u hu).trans_lt
                ((le_max_right _ _).trans_lt hcost))
            let p := b - 2 * d
            have hAp : A < p := by dsimp [p]; linarith
            have hpb : p < b := by dsimp [p]; linarith
            have hpI : p ∈ Icc A B := ⟨hAp.le, hpb.le.trans hbB⟩
            have hlp : l p < b := by
              have := hA p hpI
              rw [Real.dist_eq, abs_lt] at this
              dsimp [p] at this ⊢; linarith
            let k : ℝ → ℝ := fun u => if u ≤ p then l u else l p + (u - p) / (b - p) * (b - l p)
            have hkseg : ∀ u, p ≤ u → k u = l p + (u - p) / (b - p) * (b - l p) := by
              intro u hu
              rcases eq_or_lt_of_le hu with h | h
              · subst h; simp [k]
              · simp [k, not_le.2 h]
            have hθ : ∀ u ∈ Icc p b, 0 ≤ (u - p) / (b - p) ∧ (u - p) / (b - p) ≤ 1 := by
              intro u hu
              exact ⟨div_nonneg (sub_nonneg.2 hu.1) (by linarith), (div_le_one (by linarith)).2 (by linarith [hu.2])⟩
            have hkbound : ∀ u ∈ Icc p b, l p ≤ k u ∧ k u ≤ b := by
              intro u hu
              rw [hkseg u hu.1]
              obtain ⟨h1, h2⟩ := hθ u hu
              constructor <;> nlinarith
            have htc : IsTimeChange A b k := by
              refine mk_tc A b k (by linarith) ?_ ?_ ?_ ?_
              · intro u hu v hv huv
                by_cases hvp : v ≤ p
                · have hup : u ≤ p := huv.le.trans hvp
                  simp only [k, if_pos hup, if_pos hvp]
                  exact hl.1 ⟨hu.1, hu.2.trans hbB⟩ ⟨hv.1, hv.2.trans hbB⟩ huv
                · have hpv : p < v := lt_of_not_ge hvp
                  rw [hkseg v hpv.le]
                  by_cases hup : u ≤ p
                  · simp only [k, if_pos hup]
                    have h1 := hl.1.monotoneOn ⟨hu.1, hu.2.trans hbB⟩ hpI hup
                    have h2 : 0 < (v - p) / (b - p) * (b - l p) :=
                      mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
                    linarith
                  · rw [hkseg u (le_of_not_ge hup)]
                    have h1 : (u - p) / (b - p) < (v - p) / (b - p) :=
                      div_lt_div_of_pos_right (by linarith) (by linarith)
                    nlinarith
              · have h1 : ContinuousOn k (Icc A p) :=
                  (hl.2.1.mono (Icc_subset_Icc_right hpI.2)).congr fun u hu => by simp [k, hu.2]
                have h2 : ContinuousOn k (Icc p b) := by
                  refine ContinuousOn.congr (f := fun u => l p + (u - p) / (b - p) * (b - l p)) ?_ ?_
                  · fun_prop
                  · intro u hu; exact hkseg u hu.1
                have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
                rwa [Icc_union_Icc_eq_Icc hAp.le hpb.le] at this
              · simp only [k, if_pos hAp.le]
                exact tc_left A B l (by linarith) hl
              · rw [hkseg b hpb.le, div_self (sub_ne_zero.2 hpb.ne')]; ring
            refine (iInf₂_le k htc).trans_lt ?_
            have h34 : (0 : ℝ) ≤ 3 * ε / 4 := by positivity
            refine lt_of_le_of_lt (max_le ?_ ?_) (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith) : ENNReal.ofReal (3 * ε / 4) < ENNReal.ofReal ε)
            · refine iSup₂_le fun u hu => ?_
              rw [edist_dist]
              apply ENNReal.ofReal_le_ofReal
              change dist (k u) u ≤ 3 * ε / 4
              by_cases hup : u ≤ p
              · simpa only [k, if_pos hup] using (hA u ⟨hu.1, hu.2.trans hbB⟩).le.trans (by linarith : d ≤ 3 * ε / 4)
              · have hpu : p ≤ u := le_of_not_ge hup
                have heq : k u - u = (1 - (u - p) / (b - p)) * (l p - p) := by
                  rw [hkseg u hpu]
                  field_simp [sub_ne_zero.2 hpb.ne']; ring
                rw [Real.dist_eq, heq, abs_mul]
                obtain ⟨h1, h2⟩ := hθ u ⟨hpu, hu.2⟩
                rw [abs_of_nonneg (by linarith)]
                have h3 := hA p hpI
                rw [Real.dist_eq] at h3
                nlinarith [abs_nonneg (l p - p)]
            · refine iSup₂_le fun u hu => ?_
              rw [edist_dist]
              apply ENNReal.ofReal_le_ofReal
              change dist (y u) (x (k u)) ≤ 3 * ε / 4
              by_cases hup : u ≤ p
              · simpa only [k, if_pos hup] using (hB u ⟨hu.1, hu.2.trans hbB⟩).le.trans (by linarith : d ≤ 3 * ε / 4)
              · have hpu : p ≤ u := le_of_not_ge hup
                have h1 := hA u ⟨hu.1, hu.2.trans hbB⟩
                have h2 := hA p hpI
                rw [Real.dist_eq, abs_lt] at h1 h2
                have h3 := hkbound u ⟨hpu, hu.2⟩
                have h4 : dist (l u) b < η := by
                  rw [Real.dist_eq, abs_lt]; dsimp [p] at hpu; constructor <;> linarith [hu.2]
                have h5 : dist (k u) b < η := by
                  rw [Real.dist_eq, abs_lt]; dsimp [p] at h2; constructor <;> linarith
                have h6 := hηP h4
                have h7 := hηP h5
                have h8 := hB u ⟨hu.1, hu.2.trans hbB⟩
                have h9 := dist_triangle4 (y u) (x (l u)) (x b) (x (k u))
                rw [dist_comm (x b) (x (k u))] at h9
                linarith
          have zero_iff : ∀ (L : Filter ι) (f : ι → ENNReal),
              Tendsto f L (𝓝 0) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, f i < ENNReal.ofReal ε := by
            intro L f
            constructor
            · intro h ε hε; exact h.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))
            · intro h
              refine ENNReal.nhds_zero_basis.tendsto_right_iff.2 fun ε hε => ?_
              obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
              have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
              filter_upwards [h r hr'] with i hi
              exact hi.trans (by simpa using hrε)
          have singleton_bound : ∀ (a : ℝ) (x y : ℝ → S), j1Dist a a y x ≤ edist (y a) (x a) := by
            intro a x y
            refine (iInf₂_le id (hid a a)).trans ?_
            simp [supDist]
          have restrict_cont : ∀ (a b : ℝ) (x : ℝ → S), a ≤ b → ContinuousAt x a → ContinuousAt x b →
              ∀ ε > 0, ∃ δ > 0, ∀ (A B : ℝ) (y : ℝ → S), A ≤ a → b ≤ B →
                j1Dist A B y x < ENNReal.ofReal δ → j1Dist a b y x < ENNReal.ofReal ε := by
            intro a b x hab hxa hxb ε hε
            rcases hab.eq_or_lt with he | hab
            · subst b
              obtain ⟨η, hη, hP⟩ := Metric.continuousAt_iff.1 hxa (ε / 2) (by positivity)
              refine ⟨min η (ε / 2), lt_min hη (by positivity), fun A B y hAa haB hdist => ?_⟩
              obtain ⟨l, hl⟩ := iInf_lt_iff.1 hdist
              obtain ⟨hl, hc⟩ := iInf_lt_iff.1 hl
              have h1 : dist (l a) a < min η (ε / 2) := edist_lt_ofReal.1
                ((le_iSup₂ (f := fun u _ => edist (l u) (id u)) a ⟨hAa, haB⟩).trans_lt ((le_max_left _ _).trans_lt hc))
              have h2 : dist (y a) (x (l a)) < min η (ε / 2) := edist_lt_ofReal.1
                ((le_iSup₂ (f := fun u _ => edist (y u) ((x ∘ l) u)) a ⟨hAa, haB⟩).trans_lt ((le_max_right _ _).trans_lt hc))
              have h3 := hP (h1.trans_le (min_le_left _ _))
              refine (singleton_bound a x y).trans_lt (edist_lt_ofReal.2 ?_)
              have := dist_triangle (y a) (x (l a)) (x a)
              linarith [min_le_right η (ε / 2)]
            · have hxn : ContinuousAt (fun u => x (-u)) (-a) := by
                exact (show ContinuousAt x (- -a) by simpa only [neg_neg] using hxa).comp continuous_neg.continuousAt
              obtain ⟨d1, hd1, h1⟩ := cut_right (-b) (-a) (fun u => x (-u)) (neg_lt_neg hab) hxn ε hε
              obtain ⟨d2, hd2, h2⟩ := cut_right a b x hab hxb d1 hd1
              refine ⟨d2, hd2, fun A B y hAa hbB hdist => ?_⟩
              have h3 := h2 A B y hAa hbB hdist
              have h3' : j1Dist (-b) (-A) (fun u => y (-u)) (fun u => x (-u)) < ENNReal.ofReal d1 := by
                rw [rev_eq A b y x]
                exact h3
              have h4 := h1 (-b) (-A) (fun u => y (-u)) le_rfl (neg_le_neg hAa) h3'
              rw [rev_eq a b y x] at h4
              exact h4
          have restrict_half : ∀ (a₀ a b : ℝ) (x : ℝ → S), a₀ ≤ a → a ≤ b →
              (a₀ = a ∨ ContinuousAt x a) → (a₀ = b ∨ ContinuousAt x b) →
              ∀ ε > 0, ∃ δ > 0, ∀ (B : ℝ) (y : ℝ → S), b ≤ B →
                j1Dist a₀ B y x < ENNReal.ofReal δ → j1Dist a b y x < ENNReal.ofReal ε := by
            intro a₀ a b x h0 hab ha hb ε hε
            rcases eq_or_lt_of_le h0 with he | h0
            · subst a
              rcases hab.eq_or_lt with he | hab
              · subst b
                refine ⟨ε, hε, fun B y hB hdist => ?_⟩
                obtain ⟨l, hl⟩ := iInf_lt_iff.1 hdist
                obtain ⟨hl, hc⟩ := iInf_lt_iff.1 hl
                refine (singleton_bound a₀ x y).trans_lt ?_
                have h1 := (le_iSup₂ (f := fun u _ => edist (y u) ((x ∘ l) u)) a₀ ⟨le_rfl, hB⟩).trans_lt ((le_max_right _ _).trans_lt hc)
                simpa [tc_left a₀ B l hB hl] using h1
              · have hxb : ContinuousAt x b := hb.resolve_left hab.ne
                obtain ⟨δ, hδ, hP⟩ := cut_right a₀ b x hab hxb ε hε
                exact ⟨δ, hδ, fun B y hB hdist => hP a₀ B y le_rfl hB hdist⟩
            · have hxa := ha.resolve_left h0.ne
              have hxb := hb.resolve_left (ne_of_lt (h0.trans_le hab))
              obtain ⟨δ, hδ, hP⟩ := restrict_cont a b x hab hxa hxb ε hε
              exact ⟨δ, hδ, fun B y hB hdist => hP a₀ B y h0.le hB hdist⟩
          have cad_mono : ∀ (T U : Set ℝ) (x : ℝ → S), U ⊆ T → IsCadlagOn T x → IsCadlagOn U x := by
            intro T U x hUT hx t ht
            obtain ⟨hc, l, hl⟩ := hx t (hUT ht)
            exact ⟨hc.mono (inter_subset_inter_left _ hUT), l, hl.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ hUT))⟩
          have half_cont : ∀ (a t : ℝ) (x : ℝ → S), t ∈ Ici a →
              (ContinuousWithinAt x (Ici a) t ∨ IsEndpoint (Ici a) t) → a = t ∨ ContinuousAt x t := by
            intro a t x ht h
            rcases eq_or_lt_of_le (show a ≤ t from ht) with he | hlt
            · exact Or.inl he
            · right
              rcases h with h | h
              · exact h.continuousAt (Ici_mem_nhds hlt)
              · rcases h with h | h
                · exact (not_le_of_gt hlt (h.2 (show a ∈ Ici a from le_refl a))).elim
                · exact (not_le_of_gt (lt_add_one t) (h.2 (show t + 1 ∈ Ici a from (show a ≤ t from ht).trans (le_add_of_nonneg_right zero_le_one)))).elim
          have full_cont : ∀ (t : ℝ) (x : ℝ → S),
              (ContinuousWithinAt x univ t ∨ IsEndpoint univ t) → ContinuousAt x t := by
            intro t x h
            rcases h with h | h
            · exact h.continuousAt Filter.univ_mem
            · rcases h with h | h
              · exact (not_le_of_gt (sub_one_lt t) (h.2 (mem_univ (t-1)))).elim
              · exact (not_le_of_gt (lt_add_one t) (h.2 (mem_univ (t+1)))).elim
          have forward22 : ∀ (a₀ : ℝ) (L : Filter ι) (xs : ι → ℝ → S) (x : ℝ → S),
              (∀ i, IsCadlagOn (Ici a₀) (xs i)) → IsCadlagOn (Ici a₀) x →
              Tendsto (fun i => metric22 a₀ (xs i) x) L (𝓝 0) → J1Net (Ici a₀) L xs x := by
            intro a₀ L xs x hxs hx hlim
            refine ⟨hxs, hx, fun a b hab hsub ha hb => ?_⟩
            have h0 : a₀ ≤ a := hsub ⟨le_rfl, hab⟩
            have h0b : a₀ ≤ b := h0.trans hab
            rw [zero_iff]
            intro ε hε
            obtain ⟨δ, hδ, hP⟩ := restrict_half a₀ a b x h0 hab
              (half_cont a₀ a x h0 ha) (half_cont a₀ b x h0b hb) ε hε
            let c := ENNReal.ofReal (Real.exp (-(b + 1 - a₀))) * min 1 (ENNReal.ofReal δ)
            have hc : 0 < c := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
              (lt_min one_pos (ENNReal.ofReal_pos.2 hδ)).ne'
            filter_upwards [hlim.eventually (Iio_mem_nhds hc)] with i hi
            by_contra hnot
            have hlower : ∀ t, b ≤ t → ENNReal.ofReal δ ≤ j1Dist a₀ t (xs i) x := by
              intro t ht
              exact le_of_not_gt (fun h => hnot (hP t (xs i) ht h))
            have hle : c * volume (Icc b (b+1)) ≤ metric22 a₀ (xs i) x := by
              unfold metric22
              rw [← setLIntegral_const]
              refine le_trans ?_ (lintegral_mono_set (show Icc b (b+1) ⊆ Ici a₀ from fun t ht => h0b.trans ht.1))
              refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun t ht => ?_)
              dsimp [c]
              gcongr
              · exact ht.2
              · exact hlower t ht.1
            have hv : volume (Icc b (b+1)) = 1 := by rw [Real.volume_Icc]; simp
            rw [hv, mul_one] at hle
            exact (not_lt_of_ge hle) hi
          have forward23 : ∀ (L : Filter ι) (xs : ι → ℝ → S) (x : ℝ → S),
              (∀ i, IsCadlagOn univ (xs i)) → IsCadlagOn univ x →
              Tendsto (fun i => metric23 (xs i) x) L (𝓝 0) → J1Net univ L xs x := by
            intro L xs x hxs hx hlim
            refine ⟨hxs, hx, fun a b hab hsub ha hb => ?_⟩
            rw [zero_iff]
            intro ε hε
            obtain ⟨δ, hδ, hP⟩ := restrict_cont a b x hab (full_cont a x ha) (full_cont b x hb) ε hε
            let m := min a 0
            let M := max b 0
            let c := ENNReal.ofReal (Real.exp (m - 1 - (M + 1))) * min 1 (ENNReal.ofReal δ)
            have hc : 0 < c := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
              (lt_min one_pos (ENNReal.ofReal_pos.2 hδ)).ne'
            filter_upwards [hlim.eventually (Iio_mem_nhds hc)] with i hi
            by_contra hnot
            have hlower : ∀ A B, A ≤ a → b ≤ B → ENNReal.ofReal δ ≤ j1Dist A B (xs i) x := by
              intro A B hA hB
              exact le_of_not_gt (fun h => hnot (hP A B (xs i) hA hB h))
            have hle : c * volume (Icc M (M+1)) * volume (Icc (m-1) m) ≤ metric23 (xs i) x := by
              unfold metric23
              rw [← setLIntegral_const]
              refine le_trans ?_ (lintegral_mono_set (show Icc (m-1) m ⊆ Iic 0 from fun t ht => ht.2.trans (min_le_right _ _)))
              refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun A hA => ?_)
              rw [← setLIntegral_const]
              refine le_trans ?_ (lintegral_mono_set (show Icc M (M+1) ⊆ Ici 0 from fun t ht => (le_max_right _ _).trans ht.1))
              refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun B hB => ?_)
              dsimp [c]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hA.1, hB.2]))) ?_
              exact min_le_min_left _ (hlower A B (hA.2.trans (min_le_left _ _)) ((le_max_left _ _).trans hB.1))
            have hv : volume (Icc M (M+1)) = 1 := by rw [Real.volume_Icc]; simp
            have hw : volume (Icc (m-1) m) = 1 := by rw [Real.volume_Icc]; simp
            rw [hv, hw, mul_one, mul_one] at hle
            exact (not_lt_of_ge hle) hi
          have disc_all : ∀ (x : ℝ → S), IsCadlagOn univ x → {t | ¬ ContinuousAt x t}.Countable := by
            intro x hx
            have hc : ∀ n : ℤ, {t | (n : ℝ) < t ∧ ¬ ContinuousAt x t}.Countable :=
              fun n => disc_count n x (cad_mono univ (Ici (n : ℝ)) x (subset_univ _) hx)
            refine (countable_iUnion hc).mono ?_
            intro t ht
            obtain ⟨n, hn⟩ := exists_int_lt t
            exact mem_iUnion.2 ⟨n, hn, ht⟩
          have weight_fin : ∀ s : ℝ, (∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s-t))) < ⊤ := by
            intro s
            have h1 : IntegrableOn (fun t : ℝ => Real.exp s * Real.exp (-t)) (Ici 0) := by
              rw [integrableOn_Ici_iff_integrableOn_Ioi]
              simpa only [IntegrableOn, neg_mul, one_mul] using (exp_neg_integrableOn_Ioi 0 (b := 1) one_pos).const_mul (Real.exp s)
            have h2 : IntegrableOn (fun t : ℝ => Real.exp (s-t)) (Ici 0) := by
              refine h1.congr_fun (fun t _ => ?_) measurableSet_Ici
              simp only [← Real.exp_add]; congr 1 <;> ring
            exact h2.lintegral_lt_top
          have usc_left : ∀ (s t : ℝ) (x y : ℝ → S), s < t → ContinuousAt x s → ContinuousAt y s →
              UpperSemicontinuousAt (fun u => j1Dist u t x y) s := by
            intro s t x y hst hx hy
            have hx' : ContinuousAt (fun u => x (-u)) (-s) := by exact (show ContinuousAt x (- -s) by simpa only [neg_neg] using hx).comp continuous_neg.continuousAt
            have hy' : ContinuousAt (fun u => y (-u)) (-s) := by exact (show ContinuousAt y (- -s) by simpa only [neg_neg] using hy).comp continuous_neg.continuousAt
            intro c hc
            have h := usc (-t) (-s) (fun u => x (-u)) (fun u => y (-u)) (neg_lt_neg hst) hx' hy' c (by rwa [rev_eq])
            have h' := continuous_neg.continuousAt.tendsto.eventually h
            simpa only [rev_eq, neg_neg] using h'
          have usc_seq : ∀ (f : ℝ → ENNReal) (s : ℝ),
              (∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 s) → limsup (fun n => f (u n)) atTop ≤ f s) →
              UpperSemicontinuousAt f s := by
            intro f s h
            have ht : Tendsto (fun v => max (f v) (f s)) (𝓝 s) (𝓝 (f s)) := by
              rw [tendsto_iff_seq_tendsto]
              intro u hu
              have hh := h u hu
              refine tendsto_order.2 ⟨fun c hc => Filter.Eventually.of_forall (fun n => hc.trans_le (le_max_right _ _)), fun c hc => ?_⟩
              filter_upwards [eventually_lt_of_limsup_lt (hh.trans_lt hc)] with n hn
              exact max_lt hn hc
            intro c hc
            filter_upwards [ht.eventually (Iio_mem_nhds hc)] with v hv
            exact (le_max_left _ _).trans_lt hv
          have outer_usc : ∀ (x y : ℝ → S), IsCadlagOn univ x → IsCadlagOn univ y →
              ∀ s : ℝ, s < 0 → ContinuousAt x s → ContinuousAt y s →
              UpperSemicontinuousAt (fun u => ∫⁻ t in Ici (0:ℝ),
                ENNReal.ofReal (Real.exp (u-t)) * min 1 (j1Dist u t x y)) s := by
            intro x y hx hy s hs hxs hys
            apply usc_seq
            intro u hu
            let v : ℕ → ℝ := fun n => min (u n) (s+1)
            have hv : Tendsto v atTop (𝓝 s) := by
              have := hu.min (tendsto_const_nhds (x := s+1))
              simpa [v, min_eq_left (le_add_of_nonneg_right zero_le_one)] using this
            have heq : ∀ᶠ n in atTop, v n = u n := by
              filter_upwards [hu.eventually (Iio_mem_nhds (lt_add_one s))] with n hn
              exact min_eq_left hn.le
            let F : ℕ → ℝ → ENNReal := fun n t => ENNReal.ofReal (Real.exp (v n-t)) * min 1 (j1Dist (v n) t x y)
            let G : ℝ → ENNReal := fun t => ENNReal.ofReal (Real.exp (s+1-t))
            have hFm : ∀ n, Measurable (F n) := by
              intro n
              exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.sub measurable_id))).mul
                (measurable_const.min (meas (v n) x y (cad_mono univ _ x (subset_univ _) hx) (cad_mono univ _ y (subset_univ _) hy)))
            have hbound : ∀ n, F n ≤ᵐ[volume.restrict (Ici (0:ℝ))] G := by
              intro n
              exact Filter.Eventually.of_forall fun t =>
                (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (sub_le_sub_right (min_le_right _ _) t))) (min_le_left _ _)).trans (mul_one _).le
            have hlim := limsup_lintegral_le G hFm hbound (weight_fin (s+1)).ne
            have hpoint : ∀ t ∈ Ici (0:ℝ), limsup (fun n => F n t) atTop ≤ ENNReal.ofReal (Real.exp (s-t)) * min 1 (j1Dist s t x y) := by
              intro t ht
              have hweight : Tendsto (fun n => ENNReal.ofReal (Real.exp (v n-t))) atTop (𝓝 (ENNReal.ofReal (Real.exp (s-t)))) :=
                ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp (hv.sub_const t))
              have hj : limsup (fun n => j1Dist (v n) t x y) atTop ≤ j1Dist s t x y :=
                (hv.limsup_comp_le_limsup).trans (usc_left s t x y (hs.trans_le (show 0 ≤ t from ht)) hxs hys).limsup_le
              have hmin : limsup (fun n => min 1 (j1Dist (v n) t x y)) atTop ≤ min 1 (j1Dist s t x y) := by
                refine le_min ?_ ((limsup_le_limsup (Filter.Eventually.of_forall fun n => min_le_right _ _)).trans hj)
                exact limsup_le_of_le (h := Filter.Eventually.of_forall fun n => min_le_left _ _)
              have hmul := ENNReal.limsup_mul_le' (u := fun n => ENNReal.ofReal (Real.exp (v n-t)))
                (v := fun n => min 1 (j1Dist (v n) t x y))
                (Or.inr (ne_top_of_le_ne_top (by simp : (1 : ENNReal) ≠ ⊤) (hmin.trans (min_le_left _ _)) ))
                (Or.inl (by rw [hweight.limsup_eq]; exact ENNReal.ofReal_ne_top))
              exact hmul.trans (by rw [hweight.limsup_eq]; exact mul_le_mul' (le_refl _) hmin)
            have hle := hlim.trans (setLIntegral_mono_ae' measurableSet_Ici (Filter.Eventually.of_forall hpoint))
            have heq' : (fun n => ∫⁻ t in Ici (0:ℝ), F n t) =ᶠ[atTop]
                (fun n => ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (u n-t)) * min 1 (j1Dist (u n) t x y)) := by
              filter_upwards [heq] with n hn
              simp only [F, hn]
            rwa [limsup_congr heq'] at hle
          have meas_outer : ∀ (x y : ℝ → S), IsCadlagOn univ x → IsCadlagOn univ y →
              AEMeasurable (fun s => ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s-t)) * min 1 (j1Dist s t x y))
                (volume.restrict (Iic (0:ℝ))) := by
            intro x y hx hy
            let f : ℝ → ENNReal := fun s => ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s-t)) * min 1 (j1Dist s t x y)
            let g : ℝ → ENNReal := fun s => if s < 0 then f s else 0
            let C : Set ℝ := {0} ∪ {s | ¬ ContinuousAt x s} ∪ {s | ¬ ContinuousAt y s}
            have hC : C.Countable := ((countable_singleton 0).union (disc_all x hx)).union (disc_all y hy)
            have hgm : Measurable g := by
              refine measurable_of_Iio fun c => ?_
              let U := g ⁻¹' Iio c
              have heq : U = interior U ∪ (U \ interior U) := (union_sdiff_cancel interior_subset).symm
              change MeasurableSet U
              rw [heq]
              refine isOpen_interior.measurableSet.union (hC.mono ?_).measurableSet
              rintro s ⟨hsU, hsI⟩
              by_contra hsC
              apply hsI
              rw [mem_interior_iff_mem_nhds]
              have hs0 : s ≠ 0 := fun h => hsC (Or.inl (Or.inl h))
              rcases lt_or_gt_of_ne hs0 with hs | hs
              · have hxc : ContinuousAt x s := by by_contra h; exact hsC (Or.inl (Or.inr h))
                have hyc : ContinuousAt y s := by by_contra h; exact hsC (Or.inr h)
                have hc : f s < c := by simpa [U, g, hs] using hsU
                filter_upwards [Iio_mem_nhds hs, outer_usc x y hx hy s hs hxc hyc c hc] with s' hs' hlt
                have hs'0 : s' < 0 := hs'
                simpa [U, g, f, hs'0] using hlt
              · have hc : (0 : ENNReal) < c := by simpa [U, g, not_lt.2 hs.le] using hsU
                filter_upwards [Ioi_mem_nhds hs] with s' hs'
                simpa [U, g, not_lt.2 (show 0 < s' from hs').le] using hc
            refine hgm.aemeasurable.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Iic, (countable_singleton (0:ℝ)).ae_notMem (volume.restrict (Iic (0:ℝ)))] with s hs hs0
            have hs' : s < 0 := lt_of_le_of_ne hs (by simpa using hs0)
            simp [g, hs', f]
          -- finiteness
          have fin22 : ∀ (a : ℝ) (x y : ℝ → S), metric22 a x y < ⊤ := by
            intro a x y
            have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t - a))) (Ici a) := by
              have h1 := (exp_neg_integrableOn_Ioi a (b := 1) one_pos).const_mul (Real.exp a)
              rw [integrableOn_Ici_iff_integrableOn_Ioi]
              refine IntegrableOn.congr_fun h1 (fun t _ => ?_) measurableSet_Ioi
              rw [← Real.exp_add]; ring_nf
            refine lt_of_le_of_lt ?_ hint.lintegral_lt_top
            refine lintegral_mono fun t => ?_
            exact le_trans (by gcongr; exact min_le_left _ _) (mul_one _).le
          have fin23 : ∀ (x y : ℝ → S), metric23 x y < ⊤ := by
            intro x y
            have hint : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ici 0) := by
              have h1 := (exp_neg_integrableOn_Ioi 0 (b := 1) one_pos)
              rw [integrableOn_Ici_iff_integrableOn_Ioi]
              simpa using h1
            have hC := hint.lintegral_lt_top
            set C := ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-t)) with hCdef
            have hint2 : IntegrableOn Real.exp (Iic 0) := integrableOn_exp_Iic 0
            have hD := hint2.lintegral_lt_top
            calc metric23 x y ≤ ∫⁻ s in Iic (0:ℝ), ENNReal.ofReal (Real.exp s) * C := by
                  refine lintegral_mono fun s => ?_
                  rw [hCdef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  refine lintegral_mono fun t => ?_
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_add_neg]
                  exact le_trans (by gcongr; exact min_le_left _ _) (mul_one _).le
              _ = (∫⁻ s in Iic (0:ℝ), ENNReal.ofReal (Real.exp s)) * C := lintegral_mul_const' _ _ hC.ne
              _ < ⊤ := ENNReal.mul_lt_top hD hC
          have weight22_fin : ∀ a : ℝ, (∫⁻ t in Ici a, ENNReal.ofReal (Real.exp (-(t-a)))) < ⊤ := by
            intro a
            have h1 : IntegrableOn (fun t : ℝ => Real.exp a * Real.exp (-t)) (Ici a) := by
              rw [integrableOn_Ici_iff_integrableOn_Ioi]
              simpa only [IntegrableOn, neg_mul, one_mul] using (exp_neg_integrableOn_Ioi a (b := 1) one_pos).const_mul (Real.exp a)
            have h2 : IntegrableOn (fun t : ℝ => Real.exp (-(t-a))) (Ici a) := by
              refine h1.congr_fun (fun t _ => ?_) measurableSet_Ici
              simp only [← Real.exp_add]; congr 1 <;> ring
            exact h2.lintegral_lt_top
          have weight23_fin : (∫⁻ s in Iic (0:ℝ), ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s-t))) < ⊤ := by
            have hC := weight22_fin 0
            have hD := (integrableOn_exp_Iic 0).lintegral_lt_top
            calc (∫⁻ s in Iic (0:ℝ), ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s-t)))
                = (∫⁻ s in Iic (0:ℝ), ENNReal.ofReal (Real.exp s)) * (∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-t))) := by
                  simp_rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
                  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  exact lintegral_mul_const' _ _ (by simpa using hC.ne)
              _ < ⊤ := ENNReal.mul_lt_top hD (by simpa using hC)
          have integral22_lim : ∀ (L : Filter (ℝ → S)) [L.IsCountablyGenerated]
              (a : ℝ) (ys : (ℝ → S) → ℝ → S) (x : ℝ → S), IsCadlagOn (Ici a) x →
              (∀ᶠ i in L, IsCadlagOn (Ici a) (ys i)) →
              (∀ᵐ t ∂(volume.restrict (Ici a)), Tendsto (fun i => j1Dist a t (ys i) x) L (𝓝 0)) →
              Tendsto (fun i => metric22 a (ys i) x) L (𝓝 0) := by
            intro L hL a ys x hx hys hlim
            have hmeas : ∀ᶠ i in L, Measurable (fun t => ENNReal.ofReal (Real.exp (-(t-a))) * min 1 (j1Dist a t (ys i) x)) := by
              filter_upwards [hys] with i hi
              exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_id.sub_const a).neg))).mul
                (measurable_const.min (meas a (ys i) x hi hx))
            have h := tendsto_lintegral_filter_of_dominated_convergence
              (μ := volume.restrict (Ici a)) (f := fun _ => (0 : ENNReal))
              (fun t => ENNReal.ofReal (Real.exp (-(t-a)))) hmeas
              (Filter.Eventually.of_forall fun i => Filter.Eventually.of_forall fun t =>
                (mul_le_mul' (le_refl _) (min_le_left _ _)).trans (mul_one _).le)
              (weight22_fin a).ne ?_
            · simpa only [lintegral_zero, metric22] using h
            · filter_upwards [hlim] with t ht
              have hmin := (tendsto_const_nhds (x := (1 : ENNReal))).min ht
              simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (-(t-a)))) hmin (Or.inr ENNReal.ofReal_ne_top)
          have integral23_lim : ∀ (L : Filter (ℝ → S)) [L.IsCountablyGenerated]
              (ys : (ℝ → S) → ℝ → S) (x : ℝ → S), IsCadlagOn univ x →
              (∀ᶠ i in L, IsCadlagOn univ (ys i)) →
              (∀ s t : ℝ, s < 0 → 0 ≤ t → ContinuousAt x s → ContinuousAt x t →
                Tendsto (fun i => j1Dist s t (ys i) x) L (𝓝 0)) →
              Tendsto (fun i => metric23 (ys i) x) L (𝓝 0) := by
            intro L hL ys x hx hys hlim
            have hcont : ∀ᵐ t ∂volume, ContinuousAt x t := by
              simpa only [mem_setOf_eq, not_not] using (disc_all x hx).ae_notMem volume
            have hmeas : ∀ᶠ i in L, AEMeasurable (fun s => ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s-t)) * min 1 (j1Dist s t (ys i) x)) (volume.restrict (Iic (0:ℝ))) := by
              filter_upwards [hys] with i hi
              exact meas_outer (ys i) x hi hx
            have h := tendsto_lintegral_filter_of_dominated_convergence'
              (μ := volume.restrict (Iic (0:ℝ))) (f := fun _ => (0 : ENNReal))
              (fun s => ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s-t))) hmeas
              (Filter.Eventually.of_forall fun i => Filter.Eventually.of_forall fun s => lintegral_mono fun t =>
                (mul_le_mul' (le_refl _) (min_le_left _ _)).trans (mul_one _).le)
              weight23_fin.ne ?_
            · simpa only [lintegral_zero, metric23] using h
            · filter_upwards [ae_restrict_mem measurableSet_Iic, hcont.filter_mono (ae_mono Measure.restrict_le_self),
                (volume.ae_ne (0:ℝ)).filter_mono (ae_mono Measure.restrict_le_self)] with s hs hcs hs0
              have hs' : s < 0 := lt_of_le_of_ne hs hs0
              have hms : ∀ᶠ i in L, Measurable (fun t => ENNReal.ofReal (Real.exp (s-t)) * min 1 (j1Dist s t (ys i) x)) := by
                filter_upwards [hys] with i hi
                exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.sub measurable_id))).mul
                  (measurable_const.min (meas s (ys i) x (cad_mono univ _ _ (subset_univ _) hi) (cad_mono univ _ _ (subset_univ _) hx)))
              have h' := tendsto_lintegral_filter_of_dominated_convergence
                (μ := volume.restrict (Ici (0:ℝ))) (f := fun _ => (0 : ENNReal))
                (fun t => ENNReal.ofReal (Real.exp (s-t))) hms
                (Filter.Eventually.of_forall fun i => Filter.Eventually.of_forall fun t =>
                  (mul_le_mul' (le_refl _) (min_le_left _ _)).trans (mul_one _).le)
                (weight_fin s).ne ?_
              · simpa only [lintegral_zero] using h'
              · filter_upwards [ae_restrict_mem measurableSet_Ici, hcont.filter_mono (ae_mono Measure.restrict_le_self)] with t ht hct
                have hj := hlim s t hs' ht hcs hct
                have hmin := (tendsto_const_nhds (x := (1 : ENNReal))).min hj
                simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (s-t))) hmin (Or.inr ENNReal.ofReal_ne_top)
          have zero_path : ∀ (L : Filter (ℝ → S)) (f : (ℝ → S) → ENNReal),
              Tendsto f L (𝓝 0) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, f i < ENNReal.ofReal ε := by
            intro L f
            constructor
            · intro h ε hε; exact h.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))
            · intro h
              refine ENNReal.nhds_zero_basis.tendsto_right_iff.2 fun ε hε => ?_
              obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
              have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
              filter_upwards [h r hr'] with i hi
              exact hi.trans (by simpa using hrε)
          have backward22 : ∀ (a : ℝ) (L : Filter ι) (xs : ι → ℝ → S) (x : ℝ → S),
              (∀ i, IsCadlagOn (Ici a) (xs i)) → IsCadlagOn (Ici a) x →
              J1Net (Ici a) L xs x → Tendsto (fun i => metric22 a (xs i) x) L (𝓝 0) := by
            intro a L xs x hxs hx hnet
            have hc := disc_count a x hx
            have hex : ∀ n : ℕ, ∃ b : ℝ, max a n < b ∧ ContinuousAt x b := by
              intro n
              obtain ⟨b, hbI, hbC⟩ := (hc.dense_compl ℝ).inter_open_nonempty (Ioo (max a n) (max a n + 1))
                isOpen_Ioo (nonempty_Ioo.2 (lt_add_one (max a n)))
              refine ⟨b, hbI.1, ?_⟩
              by_contra h
              exact hbC ⟨(le_max_left _ _).trans_lt hbI.1, h⟩
            choose B hB hBc using hex
            let F : Filter (ℝ → S) := 𝓟 {y | IsCadlagOn (Ici a) y} ⊓
              ⨅ n : ℕ, comap (fun y => j1Dist a (B n) y x) (𝓝 0)
            haveI : F.IsCountablyGenerated := by dsimp [F]; infer_instance
            have hFc : ∀ᶠ y in F, IsCadlagOn (Ici a) y := by
              exact mem_of_superset (mem_inf_of_left (mem_principal_self _)) (fun y hy => hy)
            have hFn : ∀ n, Tendsto (fun y => j1Dist a (B n) y x) F (𝓝 0) := by
              intro n
              exact tendsto_comap.mono_left (inf_le_right.trans (iInf_le _ n))
            have hxsF : Tendsto xs L F := by
              refine tendsto_inf.2 ⟨tendsto_principal.2 (Filter.Eventually.of_forall hxs), tendsto_iInf.2 fun n => ?_⟩
              rw [tendsto_comap_iff]
              exact hnet.2.2 a (B n) ((le_max_left _ _).trans (hB n).le)
                (fun t ht => ht.1) (Or.inr (Or.inl ⟨le_refl a, fun t ht => ht⟩))
                (Or.inl (hBc n).continuousWithinAt)
            have hpoint : ∀ᵐ t ∂(volume.restrict (Ici a)), Tendsto (fun y => j1Dist a t y x) F (𝓝 0) := by
              filter_upwards [ae_restrict_mem measurableSet_Ici, hc.ae_notMem (volume.restrict (Ici a)),
                (volume.restrict (Ici a)).ae_ne a] with t ht htC htne
              have hat : a < t := lt_of_le_of_ne ht htne.symm
              have hct : ContinuousAt x t := by by_contra h; exact htC ⟨hat, h⟩
              obtain ⟨n, hn⟩ := exists_nat_gt t
              have htB : t ≤ B n := (hn.trans ((le_max_right _ _).trans_lt (hB n))).le
              rw [zero_path]
              intro ε hε
              obtain ⟨δ, hδ, hP⟩ := cut_right a t x hat hct ε hε
              filter_upwards [(hFn n).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with y hy
              exact hP a (B n) y le_rfl htB hy
            exact (integral22_lim F a id x hx hFc hpoint).comp hxsF
          have backward23 : ∀ (L : Filter ι) (xs : ι → ℝ → S) (x : ℝ → S),
              (∀ i, IsCadlagOn univ (xs i)) → IsCadlagOn univ x →
              J1Net univ L xs x → Tendsto (fun i => metric23 (xs i) x) L (𝓝 0) := by
            intro L xs x hxs hx hnet
            have hc := disc_all x hx
            have hexA : ∀ n : ℕ, ∃ a : ℝ, a < -(n : ℝ) ∧ ContinuousAt x a := by
              intro n
              obtain ⟨a, haI, haC⟩ := (hc.dense_compl ℝ).inter_open_nonempty (Ioo (-(n : ℝ)-1) (-(n : ℝ)))
                isOpen_Ioo (nonempty_Ioo.2 (sub_one_lt _))
              exact ⟨a, haI.2, by simpa only [mem_compl_iff, mem_setOf_eq, not_not] using haC⟩
            have hexB : ∀ n : ℕ, ∃ b : ℝ, (n : ℝ) < b ∧ ContinuousAt x b := by
              intro n
              obtain ⟨b, hbI, hbC⟩ := (hc.dense_compl ℝ).inter_open_nonempty (Ioo (n : ℝ) ((n : ℝ)+1))
                isOpen_Ioo (nonempty_Ioo.2 (lt_add_one _))
              exact ⟨b, hbI.1, by simpa only [mem_compl_iff, mem_setOf_eq, not_not] using hbC⟩
            choose A hA hAc using hexA
            choose B hB hBc using hexB
            let F : Filter (ℝ → S) := 𝓟 {y | IsCadlagOn univ y} ⊓
              ⨅ n : ℕ, comap (fun y => j1Dist (A n) (B n) y x) (𝓝 0)
            haveI : F.IsCountablyGenerated := by dsimp [F]; infer_instance
            have hFc : ∀ᶠ y in F, IsCadlagOn univ y := by
              exact mem_of_superset (mem_inf_of_left (mem_principal_self _)) (fun y hy => hy)
            have hFn : ∀ n, Tendsto (fun y => j1Dist (A n) (B n) y x) F (𝓝 0) := by
              intro n
              exact tendsto_comap.mono_left (inf_le_right.trans (iInf_le _ n))
            have hxsF : Tendsto xs L F := by
              refine tendsto_inf.2 ⟨tendsto_principal.2 (Filter.Eventually.of_forall hxs), tendsto_iInf.2 fun n => ?_⟩
              rw [tendsto_comap_iff]
              have hab : A n ≤ B n := by linarith [hA n, hB n, Nat.cast_nonneg (α := ℝ) n]
              exact hnet.2.2 (A n) (B n) hab (subset_univ _) (Or.inl (hAc n).continuousWithinAt) (Or.inl (hBc n).continuousWithinAt)
            have hpoint : ∀ s t : ℝ, s < 0 → 0 ≤ t → ContinuousAt x s → ContinuousAt x t →
                Tendsto (fun y => j1Dist s t y x) F (𝓝 0) := by
              intro s t hs ht hcs hct
              obtain ⟨n, hn⟩ := exists_nat_gt (max (-s) t)
              have hAs : A n ≤ s := by linarith [hA n, le_max_left (-s) t]
              have htB : t ≤ B n := ((le_max_right (-s) t).trans_lt hn).le.trans (hB n).le
              rw [zero_path]
              intro ε hε
              obtain ⟨δ, hδ, hP⟩ := restrict_cont s t x (hs.le.trans ht) hcs hct ε hε
              filter_upwards [(hFn n).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with y hy
              exact hP (A n) (B n) y hAs htB hy
            exact (integral23_lim F id x hx hFc hpoint).comp hxsF
          refine ⟨fun a => ⟨fun x y _ _ => fin22 a x y, fun x y _ _ => ?_, fun x y hx hy => ⟨?_, ?_⟩, ?_⟩,
            ⟨fun x y _ _ => fin23 x y, fun x y _ _ => ?_, fun x y hx hy => ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
          · unfold metric22; simp_rw [j1_symm _ _ x y]
          · intro h s hs
            by_contra hne
            have hs' : a ≤ s := hs
            have hI : Ici a ∩ Ici s = Ici s := by rw [Ici_inter_Ici, max_eq_right hs']
            have hxc := (hx s hs).1
            have hyc := (hy s hs).1
            rw [hI] at hxc hyc
            obtain ⟨δ, hδ, hlow⟩ := j1_low x y s hxc hyc hne
            set c : ENNReal := ENNReal.ofReal (Real.exp (-(s + 1 - a))) * min 1 (ENNReal.ofReal δ) with hc
            have hcpos : 0 < c := by
              refine ENNReal.mul_pos ?_ ?_
              · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
              · exact (lt_min one_pos (ENNReal.ofReal_pos.2 hδ)).ne'
            have hle : c * volume (Icc s (s + 1)) ≤ metric22 a x y := by
              unfold metric22
              rw [← setLIntegral_const]
              refine le_trans ?_ (lintegral_mono_set (show Icc s (s + 1) ⊆ Ici a from fun t ht => le_trans hs' ht.1))
              refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun t ht => ?_)
              rw [hc]
              gcongr
              · exact ht.2
              · exact hlow a t ⟨hs', ht.1⟩
            rw [h, Real.volume_Icc] at hle
            have : 0 < c * ENNReal.ofReal (s + 1 - s) :=
              ENNReal.mul_pos hcpos.ne' (ENNReal.ofReal_pos.2 (by linarith)).ne'
            exact absurd hle (not_le.2 this)
          · intro h
            unfold metric22
            refine le_antisymm ?_ (zero_le)
            refine (setLIntegral_mono_ae' measurableSet_Ici ?_ : _ ≤ ∫⁻ t in Ici a, (0 : ENNReal)).trans (by simp)
            refine Filter.Eventually.of_forall fun t ht => ?_
            rw [j1_eq a t x y (h.mono Icc_subset_Ici_self)]; simp
          · intro x y z hx hy hz
            unfold metric22
            calc ∫⁻ t in Ici a, ENNReal.ofReal (Real.exp (-(t - a))) * min 1 (j1Dist a t x z)
                ≤ ∫⁻ t in Ici a, (ENNReal.ofReal (Real.exp (-(t - a))) * min 1 (j1Dist a t x y) +
                    ENNReal.ofReal (Real.exp (-(t - a))) * min 1 (j1Dist a t y z)) := by
                  refine lintegral_mono fun t => ?_
                  rw [← mul_add]; gcongr; exact min_tri a t x y z
              _ = _ := by
                  refine lintegral_add_left ?_ _
                  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                    ((measurable_id.sub_const a).neg))).mul (measurable_const.min (meas a x y hx hy))
          · unfold metric23; simp_rw [j1_symm _ _ x y]
          · intro h s _
            by_contra hne
            have hxc := (hx s (mem_univ _)).1
            have hyc := (hy s (mem_univ _)).1
            rw [univ_inter] at hxc hyc
            obtain ⟨δ, hδ, hlow⟩ := j1_low x y s hxc hyc hne
            set m := min s 0 with hm
            set M := max s 0 with hM
            have hm0 : m ≤ 0 := min_le_right _ _
            have hM0 : 0 ≤ M := le_max_right _ _
            have hms : m ≤ s := min_le_left _ _
            have hMs : s ≤ M := le_max_left _ _
            set c : ENNReal := ENNReal.ofReal (Real.exp ((m - 1) - (M + 1))) * min 1 (ENNReal.ofReal δ) with hc
            have hcpos : 0 < c := by
              refine ENNReal.mul_pos ?_ ?_
              · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
              · exact (lt_min one_pos (ENNReal.ofReal_pos.2 hδ)).ne'
            have hle : c * volume (Icc M (M + 1)) * volume (Icc (m - 1) m) ≤ metric23 x y := by
              unfold metric23
              rw [← setLIntegral_const]
              refine le_trans ?_ (lintegral_mono_set (show Icc (m - 1) m ⊆ Iic 0 from fun t ht => le_trans ht.2 hm0))
              refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun s' hs' => ?_)
              rw [← setLIntegral_const]
              refine le_trans ?_ (lintegral_mono_set (show Icc M (M + 1) ⊆ Ici 0 from fun t ht => le_trans hM0 ht.1))
              refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun t ht => ?_)
              rw [hc]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hs'.1, ht.2])))
                (min_le_min_left _ (hlow s' t ⟨le_trans hs'.2 hms, le_trans hMs ht.1⟩))
            rw [h, Real.volume_Icc, Real.volume_Icc] at hle
            have : 0 < c * ENNReal.ofReal (M + 1 - M) * ENNReal.ofReal (m - (m - 1)) :=
              ENNReal.mul_pos (ENNReal.mul_pos hcpos.ne' (ENNReal.ofReal_pos.2 (by linarith)).ne').ne'
                (ENNReal.ofReal_pos.2 (by linarith)).ne'
            exact absurd hle (not_le.2 this)
          · intro h
            unfold metric23
            have : ∀ s t, j1Dist s t x y = 0 := fun s t => j1_eq s t x y (h.mono (subset_univ _))
            simp [this]
          · intro x y z hx hy hz
            unfold metric23
            calc ∫⁻ s in Iic (0:ℝ), ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s - t)) * min 1 (j1Dist s t x z)
                ≤ ∫⁻ s in Iic (0:ℝ), ((∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s - t)) * min 1 (j1Dist s t x y)) +
                    ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (s - t)) * min 1 (j1Dist s t y z)) := by
                  refine lintegral_mono fun s => ?_
                  have hms : Measurable fun t : ℝ =>
                      ENNReal.ofReal (Real.exp (s - t)) * min 1 (j1Dist s t x y) :=
                    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.sub measurable_id))).mul
                      (measurable_const.min (meas s x y (cad_mono univ _ x (subset_univ _) hx) (cad_mono univ _ y (subset_univ _) hy)))
                  rw [← lintegral_add_left hms]
                  refine lintegral_mono fun t => ?_
                  rw [← mul_add]; gcongr; exact min_tri s t x y z
              _ = _ := by
                  exact lintegral_add_left' (meas_outer x y hx hy) _
          · intro a L xs x hxs hx
            exact ⟨forward22 a L xs x hxs hx, backward22 a L xs x hxs hx⟩
          · intro L xs x hxs hx
            exact ⟨forward23 L xs x hxs hx, backward23 L xs x hxs hx⟩
