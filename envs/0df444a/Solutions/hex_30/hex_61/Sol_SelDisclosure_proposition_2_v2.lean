-- Prove2me | solution 1 for SelDisclosure.proposition_2_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:40.756477+00:00
-- url     : https://prove2.me/submissions/1ba6444e-69b3-48a5-b990-1b3118a81254

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor
import Theorems.hex_32.hex_b0.Thm_SelDisclosure_theorem_4_v2
import Theorems.hex_4a.hex_18.Thm_SelDisclosure_outcome_continuous_v2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace P2Red
open SelDisclosure

variable {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D']

lemma coord_iff (μ μ' a b : ℝ) (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ' * a ≤ μ * b ↔
      ENNReal.ofReal μ' * (ENNReal.ofReal a / ENNReal.ofReal b) ≤ ENNReal.ofReal μ := by
  rcases hb.eq_or_lt with rfl | hb
  · rcases ha.eq_or_lt with rfl | ha
    · simp
    · rw [ENNReal.ofReal_zero, ENNReal.div_zero (by simpa using ha)]
      rcases hμ'.eq_or_lt with rfl | hμ'
      · simp
      · rw [ENNReal.mul_top (by simpa using hμ')]
        simp only [mul_zero, top_le_iff, ENNReal.ofReal_ne_top, iff_false, not_le]
        positivity
  · rw [← ENNReal.ofReal_div_of_pos hb, ← ENNReal.ofReal_mul hμ',
      ENNReal.ofReal_le_ofReal_iff hμ, ← mul_div_assoc, div_le_iff₀ hb]

lemma canSend_iff (G : Game J D) (j k : Fin J) (μ μ' : ℝ) (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') :
    CanSend (dataset G (μ, j)) (dataset G (μ', k)) ↔
      ENNReal.ofReal μ' * distFactor G.f j k ≤ ENNReal.ofReal μ := by
  unfold CanSend dataset distFactor
  rw [ENNReal.mul_iSup, iSup_le_iff]
  constructor
  · rintro ⟨-, h⟩ d
    exact (coord_iff μ μ' _ _ hμ hμ' (G.f_nonneg k d) (G.f_nonneg j d)).mp (h d)
  · intro h
    refine ⟨fun d => mul_nonneg hμ' (G.f_nonneg k d), fun d => ?_⟩
    exact (coord_iff μ μ' _ _ hμ hμ' (G.f_nonneg k d) (G.f_nonneg j d)).mpr (h d)

/-- The translate of a set of complete datasets of `G'` into `G`. -/
def trans (G : Game J D) (S : Set (ℝ × Fin J)) : Set (D → ℝ) :=
  {m | ∃ s ∈ S, s.1 ∈ Set.Icc (0:ℝ) 1 ∧ m = dataset G s}

lemma upper_trans (G : Game J D) (G' : Game J D')
    (hr : ∀ j k, distFactor G.f j k = distFactor G'.f j k) (S : Set (ℝ × Fin J)) :
    upperSet G (trans G S) = upperSet G' (trans G' S) := by
  ext ⟨μ, j⟩
  simp only [upperSet, trans, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hμ, _, ⟨⟨μ', k⟩, hs, h1, rfl⟩, hc⟩
    refine ⟨hμ, _, ⟨⟨μ', k⟩, hs, h1, rfl⟩, ?_⟩
    rw [canSend_iff _ _ _ _ _ hμ.1 h1.1] at hc ⊢
    rwa [← hr]
  · rintro ⟨hμ, _, ⟨⟨μ', k⟩, hs, h1, rfl⟩, hc⟩
    refine ⟨hμ, _, ⟨⟨μ', k⟩, hs, h1, rfl⟩, ?_⟩
    rw [canSend_iff _ _ _ _ _ hμ.1 h1.1] at hc ⊢
    rwa [hr]

lemma frontier_eq (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (v : ℝ) :
    frontier_v2 G β v = trans G {s | v ≤ uhat G β s.2 s.1} := by
  ext m
  simp only [frontier_v2, trans, Set.mem_setOf_eq]
  constructor
  · rintro ⟨k, μ, hμ, hv, rfl⟩
    exact ⟨(μ, k), hv, hμ, rfl⟩
  · rintro ⟨⟨μ, k⟩, hv, hμ, rfl⟩
    exact ⟨k, μ, hμ, hv, rfl⟩


lemma typeLaw_eq (G : Game J D) (G' : Game J D') (hp : G'.prior = G.prior) (hg : G'.g = G.g) :
    typeLaw G' = typeLaw G := by
  unfold typeLaw; rw [hp, hg]

lemma poolValue_eq (G : Game J D) (G' : Game J D') (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior)
    (hg : G'.g = G.g) (T : Set (ℝ × Fin J)) : poolValue G' T = poolValue G T := by
  unfold poolValue; rw [typeLaw_eq G G' hp hg, hθ]

lemma topPay {G : Game J D} {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ}
    (h : IsImitationEq_v2 G σ β) (v : ℝ) (t : ℝ × Fin J)
    (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    t ∈ upperSet G (frontier_v2 G β v) ↔ v ≤ outcomeAt G β (dataset G t) := by
  have := h.1.1
  have best (s : ℝ × Fin J) (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
      IsGreatest (postMean G β '' {m | CanSend (dataset G s) m})
        (outcomeAt G β (dataset G s)) := by
    obtain ⟨m,hm,hmax⟩ := (show ∀ᵐ m ∂σ s, CanSend (dataset G s) m ∧
      ∀ m', CanSend (dataset G s) m' → postMean G β m' ≤ postMean G β m
        from h.1.2.2.2 s hs).exists
    have ha : IsGreatest (postMean G β '' {m | CanSend (dataset G s) m}) (postMean G β m) := by
      refine ⟨⟨m, hm, rfl⟩, ?_⟩
      rintro _ ⟨m',hm',rfl⟩
      exact hmax _ hm'
    unfold outcomeAt
    rw [ha.csSup_eq]
    exact ha
  constructor
  · rintro ⟨_, _, ⟨k, x, hx, hv, rfl⟩, _, hle⟩
    obtain ⟨m, hm, he⟩ := (best (x,k) hx).1
    apply hv.trans
    exact (best _ ht).2 ⟨m, ⟨hm.1,hm.2.trans hle⟩,he⟩
  · intro hv
    exact ⟨ht, _, ⟨t.2,t.1,ht,hv,rfl⟩, fun d => mul_nonneg ht.1 (G.f_nonneg _ d), le_rfl⟩

lemma upper_mono (G : Game J D) (M : Set (D → ℝ)) {μ μ₀ : ℝ} {j : Fin J}
    (h : (μ, j) ∈ upperSet G M) (hle : μ ≤ μ₀) (h1 : μ₀ ≤ 1) : (μ₀, j) ∈ upperSet G M := by
  obtain ⟨hμ, m, hm, h0, hma⟩ := h
  exact ⟨⟨hμ.1.trans hle, h1⟩, m, hm, h0,
    fun d => (hma d).trans (mul_le_mul_of_nonneg_right hle (G.f_nonneg _ _))⟩

lemma typeLaw_pos (G : Game J D) (hreg : Regular G) (j : Fin J) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    0 < typeLaw G {t | t.2 = j ∧ t.1 ∈ Set.Ioo a b} := by
  have hS : MeasurableSet {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Ioo a b} :=
    (measurable_snd (measurableSet_singleton j)).inter (measurable_fst measurableSet_Ioo)
  unfold typeLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => (ENNReal.ofReal (G.prior k) •
    (volume.withDensity fun μ => ENNReal.ofReal (G.g k μ)).map (fun μ : ℝ => (μ, k)))
      {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Ioo a b}) (fun _ _ => zero_le) (Finset.mem_univ j))
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply (by fun_prop) hS]
  have hpre : (fun μ : ℝ => (μ, j)) ⁻¹' {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Ioo a b} =
      Set.Ioo a b := by ext x; simp
  rw [hpre, withDensity_apply _ measurableSet_Ioo]
  apply ENNReal.mul_pos (by simpa using hreg.1 j)
  intro h0
  have hf : AEMeasurable (fun μ => ENNReal.ofReal (G.g j μ)) (volume.restrict (Set.Ioo a b)) :=
    (G.g_integrable j).aemeasurable.ennreal_ofReal.restrict
  rw [lintegral_eq_zero_iff' hf, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo,
    ae_iff] at h0
  have : volume (Set.Ioo a b) = 0 := by
    apply measure_mono_null _ h0
    intro x hx
    simp only [Set.mem_setOf_eq, Pi.zero_apply, Classical.not_imp]
    refine ⟨hx, ?_⟩
    have := hreg.2.2 j x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
    simpa using this
  rw [Real.volume_Ioo] at this
  simp at this
  linarith


lemma regular' (G : Game J D) (G' : Game J D') (hreg : Regular G) (hp : G'.prior = G.prior)
    (hg : G'.g = G.g) (hr : ∀ j k, distFactor G.f j k = distFactor G'.f j k) : Regular G' := by
  refine ⟨fun j => hp ▸ hreg.1 j, ?_, fun j x hx => hg ▸ hreg.2.2 j x hx⟩
  intro j k hjk
  have h1 : distFactor G'.f j k ≤ 1 := by
    unfold distFactor
    rw [hjk]
    exact iSup_le fun d => ENNReal.div_self_le_one
  rw [← hr] at h1
  have hc := (canSend_iff G j k 1 1 zero_le_one zero_le_one).mpr (by simpa using h1)
  have hle : ∀ d, G.f k d ≤ G.f j d := fun d => by simpa [dataset] using hc.2 d
  have heq : G.f k = G.f j := by
    have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun d _ => hle d)).mp
      (by rw [G.f_sum, G.f_sum])
    funext d; exact this d (Finset.mem_univ d)
  exact (hreg.2.1 heq).symm

lemma mainText' (G : Game J D) (G' : Game J D') (hG : MainTextData G) (hg : G'.g = G.g) :
    MainTextData G' := by
  obtain ⟨g, h1, h2⟩ := hG
  exact ⟨g, fun j => by rw [hg]; exact h1 j, h2⟩

/-- The frontier upper sets of two imitation equilibria agree up to a null set. -/
lemma ae_part (G : Game J D) (G' : Game J D') (hG : MainTextData G) (hreg : Regular G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hr : ∀ j k, distFactor G.f j k = distFactor G'.f j k)
    {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ} (hσ : IsImitationEq_v2 G σ β)
    {σ' : Kernel (ℝ × Fin J) (D' → ℝ)} {β' : (D' → ℝ) → Fin J → ℝ}
    (hσ' : IsImitationEq_v2 G' σ' β') (v : ℝ) :
    typeLaw G (upperSet G (frontier_v2 G β v) \ upperSet G' (frontier_v2 G' β' v)) = 0 := by
  by_contra hne
  have hpos := pos_iff_ne_zero.mpr hne
  set T := upperSet G (frontier_v2 G β v)
  set T' := upperSet G' (frontier_v2 G' β' v)
  have e1 : upperSet G (trans G {s | v ≤ uhat G' β' s.2 s.1}) = T' := by
    rw [upper_trans G G' hr, ← frontier_eq]
  have e2 : upperSet G' (trans G' {s | v ≤ uhat G β s.2 s.1}) = T := by
    rw [← upper_trans G G' hr, ← frontier_eq]
  have h1 := (theorem_4_v2 G hG hreg σ β hσ v (trans G {s | v ≤ uhat G' β' s.2 s.1})).1
  rw [e1] at h1
  have h2 := (theorem_4_v2 G' (mainText' G G' hG hg) (regular' G G' hreg hp hg hr) σ' β' hσ' v
    (trans G' {s | v ≤ uhat G β s.2 s.1})).2
  rw [e2, typeLaw_eq G G' hp hg, poolValue_eq G G' hθ hp hg] at h2
  exact absurd (h1 hpos) (not_le.mpr (h2 hpos))

lemma half (G : Game J D) (G' : Game J D') (hG : MainTextData G) (hreg : Regular G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hr : ∀ j k, distFactor G.f j k = distFactor G'.f j k)
    {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ} (hσ : IsImitationEq_v2 G σ β)
    {σ' : Kernel (ℝ × Fin J) (D' → ℝ)} {β' : (D' → ℝ) → Fin J → ℝ}
    (hσ' : IsImitationEq_v2 G' σ' β') (j : Fin J) (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Set.Ioc (0 : ℝ) 1) :
    uhat G β j μ₀ ≤ uhat G' β' j μ₀ := by
  by_contra hlt
  rw [not_le] at hlt
  set v := (uhat G β j μ₀ + uhat G' β' j μ₀) / 2
  have hv1 : v < uhat G β j μ₀ := by simp only [v]; linarith
  have hv2 : uhat G' β' j μ₀ < v := by simp only [v]; linarith
  have hc := outcome_continuous_v2 G hG hreg σ β hσ j μ₀ hμ₀
  have hev : ∀ᶠ μ in nhdsWithin μ₀ (Set.Ioc 0 1), v < uhat G β j μ :=
    hc.eventually (lt_mem_nhds hv1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set a := max (μ₀ - ε) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have haμ : a < μ₀ := max_lt (by linarith) hμ₀.1
  have hsub : {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Ioo a μ₀} ⊆
      upperSet G (frontier_v2 G β v) \ upperSet G' (frontier_v2 G' β' v) := by
    rintro ⟨μ, k⟩ ⟨rfl, hμ⟩
    have hμI : μ ∈ Set.Icc (0:ℝ) 1 := ⟨ha0.trans hμ.1.le, hμ.2.le.trans hμ₀.2⟩
    refine ⟨(topPay hσ v (μ, k) hμI).mpr (hball ?_ ⟨lt_of_le_of_lt ha0 hμ.1, hμI.2⟩).le, ?_⟩
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_left (μ₀ - ε) 0, hμ.1, hμ.2]
    · intro hT
      have h2 := upper_mono G' _ hT hμ.2.le hμ₀.2
      rw [topPay hσ' v (μ₀, k) ⟨hμ₀.1.le, hμ₀.2⟩] at h2
      exact absurd h2 (not_le.mpr hv2)
  have := measure_mono (μ := typeLaw G) hsub
  rw [ae_part G G' hG hreg hθ hp hg hr hσ hσ' v] at this
  exact absurd (typeLaw_pos G hreg j ha0 haμ hμ₀.2) (not_lt.mpr this)

end P2Red

open SelDisclosure in
theorem solution {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D'] (G : Game J D)
    (G' : Game J D') (hG : MainTextData G) (hreg : Regular G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hr : ∀ j k, distFactor G.f j k = distFactor G'.f j k)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq_v2 G' σ' β') :
    ∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ := by
  intro j μ hμ
  apply le_antisymm (P2Red.half G G' hG hreg hθ hp hg hr hσ hσ' j μ hμ)
  exact P2Red.half G' G (P2Red.mainText' G G' hG hg) (P2Red.regular' G G' hreg hp hg hr)
    hθ.symm hp.symm hg.symm (fun j k => (hr j k).symm) hσ' hσ j μ hμ
