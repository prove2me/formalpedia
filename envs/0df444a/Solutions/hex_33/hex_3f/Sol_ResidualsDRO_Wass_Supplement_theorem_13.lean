-- Prove2me | solution 1 for ResidualsDRO.Wass.Supplement.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:47:46.509313+00:00
-- url     : https://prove2.me/submissions/d714a33a-5715-4078-8f80-b8c5d7bd3c8f

import Mathlib
import Definitions.hex_da.hex_e4.Def_ResidualsDRO_Wass_Supplement_Infinity

open MeasureTheory Filter
open scoped ENNReal Topology

open ResidualsDRO
open ResidualsDRO.Wass
open ResidualsDRO.Wass.Supplement
set_option maxHeartbeats 0

/-- Corrected choice of admissible κ as in Lemma 12 and Appendix A.5. -/
theorem solution
    {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model dx dy dz Ω) (P : Measure Ω) (x : E dx)
    (p a c₁ c₂ : ℝ) (h : Standing M P x) (hiid : IID M P)
    (hc : Concentration M P x p a c₁ c₂) (h3 : A3 M p)
    (κ₀ : ℕ → ℝ → ℝ) (h2 : A2 M P p x κ₀) (h8 : A8 M P x p)
    (L₁ L₂ : E dz → ℝ) (G : E dz → E dy → E dy)
    (h45 : A4 M L₁ ∨ A5 M x p L₂ G)
    (η : ℝ) (ht : 0 < η) :
    ∃ Γ γ : ℝ, 0 < Γ ∧ 0 < γ ∧ ∃ κ : ℕ → ℝ → ℝ, A2 M P p x κ ∧
      ∀ n : ℕ, 1 ≤ n → Γ * Real.exp (-(n : ℝ) * γ) < 1 →
      WRegular M x p (radius (κ n) c₁ c₂ a p dy n
        (Γ * Real.exp (-(n : ℝ) * γ))) n →
      ∀ z : Ω → E dz,
      (∀ ω, z ω ∈ M.Z ∧ wobj M x p (radius (κ n) c₁ c₂ a p dy n
        (Γ * Real.exp (-(n : ℝ) * γ))) n ω (z ω) =
        (wvalue M x p (radius (κ n) c₁ c₂ a p dy n
          (Γ * Real.exp (-(n : ℝ) * γ))) n ω : EReal)) →
      P {ω | ENNReal.ofReal η ≤ ⨅ u ∈ solutions M x, edist (z ω) u} ≤ ENNReal.ofReal (2 * Γ * Real.exp (-(n : ℝ) * γ)) := by
        (
        classical
        obtain ⟨hxX, hP, hPε, hPX, hPXc, hZne, hZc, hYne, hYc, hYcv, hproj, hprojm, hfm, hint, hmean,
          hae, haen, hcint, hglsc⟩ := h
        obtain ⟨zm, hzm, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hZne hZc hglsc
        have hv : vstar M x = g M x zm := by
          unfold vstar
          apply le_antisymm
          · exact csInf_le ⟨g M x zm, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩ ⟨zm, hzm, rfl⟩
          · exact le_csInf ⟨_, zm, hzm, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmin hu)
        -- Step A: separation from the solution set forces an objective gap.
        have hA : ∃ t : ℝ, 0 < t ∧ ∀ w ∈ M.Z,
            ENNReal.ofReal η ≤ ⨅ u ∈ solutions M x, edist w u → vstar M x + t < g M x w := by
          set K := M.Z ∩ {w | ENNReal.ofReal η ≤ Metric.infEDist w (solutions M x)} with hK
          have hKc : IsCompact K :=
            hZc.inter_right (isClosed_le continuous_const Metric.continuous_infEDist)
          rcases K.eq_empty_or_nonempty with hKe | hKne
          · refine ⟨1, one_pos, fun w hw hd => ?_⟩
            exfalso
            have : w ∈ K := ⟨hw, hd⟩
            rw [hKe] at this; exact this
          · obtain ⟨z0, hz0, hmin0⟩ := LowerSemicontinuousOn.exists_isMinOn hKne hKc
              (hglsc.mono Set.inter_subset_left)
            have hz0S : z0 ∉ solutions M x := by
              intro hS
              have h0 : Metric.infEDist z0 (solutions M x) = 0 := Metric.infEDist_zero_of_mem hS
              have := hz0.2
              simp only [Set.mem_setOf_eq, h0] at this
              exact absurd this (by simpa using ht)
            have hgt : g M x zm < g M x z0 := by
              by_contra hle
              push_neg at hle
              exact hz0S ⟨hz0.1, fun u hu => le_trans hle (hmin hu)⟩
            refine ⟨(g M x z0 - g M x zm) / 2, by linarith, fun w hw hd => ?_⟩
            have := hmin0 (show w ∈ K from ⟨hw, hd⟩)
            simp only [Set.mem_setOf_eq] at this
            rw [hv]; linarith
        obtain ⟨t, htpos, hgap⟩ := hA
        -- Step C: the true law is a feasible, integrable member of every ball containing it,
        -- with nominal risk g.
        have hφm : Measurable (fun e : E dy => M.D.fstar x + e) := measurable_const_add _
        have hlawY : law M x (M.D.𝒴)ᶜ = 0 := by
          unfold law condLaw
          rw [Measure.map_apply hφm hYc.isOpen_compl.measurableSet]
          rw [ae_iff] at hae
          simpa [Set.preimage, Set.compl_def] using hae
        have hlaw1 : law M x Set.univ = 1 := by
          unfold law condLaw
          rw [Measure.map_apply hφm MeasurableSet.univ]; simp
        have hsm : ∀ z ∈ M.Z, AEStronglyMeasurable (M.c z) (law M x) := by
          intro z hz
          have h1 := (h3.2.1 z hz).aestronglyMeasurable (μ := law M x) hYc.measurableSet
          rwa [Measure.restrict_eq_self_of_ae_mem] at h1
          rw [ae_iff]
          simpa [Set.compl_def] using hlawY
        have hlawint : ∀ z ∈ M.Z, Integrable (M.c z) (law M x) := by
          intro z hz
          unfold law condLaw
          rw [integrable_map_measure (hsm z hz) hφm.aemeasurable]
          exact hcint z hz
        have hlawg : ∀ z ∈ M.Z, WassersteinDRO.Duality.nominalRisk (law M x) (M.c z) = g M x z := by
          intro z hz
          unfold WassersteinDRO.Duality.nominalRisk g trueObjective
          unfold law condLaw
          rw [integral_map hφm.aemeasurable]
          unfold law condLaw at hsm
          exact hsm z hz
        -- Step D (deterministic core): on the good event the DRO decision is t-optimal.
        have hD : ∀ (ζ : ℝ) (n : ℕ) (ω : Ω) (w : E dz), w ∈ M.Z →
            WassersteinDRO.Duality.wassersteinDistance p (law M x) (PER M x n ω) ≤ ENNReal.ofReal ζ →
            WassersteinDRO.Duality.worstCaseRisk ζ p M.D.𝒴 (PER M x n ω) (M.c zm) ≤
              ((g M x zm + t : ℝ) : EReal) →
            wobj M x p ζ n ω w = (wvalue M x p ζ n ω : EReal) →
            g M x w ≤ vstar M x + t := by
          intro ζ n ω w hw hW hup hopt
          have hlow : ∀ z ∈ M.Z, ((g M x z : ℝ) : EReal) ≤ wobj M x p ζ n ω z := by
            intro z hz
            unfold wobj WassersteinDRO.Duality.worstCaseRisk
            rw [← hlawg z hz]
            exact le_iSup₂_of_le (law M x) ⟨hlaw1, hlawY, hW⟩ (le_iSup_of_le (hlawint z hz) le_rfl)
          set e := erDROValue M.Z M.c ζ p M.D.𝒴 (PER M x n ω) with he
          have he_up : e ≤ ((g M x zm + t : ℝ) : EReal) :=
            le_trans (iInf₂_le zm hzm) hup
          have he_low : ((vstar M x : ℝ) : EReal) ≤ e := by
            refine le_iInf₂ fun z hz => le_trans ?_ (hlow z hz)
            rw [hv]; exact EReal.coe_le_coe_iff.mpr (hmin hz)
          have hne_bot : e ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) he_low
          have hne_top : e ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) he_up
          have hecoe : ((e.toReal : ℝ) : EReal) = e := EReal.coe_toReal hne_top hne_bot
          have h1 : ((g M x w : ℝ) : EReal) ≤ ((g M x zm + t : ℝ) : EReal) := by
            calc ((g M x w : ℝ) : EReal) ≤ wobj M x p ζ n ω w := hlow w hw
              _ = (wvalue M x p ζ n ω : EReal) := hopt
              _ = e := by unfold wvalue; rw [← he]; exact hecoe
              _ ≤ _ := he_up
          rw [hv]; exact_mod_cast h1
        -- Generic pieces.
        have hGlue : ∀ {d : ℕ} (p : ℝ), 1 ≤ p → ∀ (n : ℕ), 1 ≤ n → ∀ (ys zs : Fin n → E d) (μ : Measure (E d))
            (r1 r2 : ℝ), 0 < r1 → 0 ≤ r2 → IsProbabilityMeasure μ →
            WassersteinDRO.Duality.wassersteinDistance p
              (WassersteinDRO.Duality.empiricalDistribution ys) μ < ENNReal.ofReal r1 →
            (n : ℝ)⁻¹ * ∑ i, ‖ys i - zs i‖ ^ p ≤ r2 ^ p →
            WassersteinDRO.Duality.wassersteinDistance p μ
              (WassersteinDRO.Duality.empiricalDistribution zs) < ENNReal.ofReal (r1 + r2) := by
          intro d p hp n hn ys zs μ r1 r2 hr1 hr2 hμ hW hmean
          classical
          have hp0 : 0 < p := by linarith
          obtain ⟨π0, ⟨hπ1, hπ2⟩, hcost⟩ : ∃ π0 : Measure (E d × E d),
              (π0.map Prod.fst = WassersteinDRO.Duality.empiricalDistribution ys ∧ π0.map Prod.snd = μ) ∧
              (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π0) ^ p⁻¹ < ENNReal.ofReal r1 := by
            unfold WassersteinDRO.Duality.wassersteinDistance at hW
            rw [one_div, ENNReal.rpow_inv_lt_iff hp0] at hW
            obtain ⟨π0, hπ0⟩ := iInf_lt_iff.mp hW
            obtain ⟨hm, hlt⟩ := iInf_lt_iff.mp hπ0
            exact ⟨π0, hm, (ENNReal.rpow_inv_lt_iff hp0).mpr hlt⟩
          set S : Fin n → Set (E d × E d) := fun i => Prod.fst ⁻¹' {ys i} with hSdef
          have hS : ∀ i, MeasurableSet (S i) := fun i => measurable_fst (measurableSet_singleton _)
          set k : Fin n → ℝ≥0∞ := fun i =>
            ((Finset.univ.filter (fun j => ys j = ys i)).card : ℝ≥0∞) with hkdef
          have hk0 : ∀ i, k i ≠ 0 := by
            intro i
            simp only [hkdef, ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero]
            exact Finset.nonempty_iff_ne_empty.mp ⟨i, by simp⟩
          have hktop : ∀ i, k i ≠ ⊤ := fun i => ENNReal.natCast_ne_top _
          have hempS : ∀ u : E d, WassersteinDRO.Duality.empiricalDistribution ys {u} =
              (n : ℝ≥0∞)⁻¹ * ((Finset.univ.filter (fun j => ys j = u)).card : ℝ≥0∞) := by
            intro u
            unfold WassersteinDRO.Duality.empiricalDistribution
            rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
            congr 1
            simp [Measure.dirac_apply' _ (measurableSet_singleton u), Set.indicator_apply]
          have hπS : ∀ i, π0 (S i) = (n : ℝ≥0∞)⁻¹ * k i := by
            intro i
            rw [show π0 (S i) = (π0.map Prod.fst) {ys i} from
              (Measure.map_apply measurable_fst (measurableSet_singleton _)).symm, hπ1, hempS]
          have hae : ∀ᵐ q ∂π0, q.1 ∈ Set.range ys := by
            have hm : MeasurableSet (Set.range ys)ᶜ := (Set.finite_range ys).measurableSet.compl
            rw [ae_iff]
            have : π0 (Prod.fst ⁻¹' (Set.range ys)ᶜ) = 0 := by
              rw [← Measure.map_apply measurable_fst hm, hπ1]
              unfold WassersteinDRO.Duality.empiricalDistribution
              rw [Measure.smul_apply, Measure.finsetSum_apply]
              simp [Measure.dirac_apply' _ hm]
            exact this
          have hsum1 : ∀ q : E d × E d, q.1 ∈ Set.range ys → ∑ i, (k i)⁻¹ * (S i).indicator 1 q = 1 := by
            rintro q ⟨i0, hi0⟩
            have : ∀ i, (k i)⁻¹ * (S i).indicator 1 q = if ys i = q.1 then
                ((Finset.univ.filter (fun j => ys j = q.1)).card : ℝ≥0∞)⁻¹ else 0 := by
              intro i
              by_cases h : ys i = q.1
              · rw [if_pos h, Set.indicator_of_mem (show q ∈ S i by simp [hSdef, h]), Pi.one_apply,
                  mul_one]
                simp only [hkdef, h]
              · rw [if_neg h, Set.indicator_of_notMem (show q ∉ S i by
                  simp only [hSdef, Set.mem_preimage, Set.mem_singleton_iff]; exact fun h' => h h'.symm),
                  mul_zero]
            rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.sum_filter, Finset.sum_const,
              nsmul_eq_mul]
            apply ENNReal.mul_inv_cancel
            · simp only [ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero]
              exact Finset.nonempty_iff_ne_empty.mp ⟨i0, by simp [hi0]⟩
            · exact ENNReal.natCast_ne_top _
          have hdecomp : ∀ f : E d × E d → ℝ≥0∞, Measurable f →
              ∑ i, (k i)⁻¹ * ∫⁻ q in S i, f q ∂π0 = ∫⁻ q, f q ∂π0 := by
            intro f hf
            have h1 : ∀ i, (k i)⁻¹ * ∫⁻ q in S i, f q ∂π0 =
                ∫⁻ q, (k i)⁻¹ * (S i).indicator 1 q * f q ∂π0 := by
              intro i
              rw [← lintegral_indicator (hS i), ← lintegral_const_mul _ (hf.indicator (hS i))]
              congr 1; ext q
              by_cases h : q ∈ S i <;> simp [h]
            rw [Finset.sum_congr rfl (fun i _ => h1 i)]
            rw [← lintegral_finsetSum Finset.univ
              (f := fun i q => (k i)⁻¹ * (S i).indicator 1 q * f q)
              (fun i _ => (measurable_const.mul (measurable_const.indicator (hS i))).mul hf)]
            apply lintegral_congr_ae
            filter_upwards [hae] with q hq
            rw [← Finset.sum_mul, hsum1 q hq, one_mul]
          have hdecompM : ∀ A, MeasurableSet A → ∑ i, (k i)⁻¹ * π0.restrict (S i) A = π0 A := by
            intro A hA
            have := hdecomp (A.indicator 1) (measurable_const.indicator hA)
            simp only [lintegral_indicator_one hA] at this
            exact this
          have hmeasT : ∀ i, Measurable (fun q : E d × E d => (q.2, zs i)) :=
            fun i => measurable_snd.prodMk measurable_const
          set π : Measure (E d × E d) :=
            ∑ i, (k i)⁻¹ • (π0.restrict (S i)).map (fun q => (q.2, zs i)) with hπdef
          have hfst : π.map Prod.fst = μ := by
            ext A hA
            rw [Measure.map_apply measurable_fst hA, hπdef, Measure.finsetSum_apply, ← hπ2,
              Measure.map_apply measurable_snd hA, ← hdecompM _ (measurable_snd hA)]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Measure.smul_apply, Measure.map_apply (hmeasT i) (measurable_fst hA), smul_eq_mul]
            rfl
          have hsnd : π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution zs := by
            ext A hA
            rw [Measure.map_apply measurable_snd hA, hπdef, Measure.finsetSum_apply]
            unfold WassersteinDRO.Duality.empiricalDistribution
            rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Measure.smul_apply, Measure.map_apply (hmeasT i) (measurable_snd hA), smul_eq_mul,
              Measure.dirac_apply' _ hA]
            by_cases h : zs i ∈ A
            · have : (fun q : E d × E d => (q.2, zs i)) ⁻¹' (Prod.snd ⁻¹' A) = Set.univ := by
                ext q; simp [h]
              rw [this, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hπS,
                Set.indicator_of_mem h, Pi.one_apply, mul_one, mul_comm _ (k i), ← mul_assoc,
                ENNReal.inv_mul_cancel (hk0 i) (hktop i), one_mul]
            · have : (fun q : E d × E d => (q.2, zs i)) ⁻¹' (Prod.snd ⁻¹' A) = ∅ := by
                ext q; simp [h]
              rw [this, measure_empty, mul_zero, Set.indicator_of_notMem h, mul_zero]
          have hcostπ : ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π =
              ∑ i, (k i)⁻¹ * ∫⁻ q in S i, ENNReal.ofReal (‖q.2 - zs i‖ ^ p) ∂π0 := by
            rw [hπdef, lintegral_finsetSum_measure]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [lintegral_smul_measure, lintegral_map
              (show Measurable (fun a : E d × E d => ENNReal.ofReal (‖a.1 - a.2‖ ^ p)) from
                ((measurable_fst.sub measurable_snd).norm.pow_const p).ennreal_ofReal) (hmeasT i),
              smul_eq_mul]
          set ν : Measure (Fin n × (E d × E d)) :=
            ∑ i, (k i)⁻¹ • (π0.restrict (S i)).map (fun q => (i, q)) with hνdef
          have hνint : ∀ Φ : Fin n × (E d × E d) → ℝ≥0∞, Measurable Φ →
              ∫⁻ x, Φ x ∂ν = ∑ i, (k i)⁻¹ * ∫⁻ q in S i, Φ (i, q) ∂π0 := by
            intro Φ hΦ
            rw [hνdef, lintegral_finsetSum_measure]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [lintegral_smul_measure, lintegral_map hΦ measurable_prodMk_left, smul_eq_mul]
          set F : Fin n × (E d × E d) → ℝ≥0∞ := fun x => ENNReal.ofReal ‖x.2.2 - ys x.1‖ with hFdef
          set G : Fin n × (E d × E d) → ℝ≥0∞ := fun x => ENNReal.ofReal ‖ys x.1 - zs x.1‖ with hGdef
          set H : Fin n × (E d × E d) → ℝ≥0∞ := fun x => ENNReal.ofReal ‖x.2.2 - zs x.1‖ with hHdef
          have hFm : Measurable F := measurable_from_prod_countable_right (fun i =>
            show Measurable (fun q : E d × E d => ENNReal.ofReal ‖q.2 - ys i‖) from
              (measurable_snd.sub_const _).norm.ennreal_ofReal)
          have hHm : Measurable H := measurable_from_prod_countable_right (fun i =>
            show Measurable (fun q : E d × E d => ENNReal.ofReal ‖q.2 - zs i‖) from
              (measurable_snd.sub_const _).norm.ennreal_ofReal)
          have hGm : Measurable G := measurable_from_prod_countable_right (fun i =>
            show Measurable (fun _ : E d × E d => ENNReal.ofReal ‖ys i - zs i‖) from measurable_const)
          have hmink := ENNReal.lintegral_Lp_add_le (μ := ν) hFm.aemeasurable hGm.aemeasurable hp
          have hFp : ∫⁻ x, F x ^ p ∂ν = ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π0 := by
            rw [hνint _ (hFm.pow_const p), ← hdecomp (fun q : E d × E d => ENNReal.ofReal (‖q.1 - q.2‖ ^ p))
              (((measurable_fst.sub measurable_snd).norm.pow_const p).ennreal_ofReal)]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            congr 1
            refine setLIntegral_congr_fun (hS i) (fun q hq => ?_)
            have : q.1 = ys i := hq
            simp only [hFdef]
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ← this, norm_sub_rev]
          have hkey : ∀ a b c : ℝ≥0∞, c ≠ 0 → c ≠ ⊤ → c⁻¹ * (a * (b * c)) = b * a := by
            intro a b c h0 ht
            calc c⁻¹ * (a * (b * c)) = b * a * (c⁻¹ * c) := by ring
              _ = b * a := by rw [ENNReal.inv_mul_cancel h0 ht, mul_one]
          have hGp : ∫⁻ x, G x ^ p ∂ν = ENNReal.ofReal ((n:ℝ)⁻¹ * ∑ i, ‖ys i - zs i‖ ^ p) := by
            rw [hνint _ (hGm.pow_const p)]
            simp only [hGdef, setLIntegral_const, hπS]
            have hn0 : (0:ℝ) < n := by exact_mod_cast hn
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ENNReal.ofReal_inv_of_pos hn0,
              ENNReal.ofReal_natCast, hkey _ _ _ (hk0 i) (hktop i)]
          have hcostEq : ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π = ∫⁻ x, H x ^ p ∂ν := by
            rw [hcostπ, hνint _ (hHm.pow_const p)]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            congr 1
            refine lintegral_congr (fun q => ?_)
            simp only [hHdef]
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          have hle : ∫⁻ x, H x ^ p ∂ν ≤ ∫⁻ x, (F + G) x ^ p ∂ν := by
            apply lintegral_mono; intro x
            apply ENNReal.rpow_le_rpow _ hp0.le
            simp only [Pi.add_apply, hFdef, hGdef, hHdef]
            rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ _ _)
          have hGle : (∫⁻ x, G x ^ p ∂ν) ^ (1/p) ≤ ENNReal.ofReal r2 := by
            rw [hGp]
            calc _ ≤ (ENNReal.ofReal (r2 ^ p)) ^ (1/p) :=
                  ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmean) (by positivity)
              _ = ENNReal.ofReal r2 := by
                  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hr2,
                    mul_one_div_cancel hp0.ne', Real.rpow_one]
          unfold WassersteinDRO.Duality.wassersteinDistance
          calc _ ≤ (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1/p) :=
                ENNReal.rpow_le_rpow (iInf₂_le π ⟨hfst, hsnd⟩) (by positivity)
            _ ≤ (∫⁻ x, (F + G) x ^ p ∂ν) ^ (1/p) := by
                rw [hcostEq]; exact ENNReal.rpow_le_rpow hle (by positivity)
            _ ≤ _ := hmink
            _ < ENNReal.ofReal r1 + ENNReal.ofReal r2 := by
                rw [hFp]
                exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGle) (by rwa [one_div]) hGle
            _ = ENNReal.ofReal (r1 + r2) := (ENNReal.ofReal_add hr1.le hr2).symm
        have hLip : ∀ {d : ℕ} (𝒴 : Set (E d)) (p : ℝ), 1 ≤ p → IsClosed 𝒴 →
            ∀ (f : E d → ℝ) (L r : ℝ) (μ ν : Measure (E d)), 0 ≤ L → 0 < r →
            IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ 𝒴ᶜ = 0 → ν 𝒴ᶜ = 0 →
            (∀ y ∈ 𝒴, ∀ y' ∈ 𝒴, |f y - f y'| ≤ L * ‖y - y'‖) →
            Integrable f μ → Integrable f ν →
            WassersteinDRO.Duality.wassersteinDistance p μ ν < ENNReal.ofReal r →
            |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ L * r := by
          intro d 𝒴 p hp hYc f L r μ ν hL hr hμ hν hμY hνY hfL hfμ hfν hW
          have hp0 : 0 < p := by linarith
          unfold WassersteinDRO.Duality.wassersteinDistance at hW
          obtain ⟨π, ⟨hπ1, hπ2⟩, hπc⟩ : ∃ π : Measure (E d × E d),
              (π.map Prod.fst = μ ∧ π.map Prod.snd = ν) ∧
              ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π < ENNReal.ofReal (r ^ p) := by
            have h1 := ENNReal.rpow_lt_rpow hW hp0
            rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one,
              ENNReal.ofReal_rpow_of_pos hr] at h1
            rw [iInf_lt_iff] at h1
            obtain ⟨π, hπ⟩ := h1
            rw [iInf_lt_iff] at hπ
            obtain ⟨h, hlt⟩ := hπ
            exact ⟨π, h, hlt⟩
          have hπP : IsProbabilityMeasure π := by
            constructor
            have := congrArg (fun m : Measure (E d) => m Set.univ) hπ1
            rw [Measure.map_apply measurable_fst MeasurableSet.univ] at this
            simpa using this
          have hcont : Continuous (fun q : E d × E d => q.1 - q.2) := continuous_fst.sub continuous_snd
          -- a.e. on 𝒴 × 𝒴
          have hae1 : ∀ᵐ q ∂π, q.1 ∈ 𝒴 := by
            rw [ae_iff]
            have := congrArg (fun m : Measure (E d) => m 𝒴ᶜ) hπ1
            rw [Measure.map_apply measurable_fst hYc.isOpen_compl.measurableSet] at this
            rw [← hμY, ← this]; rfl
          have hae2 : ∀ᵐ q ∂π, q.2 ∈ 𝒴 := by
            rw [ae_iff]
            have := congrArg (fun m : Measure (E d) => m 𝒴ᶜ) hπ2
            rw [Measure.map_apply measurable_snd hYc.isOpen_compl.measurableSet] at this
            rw [← hνY, ← this]; rfl
          -- integrals via π
          have hfμ' : Integrable f (π.map Prod.fst) := by rw [hπ1]; exact hfμ
          have hfν' : Integrable f (π.map Prod.snd) := by rw [hπ2]; exact hfν
          have hI1 : Integrable (fun q : E d × E d => f q.1) π :=
            (integrable_map_measure hfμ'.aestronglyMeasurable measurable_fst.aemeasurable).mp hfμ'
          have hI2 : Integrable (fun q : E d × E d => f q.2) π :=
            (integrable_map_measure hfν'.aestronglyMeasurable measurable_snd.aemeasurable).mp hfν'
          have he1 : ∫ y, f y ∂μ = ∫ q, f q.1 ∂π := by
            rw [← hπ1, integral_map measurable_fst.aemeasurable hfμ'.aestronglyMeasurable]
          have he2 : ∫ y, f y ∂ν = ∫ q, f q.2 ∂π := by
            rw [← hπ2, integral_map measurable_snd.aemeasurable hfν'.aestronglyMeasurable]
          rw [he1, he2, ← integral_sub hI1 hI2]
          refine (abs_integral_le_integral_abs).trans ?_
          have hmabs : AEStronglyMeasurable (fun q : E d × E d => |f q.1 - f q.2|) π :=
            (hI1.sub hI2).abs.aestronglyMeasurable
          rw [integral_eq_lintegral_of_nonneg_ae (f := fun q : E d × E d => |f q.1 - f q.2|)
            (Eventually.of_forall fun q => abs_nonneg _) hmabs]
          apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hL hr.le)
          -- Jensen
          have hJ : ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ∂π ≤ ENNReal.ofReal r := by
            have hm : AEStronglyMeasurable (fun q : E d × E d => q.1 - q.2) π :=
              hcont.aestronglyMeasurable
            have h1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := π)
              (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal p by simpa using ENNReal.ofReal_le_ofReal hp) hm
            rw [eLpNorm_one_eq_lintegral_enorm,
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hp0.le] at h1
            have h2 : ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ∂π = ∫⁻ q, ‖q.1 - q.2‖ₑ ∂π := by
              congr 1; funext q; exact ofReal_norm _
            have h3 : ∫⁻ q, ‖q.1 - q.2‖ₑ ^ p ∂π = ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π := by
              congr 1; funext q
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
            rw [h2]
            refine h1.trans ?_
            rw [h3]
            calc (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p)
                ≤ (ENNReal.ofReal (r ^ p)) ^ (1 / p) :=
                  ENNReal.rpow_le_rpow hπc.le (by positivity)
              _ = ENNReal.ofReal r := by
                  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                    ← Real.rpow_mul hr.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
          calc ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂π
              ≤ ∫⁻ q, ENNReal.ofReal L * ENNReal.ofReal ‖q.1 - q.2‖ ∂π := by
                apply lintegral_mono_ae
                filter_upwards [hae1, hae2] with q hq1 hq2
                rw [← ENNReal.ofReal_mul hL]
                exact ENNReal.ofReal_le_ofReal (hfL _ hq1 _ hq2)
            _ = ENNReal.ofReal L * ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ∂π :=
                lintegral_const_mul _ hcont.norm.measurable.ennreal_ofReal
            _ ≤ ENNReal.ofReal L * ENNReal.ofReal r := by gcongr
            _ = ENNReal.ofReal (L * r) := (ENNReal.ofReal_mul hL).symm
        have hSm : ∀ {d : ℕ} (𝒴 : Set (E d)) (p : ℝ), 2 ≤ p → IsClosed 𝒴 → Convex ℝ 𝒴 →
            ∀ (f : E d → ℝ) (Gf : E d → E d) (L r : ℝ) (μ ν : Measure (E d)), 0 ≤ L → 0 < r →
            IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ 𝒴ᶜ = 0 → ν 𝒴ᶜ = 0 →
            (∀ y ∈ 𝒴, HasFDerivWithinAt f (innerSL ℝ (Gf y)) 𝒴 y) →
            (∀ y ∈ 𝒴, ∀ y' ∈ 𝒴, ‖Gf y - Gf y'‖ ≤ L * ‖y - y'‖) →
            Integrable f μ → Integrable f ν → Integrable (fun y => ‖Gf y‖ ^ 2) ν →
            WassersteinDRO.Duality.wassersteinDistance p μ ν < ENNReal.ofReal r →
            |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ Real.sqrt (∫ y, ‖Gf y‖ ^ 2 ∂ν) * r + L * r ^ 2 := by
          intro d 𝒴 p hp hYc hYcv f Gf L r μ ν hL hr hμ hν hμY hνY hder hlip hfμ hfν hGν hW
          have hp0 : 0 < p := by linarith
          obtain ⟨π, ⟨hπ1, hπ2⟩, hπc⟩ : ∃ π : Measure (E d × E d),
              (π.map Prod.fst = μ ∧ π.map Prod.snd = ν) ∧
              ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π < ENNReal.ofReal r ^ p := by
            unfold WassersteinDRO.Duality.wassersteinDistance at hW
            have h1 := ENNReal.rpow_lt_rpow hW hp0
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, iInf_lt_iff] at h1
            obtain ⟨π, hπ⟩ := h1
            rw [iInf_lt_iff] at hπ
            obtain ⟨hm, hc⟩ := hπ
            exact ⟨π, hm, hc⟩
          have hπprob : IsProbabilityMeasure π := by
            constructor
            have := congrArg (fun m : Measure (E d) => m Set.univ) hπ1
            rw [Measure.map_apply measurable_fst MeasurableSet.univ] at this
            simpa [measure_univ] using this
          have hYm : MeasurableSet 𝒴ᶜ := hYc.isOpen_compl.measurableSet
          have hae1 : ∀ᵐ q ∂π, q.1 ∈ 𝒴 := by
            rw [ae_iff]
            have := congrArg (fun m : Measure (E d) => m 𝒴ᶜ) hπ1
            rw [Measure.map_apply measurable_fst hYm, hμY] at this
            exact this
          have hae2 : ∀ᵐ q ∂π, q.2 ∈ 𝒴 := by
            rw [ae_iff]
            have := congrArg (fun m : Measure (E d) => m 𝒴ᶜ) hπ2
            rw [Measure.map_apply measurable_snd hYm, hνY] at this
            exact this
          -- Taylor bound
          have htay : ∀ y ∈ 𝒴, ∀ y' ∈ 𝒴,
              |f y - f y'| ≤ ‖Gf y'‖ * ‖y - y'‖ + L * ‖y - y'‖ ^ 2 := by
            intro y hy y' hy'
            set R := ‖y - y'‖ with hR
            set s := 𝒴 ∩ Metric.closedBall y' R with hs_def
            have hs : Convex ℝ s := hYcv.inter (convex_closedBall _ _)
            have hφ : ∀ u ∈ s, HasFDerivWithinAt (fun u => f u - innerSL ℝ (Gf y') u)
                (innerSL ℝ (Gf u) - innerSL ℝ (Gf y')) s u := by
              intro u hu
              exact ((hder u hu.1).mono Set.inter_subset_left).sub
                ((innerSL ℝ (Gf y')).hasFDerivAt.hasFDerivWithinAt)
            have hbound : ∀ u ∈ s, ‖innerSL ℝ (Gf u) - innerSL ℝ (Gf y')‖ ≤ L * R := by
              intro u hu
              rw [← map_sub, innerSL_apply_norm]
              have hu2 : ‖u - y'‖ ≤ R := by
                have := hu.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
              exact (hlip u hu.1 y' hy').trans (mul_le_mul_of_nonneg_left hu2 hL)
            have key := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hbound
              (x := y') (y := y) ⟨hy', Metric.mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
            have hlin : ‖innerSL ℝ (Gf y') (y - y')‖ ≤ ‖Gf y'‖ * ‖y - y'‖ := by
              have := (innerSL ℝ (Gf y')).le_opNorm (y - y'); rwa [innerSL_apply_norm] at this
            rw [map_sub] at hlin
            rw [Real.norm_eq_abs] at key hlin
            have hRR : L * R * ‖y - y'‖ = L * ‖y - y'‖ ^ 2 := by rw [hR]; ring
            rw [hRR] at key
            rw [abs_le] at key hlin ⊢
            constructor <;> linarith [key.1, key.2, hlin.1, hlin.2]
          have hGc : ContinuousOn Gf 𝒴 := by
            rw [Metric.continuousOn_iff]
            intro b hb ε hε
            refine ⟨ε / (L + 1), by positivity, fun a ha hab => ?_⟩
            rw [dist_eq_norm] at hab ⊢
            calc ‖Gf a - Gf b‖ ≤ L * ‖a - b‖ := hlip a ha b hb
              _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hab.le hL
              _ < ε := by rw [mul_div_assoc']; rw [div_lt_iff₀ (by positivity)]; nlinarith
          have hGνm : AEStronglyMeasurable Gf ν := by
            have h1 := hGc.aestronglyMeasurable (μ := ν) hYc.measurableSet
            rwa [Measure.restrict_eq_self_of_ae_mem] at h1
            rw [ae_iff]; simpa [Set.compl_def] using hνY
          have hGπ : AEStronglyMeasurable (fun q : E d × E d => Gf q.2) π := by
            have h := hGνm
            rw [← hπ2] at h
            exact h.comp_aemeasurable measurable_snd.aemeasurable
          have hfm1 : Integrable (fun q : E d × E d => f q.1) π := by
            have h := hfμ; rw [← hπ1] at h
            exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
          have hfm2 : Integrable (fun q : E d × E d => f q.2) π := by
            have h := hfν; rw [← hπ2] at h
            exact (integrable_map_measure h.aestronglyMeasurable measurable_snd.aemeasurable).mp h
          have e1 : ∫ y, f y ∂μ = ∫ q, f q.1 ∂π := by
            have h := hfμ; rw [← hπ1] at h
            rw [← hπ1]; exact integral_map measurable_fst.aemeasurable h.aestronglyMeasurable
          have e2 : ∫ y, f y ∂ν = ∫ q, f q.2 ∂π := by
            have h := hfν; rw [← hπ2] at h
            rw [← hπ2]; exact integral_map measurable_snd.aemeasurable h.aestronglyMeasurable
          have hDm : Measurable (fun q : E d × E d => ‖q.1 - q.2‖) :=
            (measurable_fst.sub measurable_snd).norm
          -- Jensen: L² cost bound
          have hB2 : (∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ^ (2:ℝ) ∂π) ^ (1 / (2:ℝ)) < ENNReal.ofReal r := by
            have hJ := eLpNorm'_le_eLpNorm'_of_exponent_le (f := fun q : E d × E d => ‖q.1 - q.2‖)
              (by norm_num : (0:ℝ) < 2) hp π hDm.aestronglyMeasurable
            unfold eLpNorm' at hJ
            simp only [Real.enorm_eq_ofReal_abs, abs_norm] at hJ
            refine lt_of_le_of_lt hJ ?_
            have hc' : ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ^ p ∂π < ENNReal.ofReal r ^ p := by
              simpa only [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le] using hπc
            have := ENNReal.rpow_lt_rpow hc' (by positivity : 0 < 1 / p)
            rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at this
          have hB : ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ^ 2 ∂π ≤ ENNReal.ofReal r ^ 2 := by
            have h := ENNReal.rpow_le_rpow hB2.le (by norm_num : (0:ℝ) ≤ 2)
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
              ENNReal.rpow_two] at h
            simpa only [ENNReal.rpow_two] using h
          have hA : ∫⁻ q, ENNReal.ofReal ‖Gf q.2‖ * ENNReal.ofReal ‖q.1 - q.2‖ ∂π ≤
              ENNReal.ofReal (Real.sqrt (∫ y, ‖Gf y‖ ^ 2 ∂ν)) * ENNReal.ofReal r := by
            have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq π Real.HolderConjugate.two_two
              (f := fun q : E d × E d => ENNReal.ofReal ‖Gf q.2‖)
              (g := fun q : E d × E d => ENNReal.ofReal ‖q.1 - q.2‖)
              hGπ.norm.aemeasurable.ennreal_ofReal hDm.ennreal_ofReal.aemeasurable
            refine hH.trans (mul_le_mul' (le_of_eq ?_) hB2.le)
            have hm : AEMeasurable (fun y => ENNReal.ofReal ‖Gf y‖ ^ (2:ℝ)) ν :=
              (hGνm.norm.aemeasurable.ennreal_ofReal).pow_const _
            have hmap : ∫⁻ q, ENNReal.ofReal ‖Gf q.2‖ ^ (2:ℝ) ∂π =
                ∫⁻ y, ENNReal.ofReal ‖Gf y‖ ^ (2:ℝ) ∂ν := by
              rw [← hπ2] at hm ⊢
              exact (lintegral_map' hm measurable_snd.aemeasurable).symm
            rw [hmap, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
              (integral_nonneg (fun _ => by positivity)) (by norm_num),
              ofReal_integral_eq_lintegral_ofReal hGν (ae_of_all _ (fun _ => by positivity))]
            congr 2
            funext y
            rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
          rw [e1, e2, ← integral_sub hfm1 hfm2]
          have hn := norm_integral_le_lintegral_norm (μ := π) (fun q : E d × E d => f q.1 - f q.2)
          rw [Real.norm_eq_abs] at hn
          refine hn.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
          calc ∫⁻ q, ENNReal.ofReal ‖f q.1 - f q.2‖ ∂π
              ≤ ∫⁻ q, (ENNReal.ofReal ‖Gf q.2‖ * ENNReal.ofReal ‖q.1 - q.2‖ +
                  ENNReal.ofReal L * ENNReal.ofReal ‖q.1 - q.2‖ ^ 2) ∂π := by
                apply lintegral_mono_ae
                filter_upwards [hae1, hae2] with q h1 h2
                rw [Real.norm_eq_abs, ← ENNReal.ofReal_mul (norm_nonneg _),
                  ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hL,
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                exact ENNReal.ofReal_le_ofReal (htay _ h1 _ h2)
            _ = ∫⁻ q, ENNReal.ofReal ‖Gf q.2‖ * ENNReal.ofReal ‖q.1 - q.2‖ ∂π +
                  ENNReal.ofReal L * ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ^ 2 ∂π := by
                rw [lintegral_add_right _ ((hDm.ennreal_ofReal.pow_const 2).const_mul _),
                  lintegral_const_mul _ (hDm.ennreal_ofReal.pow_const 2)]
            _ ≤ ENNReal.ofReal (Real.sqrt (∫ y, ‖Gf y‖ ^ 2 ∂ν)) * ENNReal.ofReal r +
                  ENNReal.ofReal L * ENNReal.ofReal r ^ 2 := by
                gcongr
            _ = ENNReal.ofReal (Real.sqrt (∫ y, ‖Gf y‖ ^ 2 ∂ν) * r + L * r ^ 2) := by
                rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
                  ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have hMom : ∀ {d : ℕ} (𝒴 : Set (E d)) (p : ℝ), 2 ≤ p → IsClosed 𝒴 →
            ∀ (Gf : E d → E d) (L r : ℝ) (μ ν : Measure (E d)), 0 ≤ L → 0 < r →
            IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ 𝒴ᶜ = 0 → ν 𝒴ᶜ = 0 →
            (∀ y ∈ 𝒴, ∀ y' ∈ 𝒴, ‖Gf y - Gf y'‖ ≤ L * ‖y - y'‖) →
            Integrable (fun y => ‖Gf y‖ ^ 2) μ →
            WassersteinDRO.Duality.wassersteinDistance p μ ν < ENNReal.ofReal r →
            Integrable (fun y => ‖Gf y‖ ^ 2) ν ∧
              Real.sqrt (∫ y, ‖Gf y‖ ^ 2 ∂ν) ≤ Real.sqrt (∫ y, ‖Gf y‖ ^ 2 ∂μ) + L * r := by
          intro d 𝒴 p hp hYc Gf L r μ ν hL hr hμP hνP hμ hν hLip hint hW
          have hp0 : 0 < p := by linarith
          have hGcont : ContinuousOn Gf 𝒴 := by
            have : LipschitzOnWith (Real.toNNReal L) Gf 𝒴 := by
              refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
              rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]
              exact hLip y hy y' hy'
            exact this.continuousOn
          have haeμ : ∀ᵐ y ∂μ, y ∈ 𝒴 := by rw [ae_iff]; exact hμ
          have haeν : ∀ᵐ y ∂ν, y ∈ 𝒴 := by rw [ae_iff]; exact hν
          have hGμ : AEStronglyMeasurable Gf μ := by
            have := hGcont.aestronglyMeasurable hYc.measurableSet (μ := μ)
            rwa [Measure.restrict_eq_self_of_ae_mem haeμ] at this
          have hGν : AEStronglyMeasurable Gf ν := by
            have := hGcont.aestronglyMeasurable hYc.measurableSet (μ := ν)
            rwa [Measure.restrict_eq_self_of_ae_mem haeν] at this
          -- extract coupling
          obtain ⟨π, ⟨hπ1, hπ2⟩, hcost⟩ : ∃ π : Measure (E d × E d),
              (π.map Prod.fst = μ ∧ π.map Prod.snd = ν) ∧
              ∫⁻ q : E d × E d, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π < ENNReal.ofReal r ^ p := by
            unfold WassersteinDRO.Duality.wassersteinDistance at hW
            have h1 := ENNReal.rpow_lt_rpow hW hp0
            rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at h1
            obtain ⟨π, hπ⟩ := iInf_lt_iff.mp h1
            obtain ⟨hm, hπ'⟩ := iInf_lt_iff.mp hπ
            exact ⟨π, hm, hπ'⟩
          have : IsProbabilityMeasure π := by
            constructor
            have := congrArg (fun m : Measure (E d) => m Set.univ) hπ1
            simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
            rw [this]; exact measure_univ
          have hae1 : ∀ᵐ q ∂π, q.1 ∈ 𝒴 :=
            ae_of_ae_map measurable_fst.aemeasurable (by rw [hπ1]; exact haeμ)
          have hae2 : ∀ᵐ q ∂π, q.2 ∈ 𝒴 :=
            ae_of_ae_map measurable_snd.aemeasurable (by rw [hπ2]; exact haeν)
          have hGμ' : AEStronglyMeasurable Gf (π.map Prod.fst) := by rw [hπ1]; exact hGμ
          have hGν' : AEStronglyMeasurable Gf (π.map Prod.snd) := by rw [hπ2]; exact hGν
          have hfst : AEStronglyMeasurable (Gf ∘ Prod.fst) π :=
            hGμ'.comp_aemeasurable measurable_fst.aemeasurable
          have eν : eLpNorm Gf 2 ν = eLpNorm (Gf ∘ Prod.snd) 2 π := by
            have := eLpNorm_map_measure (p := 2) hGν' measurable_snd.aemeasurable
            rwa [hπ2] at this
          have eμ : eLpNorm Gf 2 μ = eLpNorm (Gf ∘ Prod.fst) 2 π := by
            have := eLpNorm_map_measure (p := 2) hGμ' measurable_fst.aemeasurable
            rwa [hπ1] at this
          have hdm : AEStronglyMeasurable (fun q : E d × E d => q.1 - q.2) π :=
            (continuous_fst.sub continuous_snd).aestronglyMeasurable
          have hdiff : eLpNorm (fun q : E d × E d => q.1 - q.2) 2 π < ENNReal.ofReal r := by
            refine lt_of_le_of_lt (eLpNorm_le_eLpNorm_of_exponent_le (q := ENNReal.ofReal p) ?_ hdm) ?_
            · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
              exact ENNReal.ofReal_le_ofReal hp
            · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
                ENNReal.toReal_ofReal hp0.le]
              have hc : ∫⁻ q : E d × E d, ‖q.1 - q.2‖ₑ ^ p ∂π < ENNReal.ofReal r ^ p := by
                have hfe : (fun q : E d × E d => ‖q.1 - q.2‖ₑ ^ p) =
                    fun q => ENNReal.ofReal (‖q.1 - q.2‖ ^ p) := by
                  funext q
                  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
                rw [hfe]; exact hcost
              have := ENNReal.rpow_lt_rpow hc (show 0 < 1 / p by positivity)
              rw [one_div, ENNReal.rpow_rpow_inv hp0.ne'] at this
              simpa [one_div] using this
          have hmain : eLpNorm (Gf ∘ Prod.snd) 2 π ≤
              eLpNorm (Gf ∘ Prod.fst) 2 π + ENNReal.ofReal L * eLpNorm (fun q : E d × E d => q.1 - q.2) 2 π := by
            calc eLpNorm (Gf ∘ Prod.snd) 2 π
                ≤ eLpNorm ((fun q : E d × E d => ‖Gf q.1‖) + L • (fun q : E d × E d => ‖q.1 - q.2‖)) 2 π := by
                  refine eLpNorm_mono_ae ?_
                  filter_upwards [hae1, hae2] with q h1 h2
                  have := hLip q.2 h2 q.1 h1
                  simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  rw [Real.norm_of_nonneg (by positivity)]
                  calc ‖Gf q.2‖ ≤ ‖Gf q.1‖ + ‖Gf q.2 - Gf q.1‖ := norm_le_norm_add_norm_sub' _ _
                    _ ≤ ‖Gf q.1‖ + L * ‖q.1 - q.2‖ := by rw [norm_sub_rev q.1]; linarith
              _ ≤ eLpNorm (fun q : E d × E d => ‖Gf q.1‖) 2 π
                    + eLpNorm (L • (fun q : E d × E d => ‖q.1 - q.2‖)) 2 π :=
                  eLpNorm_add_le hfst.norm (hdm.norm.const_smul L) (by norm_num)
              _ = _ := by
                  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hL]
                  have e1 : eLpNorm (fun q : E d × E d => ‖Gf q.1‖) 2 π = eLpNorm (Gf ∘ Prod.fst) 2 π :=
                    eLpNorm_norm (Gf ∘ Prod.fst)
                  have e2 : eLpNorm (fun q : E d × E d => ‖q.1 - q.2‖) 2 π =
                      eLpNorm (fun q : E d × E d => q.1 - q.2) 2 π :=
                    eLpNorm_norm (fun q : E d × E d => q.1 - q.2)
                  rw [e1, e2]
          have hmemμ : MemLp Gf 2 μ := (memLp_two_iff_integrable_sq_norm hGμ).2 hint
          have hfinμ : eLpNorm Gf 2 μ < ⊤ := hmemμ.2
          have hbound : eLpNorm Gf 2 ν ≤ eLpNorm Gf 2 μ + ENNReal.ofReal L * ENNReal.ofReal r := by
            rw [eν, eμ]
            exact hmain.trans (by gcongr)
          have hmemν : MemLp Gf 2 ν := ⟨hGν, lt_of_le_of_lt hbound (by
            exact ENNReal.add_lt_top.2 ⟨hfinμ, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)⟩
          refine ⟨(memLp_two_iff_integrable_sq_norm hGν).1 hmemν, ?_⟩
          have hsq : ∀ (m : Measure (E d)), MemLp Gf 2 m →
              eLpNorm Gf 2 m = ENNReal.ofReal (Real.sqrt (∫ y, ‖Gf y‖ ^ 2 ∂m)) := by
            intro m hm
            rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
            congr 1
            rw [Real.sqrt_eq_rpow, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
            simp_rw [Real.rpow_two]
            norm_num
          rw [hsq ν hmemν, hsq μ hmemμ, ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
            (by positivity)] at hbound
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
        have hK2 : ∀ (c₁ c₂ a p : ℝ) (dy : ℕ), 0 < dy → 1 ≤ p → p < a → 0 < c₁ → 0 < c₂ →
            ∀ (n : ℕ), 1 ≤ n → ∀ (α δ : ℝ), 0 < α → α < 1 → 0 < δ → δ ≤ 1 →
            |Real.log (2 * c₁ * α⁻¹)| / (c₂ * n) ≤ δ →
            |kappa2 c₁ c₂ a p dy n α| ≤ δ ^ (min (p / (dy : ℝ)) (1 / 2)) ∧
            (α < 2 * c₁ → 0 < kappa2 c₁ c₂ a p dy n α ∧ kappa2 c₁ c₂ a p dy n α ≤ 1 ∧
              c₁ * Real.exp (-c₂ * n * (kappa2 c₁ c₂ a p dy n α) ^ max ((dy : ℝ) / p) 2) = α / 2) := by
          intro c₁ c₂ a p dy hdy hp hpa hc1 hc2 n hn α δ hα0 hα1 hδ0 hδ1 hb
          have hn' : (0:ℝ) < n := by exact_mod_cast hn
          have hdy' : (0:ℝ) < dy := by exact_mod_cast hdy
          have hcn : 0 < c₂ * n := mul_pos hc2 hn'
          have hbabs : |Real.log (2 * c₁ * α⁻¹) / (c₂ * n)| ≤ δ := by
            rw [abs_div, abs_of_pos hcn]; exact hb
          have hb1 : Real.log (2 * c₁ * α⁻¹) / (c₂ * n) ≤ 1 :=
            le_trans (le_abs_self _) (hbabs.trans hδ1)
          have hbr : Real.log (2 * c₁ * α⁻¹) / c₂ ≤ n := by
            rw [div_le_iff₀ hcn] at hb1
            rw [div_le_iff₀ hc2]; linarith
          have he : 0 < min (p / (dy : ℝ)) (1 / 2) := lt_min (div_pos (by linarith) hdy') (by norm_num)
          have hk : kappa2 c₁ c₂ a p dy n α =
              (Real.log (2 * c₁ * α⁻¹) / (c₂ * n)) ^ min (p / (dy : ℝ)) (1 / 2) := by
            unfold kappa2; rw [if_pos hbr]
          refine ⟨?_, fun h => ?_⟩
          · rw [hk]
            calc _ ≤ |Real.log (2 * c₁ * α⁻¹) / (c₂ * n)| ^ min (p / (dy : ℝ)) (1 / 2) :=
                  Real.abs_rpow_le_abs_rpow _ _
              _ ≤ _ := Real.rpow_le_rpow (abs_nonneg _) hbabs he.le
          · have hgt : 1 < 2 * c₁ * α⁻¹ := by
              rw [← div_eq_mul_inv]; exact (one_lt_div hα0).mpr h
            have hL : 0 < Real.log (2 * c₁ * α⁻¹) := Real.log_pos hgt
            have hb0 : 0 < Real.log (2 * c₁ * α⁻¹) / (c₂ * n) := div_pos hL hcn
            have hem : min (p / (dy : ℝ)) (1 / 2) * max ((dy : ℝ) / p) 2 = 1 := by
              have hu : (dy : ℝ) / p = (p / (dy : ℝ))⁻¹ := (inv_div _ _).symm
              have hu0 : 0 < p / (dy : ℝ) := div_pos (by linarith) hdy'
              rw [hu]
              rcases le_total (p / (dy : ℝ)) (1 / 2) with h' | h'
              · have : 2 ≤ (p / (dy : ℝ))⁻¹ := by
                  rw [le_inv_comm₀ (by norm_num) hu0]; linarith
                rw [min_eq_left h', max_eq_left this, mul_inv_cancel₀ hu0.ne']
              · have : (p / (dy : ℝ))⁻¹ ≤ 2 := by
                  rw [inv_le_comm₀ hu0 (by norm_num)]; linarith
                rw [min_eq_right h', max_eq_right this]; norm_num
            rw [hk]
            refine ⟨Real.rpow_pos_of_pos hb0 _, Real.rpow_le_one hb0.le hb1 he.le, ?_⟩
            rw [← Real.rpow_mul hb0.le, hem, Real.rpow_one]
            have h1 : -c₂ * n * (Real.log (2 * c₁ * α⁻¹) / (c₂ * n)) = -Real.log (2 * c₁ * α⁻¹) := by
              field_simp
            rw [h1, Real.exp_neg, Real.exp_log (by linarith)]
            field_simp
        obtain ⟨hdy, hp1, _hpd, ⟨hpa, _⟩, hc₁, hc₂, hL2⟩ := hc
        -- Empirical measures.
        have hEmpProb : ∀ (n : ℕ), 1 ≤ n → ∀ ys : Fin n → E dy,
            IsProbabilityMeasure (WassersteinDRO.Duality.empiricalDistribution ys) := by
          intro n hn ys
          constructor
          simp only [WassersteinDRO.Duality.empiricalDistribution, Measure.smul_apply,
            Measure.coe_finset_sum, Finset.sum_apply, measure_univ, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
          exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : n ≠ 0)) (ENNReal.natCast_ne_top n)
        have hEmpSupp : ∀ (n : ℕ) (ys : Fin n → E dy), (∀ i, ys i ∈ M.D.𝒴) →
            (WassersteinDRO.Duality.empiricalDistribution ys) M.D.𝒴ᶜ = 0 := by
          intro n ys hys
          simp only [WassersteinDRO.Duality.empiricalDistribution, Measure.smul_apply,
            Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
          rw [Finset.sum_eq_zero, mul_zero]
          intro i _
          rw [Measure.dirac_apply' _ hYc.isOpen_compl.measurableSet,
            Set.indicator_of_notMem (by simpa using hys i)]
        have hEmpInt : ∀ (n : ℕ), 1 ≤ n → ∀ (ys : Fin n → E dy), (∀ i, ys i ∈ M.D.𝒴) → ∀ f : E dy → ℝ,
            ContinuousOn f M.D.𝒴 → Integrable f (WassersteinDRO.Duality.empiricalDistribution ys) := by
          intro n hn ys _ f _
          unfold WassersteinDRO.Duality.empiricalDistribution
          refine Integrable.smul_measure ?_
            (ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : n ≠ 0)))
          rw [integrable_finset_sum_measure]
          intro i _
          exact integrable_dirac (by simp)
        have hlawP : IsProbabilityMeasure (law M x) := ⟨hlaw1⟩
        -- Step R: risk transfer, uniform constant.
        have hRisk : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (n : ℕ), 1 ≤ n →
            ∀ zs : Fin n → E dy, (∀ i, zs i ∈ M.D.𝒴) →
            WassersteinDRO.Duality.wassersteinDistance p (law M x)
              (WassersteinDRO.Duality.empiricalDistribution zs) < ENNReal.ofReal r →
            ∀ Q : Measure (E dy), Q Set.univ = 1 → Q M.D.𝒴ᶜ = 0 →
            WassersteinDRO.Duality.wassersteinDistance p Q
              (WassersteinDRO.Duality.empiricalDistribution zs) < ENNReal.ofReal r →
            Integrable (M.c zm) Q → ∫ y, M.c zm y ∂Q ≤ g M x zm + C * r := by
          rcases h45 with hA4 | hA5
          · obtain ⟨hL0, hLipz⟩ := hA4 zm hzm
            refine ⟨2 * L₁ zm, by positivity, fun r hr hr1 n hn zs hzs hWl Q hQ1 hQY hWQ hQint => ?_⟩
            have hEP := hEmpProb n hn zs
            have hQP : IsProbabilityMeasure Q := ⟨hQ1⟩
            have hES := hEmpSupp n zs hzs
            have hint_e := hEmpInt n hn zs hzs (M.c zm) (h3.2.1 zm hzm)
            have h1 := hLip M.D.𝒴 p hp1 hYc (M.c zm) (L₁ zm) r Q _ hL0 hr hQP hEP hQY hES hLipz
              hQint hint_e hWQ
            have h2 := hLip M.D.𝒴 p hp1 hYc (M.c zm) (L₁ zm) r (law M x) _ hL0 hr hlawP hEP hlawY hES
              hLipz (hlawint zm hzm) hint_e hWl
            have hg := hlawg zm hzm
            unfold WassersteinDRO.Duality.nominalRisk at hg
            have a1 := (abs_le.mp h1).2
            have a2 := (abs_le.mp h2).1
            linarith only [a1, a2, hg]
          · obtain ⟨hp2, hA5'⟩ := hA5
            obtain ⟨hL0, hder, hGint, hGlip⟩ := hA5' zm hzm
            have hGc : ContinuousOn (G zm) M.D.𝒴 := by
              have : LipschitzOnWith (Real.toNNReal (L₂ zm)) (G zm) M.D.𝒴 := by
                refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
                rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]
                exact hGlip y hy y' hy'
              exact this.continuousOn
            have hGsm : AEStronglyMeasurable (fun y => ‖G zm y‖ ^ 2) (law M x) := by
              have h1 := (hGc.norm.pow 2).aestronglyMeasurable (μ := law M x) hYc.measurableSet
              rwa [Measure.restrict_eq_self_of_ae_mem] at h1
              rw [ae_iff]
              simpa [Set.compl_def] using hlawY
            have hGlaw : Integrable (fun y => ‖G zm y‖ ^ 2) (law M x) := by
              have := (integrable_map_measure hGsm hφm.aemeasurable).mpr hGint
              exact this
            refine ⟨2 * (Real.sqrt (∫ y, ‖G zm y‖ ^ 2 ∂(law M x)) + 2 * L₂ zm), by positivity,
              fun r hr hr1 n hn zs hzs hWl Q hQ1 hQY hWQ hQint => ?_⟩
            have hEP := hEmpProb n hn zs
            have hQP : IsProbabilityMeasure Q := ⟨hQ1⟩
            have hES := hEmpSupp n zs hzs
            have hint_e := hEmpInt n hn zs hzs (M.c zm) (h3.2.1 zm hzm)
            obtain ⟨hGe, hme⟩ := hMom M.D.𝒴 p hp2 hYc (G zm) (L₂ zm) r (law M x) _ hL0 hr hlawP hEP
              hlawY hES hGlip hGlaw hWl
            have h1 := hSm M.D.𝒴 p hp2 hYc hYcv (M.c zm) (G zm) (L₂ zm) r Q _ hL0 hr hQP hEP hQY hES
              hder hGlip hQint hint_e hGe hWQ
            have h2 := hSm M.D.𝒴 p hp2 hYc hYcv (M.c zm) (G zm) (L₂ zm) r (law M x) _ hL0 hr hlawP hEP
              hlawY hES hder hGlip (hlawint zm hzm) hint_e hGe hWl
            have hg := hlawg zm hzm
            unfold WassersteinDRO.Duality.nominalRisk at hg
            have a1 := (abs_le.mp h1).2
            have a2 := (abs_le.mp h2).1
            have b1 := mul_le_mul_of_nonneg_right hme hr.le
            have b2 := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hL0 hr.le)
            linarith only [a1, a2, hg, b1, b2]
        obtain ⟨C, hC0, hRisk⟩ := hRisk
        obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min (1 / 4) (t / (8 * (C + 1))) := ⟨_, rfl⟩
        have hs : 0 < s := by rw [hsdef]; exact lt_min (by norm_num) (by positivity)
        have hs4 : s ≤ 1 / 4 := by rw [hsdef]; exact min_le_left _ _
        have hsC : 8 * (C + 1) * s ≤ t := by
          have h1 : s ≤ t / (8 * (C + 1)) := by rw [hsdef]; exact min_le_right _ _
          rw [le_div_iff₀ (by positivity)] at h1; linarith
        obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = s / 8 := ⟨_, rfl⟩
        have hτ : 0 < τ := by rw [hτdef]; positivity
        obtain ⟨K, K', b, b', hK, hK', hb, hb', hKb⟩ := h8 τ hτ
        obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = min (p / (dy : ℝ)) (1 / 2) := ⟨_, rfl⟩
        have he : 0 < e := by
          rw [hedef]; exact lt_min (div_pos (by linarith) (by exact_mod_cast hdy)) (by norm_num)
        obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 ((s / 2) ^ e⁻¹) := ⟨_, rfl⟩
        have hδ : 0 < δ := by rw [hδdef]; exact lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
        have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_left _ _
        have hδe : δ ^ e ≤ s / 2 := by
          calc δ ^ e ≤ ((s / 2) ^ e⁻¹) ^ e :=
                Real.rpow_le_rpow hδ.le (by rw [hδdef]; exact min_le_right _ _) he.le
            _ = s / 2 := Real.rpow_inv_rpow (by positivity) he.ne'
        obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = min (min b b') (c₂ * δ / 2) := ⟨_, rfl⟩
        have hγ : 0 < γ := by rw [hγdef]; exact lt_min (lt_min hb hb') (by positivity)
        have hγb : γ ≤ b := by rw [hγdef]; exact (min_le_left _ _).trans (min_le_left _ _)
        have hγb' : γ ≤ b' := by rw [hγdef]; exact (min_le_left _ _).trans (min_le_right _ _)
        have hγδ : γ ≤ c₂ * δ / 2 := by rw [hγdef]; exact min_le_right _ _
        obtain ⟨N0, hN0def⟩ : ∃ N0 : ℝ, N0 = 2 * |Real.log (2 * c₁)| / (c₂ * δ) := ⟨_, rfl⟩
        obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ, Γ = max (max (4 * max K K') 1) (Real.exp (N0 * γ)) := ⟨_, rfl⟩
        have hΓK : 4 * max K K' ≤ Γ := by rw [hΓdef]; exact (le_max_left _ _).trans (le_max_left _ _)
        have hΓ1 : 1 ≤ Γ := by rw [hΓdef]; exact (le_max_right _ _).trans (le_max_left _ _)
        have hΓN : Real.exp (N0 * γ) ≤ Γ := by rw [hΓdef]; exact le_max_right _ _
        have hΓ : 0 < Γ := by linarith
        obtain ⟨κ, hκdef⟩ : ∃ κ : ℕ → ℝ → ℝ, κ = fun (n : ℕ) (α : ℝ) =>
            if K * Real.exp (-(n : ℝ) * b) ≤ α ∧ K' * Real.exp (-(n : ℝ) * b') ≤ α then s else κ₀ n α :=
          ⟨_, rfl⟩
        have hτs : τ ^ p ≤ s ^ p := Real.rpow_le_rpow hτ.le (by rw [hτdef]; linarith) (by linarith)
        have hκ : A2 M P p x κ := by
          intro n hn α hα0 hα1
          by_cases hcond : K * Real.exp (-(n : ℝ) * b) ≤ α ∧ K' * Real.exp (-(n : ℝ) * b') ≤ α
          · have hk : κ n α = s := by rw [hκdef]; simp only [if_pos hcond]
            rw [hk]
            refine ⟨hs, ?_, ?_⟩
            · refine le_trans (measure_mono fun ω hω => lt_of_le_of_lt hτs hω) ?_
              exact ((hKb n hn).1).trans (ENNReal.ofReal_le_ofReal hcond.1)
            · refine le_trans (measure_mono fun ω hω => lt_of_le_of_lt hτs hω) ?_
              exact ((hKb n hn).2).trans (ENNReal.ofReal_le_ofReal hcond.2)
          · have hk : κ n α = κ₀ n α := by rw [hκdef]; simp only [if_neg hcond]
            rw [hk]
            exact h2 n hn α hα0 hα1
        refine ⟨Γ, γ, hΓ, hγ, κ, hκ, fun n hn hlt _hreg z hz => ?_⟩
        obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = Γ * Real.exp (-(n : ℝ) * γ) := ⟨_, rfl⟩
        rw [← hαdef] at hlt hz
        have hα0 : 0 < α := by rw [hαdef]; positivity
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hKα : K * Real.exp (-(n : ℝ) * b) ≤ α / 4 := by
          have e1 : Real.exp (-(n : ℝ) * b) ≤ Real.exp (-(n : ℝ) * γ) :=
            Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hγb hn0; linarith)
          have hep := Real.exp_pos (-(n : ℝ) * γ)
          have hKm := le_max_left K K'
          have h1 : K * Real.exp (-(n : ℝ) * b) ≤ K * Real.exp (-(n : ℝ) * γ) :=
            mul_le_mul_of_nonneg_left e1 hK.le
          have h2 : K * Real.exp (-(n : ℝ) * γ) ≤ (Γ / 4) * Real.exp (-(n : ℝ) * γ) :=
            mul_le_mul_of_nonneg_right (by linarith) hep.le
          rw [hαdef]; linarith
        have hK'α : K' * Real.exp (-(n : ℝ) * b') ≤ α / 4 := by
          have e1 : Real.exp (-(n : ℝ) * b') ≤ Real.exp (-(n : ℝ) * γ) :=
            Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hγb' hn0; linarith)
          have hep := Real.exp_pos (-(n : ℝ) * γ)
          have hKm := le_max_right K K'
          have h1 : K' * Real.exp (-(n : ℝ) * b') ≤ K' * Real.exp (-(n : ℝ) * γ) :=
            mul_le_mul_of_nonneg_left e1 hK'.le
          have h2 : K' * Real.exp (-(n : ℝ) * γ) ≤ (Γ / 4) * Real.exp (-(n : ℝ) * γ) :=
            mul_le_mul_of_nonneg_right (by linarith) hep.le
          rw [hαdef]; linarith
        have hκs : κ n (α / 4) = s := by rw [hκdef]; simp only [if_pos (And.intro hKα hK'α)]
        -- the log bound
        have hlogb : |Real.log (2 * c₁ * α⁻¹)| / (c₂ * n) ≤ δ := by
          have hlogα : Real.log α = Real.log Γ + (-(n : ℝ) * γ) := by
            rw [hαdef, Real.log_mul hΓ.ne' (Real.exp_pos _).ne', Real.log_exp]
          have hL : Real.log (2 * c₁ * α⁻¹) = Real.log (2 * c₁) - Real.log α := by
            rw [Real.log_mul (by positivity) (inv_pos.mpr hα0).ne', Real.log_inv]; ring
          have hlα : Real.log α < 0 := Real.log_neg hα0 hlt
          have hlΓ : 0 ≤ Real.log Γ := Real.log_nonneg hΓ1
          have hNΓ : N0 * γ ≤ Real.log Γ := by
            rw [Real.le_log_iff_exp_le hΓ]; exact hΓN
          have hNn : N0 < n := by
            have : N0 * γ < (n : ℝ) * γ := by linarith
            exact lt_of_mul_lt_mul_right this hγ.le
          have h2 : 2 * |Real.log (2 * c₁)| < n * (c₂ * δ) := by
            rw [hN0def, div_lt_iff₀ (by positivity)] at hNn; linarith
          have habs := abs_le.mp (le_refl |Real.log (2 * c₁)|)
          have hLabs : |Real.log (2 * c₁ * α⁻¹)| ≤ |Real.log (2 * c₁)| + n * γ := by
            rw [hL, abs_le]
            have := neg_abs_le (Real.log (2 * c₁))
            have := le_abs_self (Real.log (2 * c₁))
            constructor <;> nlinarith
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        obtain ⟨hk2abs, hk2pos⟩ := hK2 c₁ c₂ a p dy hdy hp1 hpa hc₁ hc₂ n hn α δ hα0 hlt hδ hδ1 hlogb
        obtain ⟨k2, hk2def⟩ : ∃ k2 : ℝ, k2 = kappa2 c₁ c₂ a p dy n α := ⟨_, rfl⟩
        rw [← hk2def] at hk2abs hk2pos
        have hk2 : |k2| ≤ s / 2 := by rw [← hedef] at hk2abs; exact hk2abs.trans hδe
        have hk2l := (abs_le.mp hk2).1
        have hk2u := (abs_le.mp hk2).2
        have hrad : radius (κ n) c₁ c₂ a p dy n α = 2 * s + k2 := by
          unfold radius kappa1; rw [hκs, hk2def]
        rw [hrad] at hz
        -- probability of the Lemma 2 event
        have hB3 : P {ω | ENNReal.ofReal (s + k2) ≤ WassersteinDRO.Duality.wassersteinDistance p
            (trueEmpirical M.D.fstar (fun i : Fin n => M.D.eps i ω) x) (condLaw M.Pε M.D.fstar x)} ≤
            ENNReal.ofReal (α / 2) := by
          by_cases hαc : α < 2 * c₁
          · obtain ⟨hk2p, hk21, hk2eq⟩ := hk2pos hαc
            refine le_trans (measure_mono ?_) ((hL2 n hn k2 hk2p).trans ?_)
            · intro ω hω; exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hω
            · rw [if_pos hk21, hk2eq]
          · refine (hL2 n hn (s + k2) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
            have hpos : 0 < s + k2 := by linarith
            split_ifs
            · have : Real.exp (-c₂ * n * (s + k2) ^ max ((dy : ℝ) / p) 2) ≤ 1 := by
                rw [Real.exp_le_one_iff]
                have := Real.rpow_nonneg hpos.le (max ((dy : ℝ) / p) 2)
                have : 0 ≤ c₂ * n * (s + k2) ^ max ((dy : ℝ) / p) 2 := by positivity
                linarith
              nlinarith
            · have : Real.exp (-c₂ * n * (s + k2) ^ (a / p)) ≤ 1 := by
                rw [Real.exp_le_one_iff]
                have : 0 ≤ c₂ * n * (s + k2) ^ (a / p) := by
                  have := Real.rpow_nonneg hpos.le (a / p); positivity
                linarith
              nlinarith
        have hN : P {ω | ¬ ∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴} = 0 := by
          rw [← ae_iff, ae_all_iff]
          intro i
          filter_upwards [haen i] with ω hω using hω.2
        -- deterministic core on the good event
        have hgoodω : ∀ ω, ¬ τ ^ p < ‖M.D.fstar x - M.D.fhat n ω x‖ ^ p →
            ¬ τ ^ p < (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p →
            ¬ ENNReal.ofReal (s + k2) ≤ WassersteinDRO.Duality.wassersteinDistance p
              (trueEmpirical M.D.fstar (fun i : Fin n => M.D.eps i ω) x) (condLaw M.Pε M.D.fstar x) →
            (∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴) →
            ¬ ENNReal.ofReal η ≤ ⨅ u ∈ solutions M x, edist (z ω) u := by
          intro ω hA hB hW hY hfar
          have hp0 : 0 < p := by linarith only [hp1]
          obtain ⟨ys, hysdef⟩ : ∃ ys : Fin n → E dy, ys = fun i : Fin n => M.D.fstar x + M.D.eps i ω := ⟨_, rfl⟩
          obtain ⟨vs, hvsdef⟩ : ∃ vs : Fin n → E dy, vs = fun i : Fin n => M.D.fhat n ω x +
              ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i : Fin n => M.D.xs i ω)
                (fun i : Fin n => M.D.eps i ω) i := ⟨_, rfl⟩
          obtain ⟨zs, hzsdef⟩ : ∃ zs : Fin n → E dy, zs = fun i : Fin n => M.D.proj (vs i) := ⟨_, rfl⟩
          have hPER : PER M x n ω = WassersteinDRO.Duality.empiricalDistribution zs := by
            rw [hzsdef, hvsdef]; rfl
          have hTE : trueEmpirical M.D.fstar (fun i : Fin n => M.D.eps i ω) x =
              WassersteinDRO.Duality.empiricalDistribution ys := by rw [hysdef]; rfl
          have hYs : ∀ i, ys i ∈ M.D.𝒴 := by intro i; rw [hysdef]; exact hY i
          have hZs : ∀ i, zs i ∈ M.D.𝒴 := by intro i; rw [hzsdef]; exact (hproj _).1
          obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ‖M.D.fstar x - M.D.fhat n ω x‖ := ⟨_, rfl⟩
          obtain ⟨B, hBdef⟩ : ∃ B : Fin n → ℝ, B = fun i : Fin n =>
              ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ := ⟨_, rfl⟩
          have hA0 : 0 ≤ A := by rw [hAdef]; exact norm_nonneg _
          have hB0 : ∀ i, 0 ≤ B i := by intro i; rw [hBdef]; exact norm_nonneg _
          have hAp : A ^ p ≤ τ ^ p := by rw [hAdef]; exact not_lt.mp hA
          have hBp : (n : ℝ)⁻¹ * ∑ i, B i ^ p ≤ τ ^ p := by rw [hBdef]; exact not_lt.mp hB
          have hpt : ∀ i : Fin n, ‖ys i - zs i‖ ≤ 2 * (A + B i) := by
            intro i
            have h1 := (hproj (vs i)).2 (ys i) (hYs i)
            have h2 : ys i - vs i = (M.D.fstar x - M.D.fhat n ω x) -
                (M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)) := by
              rw [hysdef, hvsdef]; simp only [ResidualsDRO.Wass.residual]; abel
            have h3 : ‖ys i - vs i‖ ≤ A + B i := by
              rw [h2, hAdef, hBdef]; exact norm_sub_le _ _
            have h4 : ‖ys i - zs i‖ ≤ ‖ys i - vs i‖ + ‖vs i - zs i‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
            have h5 : ‖vs i - zs i‖ ≤ ‖ys i - vs i‖ := by
              rw [hzsdef, norm_sub_rev (ys i)]; exact h1
            linarith only [h3, h4, h5]
          have hptp : ∀ i : Fin n, ‖ys i - zs i‖ ^ p ≤ (4 : ℝ) ^ p * (A ^ p + B i ^ p) := by
            intro i
            have hm : 2 * (A + B i) ≤ 4 * max A (B i) := by
              have := le_max_left A (B i); have := le_max_right A (B i); linarith
            have hmax : max A (B i) ^ p ≤ A ^ p + B i ^ p := by
              rcases le_total A (B i) with h | h
              · rw [max_eq_right h]
                linarith only [Real.rpow_nonneg hA0 p]
              · rw [max_eq_left h]
                linarith only [Real.rpow_nonneg (hB0 i) p]
            calc ‖ys i - zs i‖ ^ p ≤ (4 * max A (B i)) ^ p :=
                  Real.rpow_le_rpow (norm_nonneg _) ((hpt i).trans hm) hp0.le
              _ = (4 : ℝ) ^ p * max A (B i) ^ p :=
                  Real.mul_rpow (by norm_num) (le_max_of_le_left hA0)
              _ ≤ (4 : ℝ) ^ p * (A ^ p + B i ^ p) :=
                  mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) p)
          have hnpos : (0 : ℝ) < n := by linarith only [hn1]
          have hpow : (n : ℝ)⁻¹ * ∑ i, ‖ys i - zs i‖ ^ p ≤ s ^ p := by
            have hsum : ∑ i, ‖ys i - zs i‖ ^ p ≤ ∑ i : Fin n, (4 : ℝ) ^ p * (A ^ p + B i ^ p) :=
              Finset.sum_le_sum fun i _ => hptp i
            have hsum2 : ∑ i : Fin n, (4 : ℝ) ^ p * (A ^ p + B i ^ p) =
                (4 : ℝ) ^ p * (n * A ^ p + ∑ i, B i ^ p) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            have h4p : 0 ≤ (4 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
            have hinv : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hnpos.ne'
            have hninv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnpos.le
            have hstep : (n : ℝ)⁻¹ * ∑ i, ‖ys i - zs i‖ ^ p ≤
                (4 : ℝ) ^ p * (A ^ p + (n : ℝ)⁻¹ * ∑ i, B i ^ p) := by
              calc (n : ℝ)⁻¹ * ∑ i, ‖ys i - zs i‖ ^ p
                  ≤ (n : ℝ)⁻¹ * ((4 : ℝ) ^ p * (n * A ^ p + ∑ i, B i ^ p)) := by
                    rw [← hsum2]; exact mul_le_mul_of_nonneg_left hsum hninv
                _ = (4 : ℝ) ^ p * (((n : ℝ)⁻¹ * n) * A ^ p + (n : ℝ)⁻¹ * ∑ i, B i ^ p) := by ring
                _ = (4 : ℝ) ^ p * (A ^ p + (n : ℝ)⁻¹ * ∑ i, B i ^ p) := by rw [hinv, one_mul]
            have hstep2 : (4 : ℝ) ^ p * (A ^ p + (n : ℝ)⁻¹ * ∑ i, B i ^ p) ≤
                (4 : ℝ) ^ p * (2 * τ ^ p) :=
              mul_le_mul_of_nonneg_left (by linarith only [hAp, hBp]) h4p
            have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
              have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp1
              rwa [Real.rpow_one] at this
            have hs8 : s ^ p = (2 : ℝ) ^ p * ((4 : ℝ) ^ p * τ ^ p) := by
              rw [← Real.mul_rpow (by norm_num) hτ.le, ← Real.mul_rpow (by norm_num) (by positivity),
                hτdef]
              ring_nf
            have hτp : 0 ≤ (4 : ℝ) ^ p * τ ^ p := mul_nonneg h4p (Real.rpow_nonneg hτ.le p)
            have := mul_le_mul_of_nonneg_right h2p hτp
            linarith only [hstep, hstep2, hs8, this]
          have hWs : WassersteinDRO.Duality.wassersteinDistance p
              (WassersteinDRO.Duality.empiricalDistribution ys) (law M x) < ENNReal.ofReal (s + k2) := by
            rw [← hTE]; exact not_le.mp hW
          have hG := hGlue p hp1 n hn ys zs (law M x) (s + k2) s (by linarith only [hs, hk2l]) hs.le
            hlawP hWs hpow
          have hWle : WassersteinDRO.Duality.wassersteinDistance p (law M x) (PER M x n ω) ≤
              ENNReal.ofReal (2 * s + k2) := by
            rw [hPER, show 2 * s + k2 = s + k2 + s by ring]; exact hG.le
          have hr : 0 < 3 * s + k2 := by linarith only [hs, hk2l]
          have hup : WassersteinDRO.Duality.worstCaseRisk (2 * s + k2) p M.D.𝒴 (PER M x n ω) (M.c zm) ≤
              ((g M x zm + t : ℝ) : EReal) := by
            unfold WassersteinDRO.Duality.worstCaseRisk
            refine iSup₂_le fun Q hQ => iSup_le fun hQint => ?_
            obtain ⟨hQ1, hQY, hQW⟩ := hQ
            rw [hPER] at hQW
            have hQW' := lt_of_le_of_lt hQW
              ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith only [hs]))
            have hlW' : WassersteinDRO.Duality.wassersteinDistance p (law M x)
                (WassersteinDRO.Duality.empiricalDistribution zs) < ENNReal.ofReal (3 * s + k2) :=
              lt_of_lt_of_le hG (ENNReal.ofReal_le_ofReal (by linarith only [hs]))
            have hR := hRisk (3 * s + k2) hr (by linarith only [hs4, hk2u]) n hn zs hZs hlW' Q hQ1
              hQY hQW' hQint
            unfold WassersteinDRO.Duality.nominalRisk
            refine EReal.coe_le_coe_iff.mpr ?_
            have c1 := mul_le_mul_of_nonneg_left (show 3 * s + k2 ≤ 4 * s by linarith only [hk2u, hs])
              hC0
            have c2 := mul_nonneg hC0 hs.le
            linarith only [hR, c1, c2, hsC, hs]
          have hd := hD (2 * s + k2) n ω (z ω) (hz ω).1 hWle hup (hz ω).2
          have hgp := hgap _ (hz ω).1 hfar
          linarith only [hd, hgp]
        have hsub : {ω | ENNReal.ofReal η ≤ ⨅ u ∈ solutions M x, edist (z ω) u} ⊆
            (({ω | τ ^ p < ‖M.D.fstar x - M.D.fhat n ω x‖ ^ p} ∪
              {ω | τ ^ p < (n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p}) ∪
              {ω | ENNReal.ofReal (s + k2) ≤ WassersteinDRO.Duality.wassersteinDistance p
                (trueEmpirical M.D.fstar (fun i : Fin n => M.D.eps i ω) x)
                (condLaw M.Pε M.D.fstar x)}) ∪
              {ω | ¬ ∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴} := by
          intro ω hω
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
          exact hgoodω ω hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 hω
        have hP1 := ((hKb n hn).1).trans (ENNReal.ofReal_le_ofReal hKα)
        have hP2 := ((hKb n hn).2).trans (ENNReal.ofReal_le_ofReal hK'α)
        calc P {ω | ENNReal.ofReal η ≤ ⨅ u ∈ solutions M x, edist (z ω) u}
            ≤ P _ := measure_mono hsub
          _ ≤ ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 2) + 0 := by
              refine (measure_union_le _ _).trans (add_le_add ?_ (le_of_eq hN))
              refine (measure_union_le _ _).trans (add_le_add ?_ hB3)
              exact (measure_union_le _ _).trans (add_le_add hP1 hP2)
          _ = ENNReal.ofReal (α / 4 + α / 4 + α / 2) := by
              rw [add_zero, ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity)]
          _ ≤ ENNReal.ofReal (2 * Γ * Real.exp (-(n : ℝ) * γ)) := by
              apply ENNReal.ofReal_le_ofReal
              have : 2 * Γ * Real.exp (-(n : ℝ) * γ) = 2 * α := by rw [hαdef]; ring
              rw [this]; linarith)
