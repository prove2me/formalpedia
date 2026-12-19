-- Prove2me | solution 1 for DelegUnique.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:29:44.070135+00:00
-- url     : https://prove2.me/submissions/d3f9c315-25ce-47bc-afaa-cc40fd13e911

import Mathlib
import Definitions.hex_6b.hex_d1.Def_DelegUnique_measCCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
open MeasureTheory
namespace DelegUnique

/-- **Proposition 3.2** (arXiv:2602.21470v1, p. 16; proof in Appendix A, pp. 36–37). Games with
measurable action sets and bounded measurable utilities.
(1) If `G` is affinely equivalent to an enforcement game `H` with self-enforcing profile `a*`, then
`G` has a unique IRCP, the pure profile `a*`: `IRCP(G) = {δ_{a*}}`.
(2) If `G` is symmetric (common action space `S`), each player has a maximin strategy, and `G` has
a unique IRCP which is a pure profile `a*` that the product σ-algebra separates from every other
profile (`δ_b ≠ δ_{a*}` for `b ≠ a*`), then `G` is affinely equivalent to an enforcement game. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] {S : Type*} [MeasurableSpace S] :
    (∀ (u v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i),
        IsBoundedMeasurableGame u → IsEnforcementGame v aStar → AffEquiv u v →
          measIRCP u = {Measure.dirac aStar}) ∧
      ∀ (u : ι → (ι → S) → ℝ) (aStar : ι → S),
        IsBoundedMeasurableGame u → IsSymmetric u → (∀ i, ∃ ν : Measure S, IsMaximinStrategy u i ν) →
          measIRCP u = {Measure.dirac aStar} →
            (∀ b : ι → S, b ≠ aStar → Measure.dirac b ≠ Measure.dirac aStar) →
            ∃ (v : ι → (ι → S) → ℝ) (bStar : ι → S), IsEnforcementGame v bStar ∧ AffEquiv u v := by
  constructor
  · -- Part (1): AffEquiv to an enforcement game -> measIRCP u = {Measure.dirac aStar}
    intro u v aStar hu ⟨h0, hge, hlt⟩ ⟨γ, β, hγ, hv⟩
    have hβ : ∀ i, β i = - u i aStar := by
      intro i; have h1 := hv i aStar; rw [h0 i] at h1; have hgi := hγ i; nlinarith
    have hv' : ∀ i a, v i a = γ i * (u i a - u i aStar) := by
      intro i a; rw [hv i a, hβ i]; ring
    have hv_meas : ∀ i, Measurable (v i) := fun i => by
      have : v i = fun a => γ i * (u i a - u i aStar) := funext (hv' i)
      rw [this]; exact ((hu i).1.sub measurable_const).const_mul (γ i)
    have hupd_meas : ∀ (i : ι) (a : ∀ j, A j), Measurable (fun b : A i => Function.update a i b) := by
      intro i a
      refine measurable_pi_lambda _ fun j => ?_
      by_cases h : j = i
      · subst h; simp; exact measurable_id
      · simp only [Function.update_of_ne h]; exact measurable_const
    ext μ
    simp only [measIRCP, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hprob, hμ⟩
      have hv_int : ∀ i, MeasureTheory.Integrable (v i) μ := fun i => by
        have : v i = fun a => γ i * (u i a - u i aStar) := funext (hv' i)
        rw [this]
        exact ((hμ i).1.sub (MeasureTheory.integrable_const _)).const_mul (γ i)
      have hv_nonneg_int : ∀ i, 0 ≤ ∫ a, v i a ∂μ := by
        intro i
        have hguar : GuaranteesM u i (MeasureTheory.Measure.dirac (aStar i)) (u i aStar) := by
          refine ⟨inferInstance, fun a => ?_⟩
          simp only [mixedAgainstM]
          have hm : Measurable (fun b : A i => u i (Function.update a i b)) :=
            (hu i).1.comp (hupd_meas i a)
          rw [MeasureTheory.integral_dirac' _ _ hm.stronglyMeasurable]
          have h1 := hge i a; rw [hv'] at h1; have hgi := hγ i; nlinarith
        have hle := (hμ i).2 (MeasureTheory.Measure.dirac (aStar i)) (u i aStar) hguar
        have heq : ∫ a, v i a ∂μ = γ i * ((∫ a, u i a ∂μ) - u i aStar) := by
          have : v i = fun a => γ i * (u i a - u i aStar) := funext (hv' i)
          rw [this, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_sub (hμ i).1 (MeasureTheory.integrable_const _),
            MeasureTheory.integral_const]
          simp [MeasureTheory.probReal_univ]
        rw [heq]
        exact mul_nonneg (hγ i).le (by linarith)
      have hsum_nonneg : 0 ≤ ∫ a, (∑ i, v i a) ∂μ := by
        rw [MeasureTheory.integral_finset_sum _ fun i _ => hv_int i]
        exact Finset.sum_nonneg fun i _ => hv_nonneg_int i
      have hneg_nonneg : ∀ a, 0 ≤ - ∑ i, v i a := by
        intro a
        by_cases ha : a = aStar
        · subst ha; simp [h0]
        · linarith [hlt a ha]
      have hint_neg : MeasureTheory.Integrable (fun a => - ∑ i, v i a) μ :=
        (MeasureTheory.integrable_finset_sum _ fun i _ => hv_int i).neg
      have hint_zero : ∫ a, (- ∑ i, v i a) ∂μ = 0 := by
        have hle0 : ∫ a, (- ∑ i, v i a) ∂μ ≤ 0 := by rw [MeasureTheory.integral_neg]; linarith
        have hge0 : 0 ≤ ∫ a, (- ∑ i, v i a) ∂μ := MeasureTheory.integral_nonneg hneg_nonneg
        linarith
      have hae_zero : ∀ᵐ a ∂μ, - ∑ i, v i a = 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg hneg_nonneg hint_neg).1 hint_zero
      have hae_eq : ∀ᵐ a ∂μ, a = aStar := by
        filter_upwards [hae_zero] with a ha
        by_contra hne
        linarith [hlt a hne]
      ext s hs
      rw [MeasureTheory.Measure.dirac_apply' aStar hs]
      by_cases hmem : aStar ∈ s
      · simp only [Set.indicator_of_mem hmem, Pi.one_apply]
        have hsc : μ sᶜ = 0 := MeasureTheory.ae_iff.1 (hae_eq.mono fun a ha => ha ▸ hmem)
        have htot := MeasureTheory.measure_add_measure_compl (μ := μ) hs
        rw [hsc, add_zero, MeasureTheory.measure_univ] at htot
        exact htot
      · simp only [Set.indicator_of_notMem hmem]
        have h0 : μ {a | ¬ a ∉ s} = 0 := MeasureTheory.ae_iff.1 (hae_eq.mono fun a ha => ha ▸ hmem)
        simpa using h0
    · rintro rfl
      refine ⟨inferInstance, fun i => ?_⟩
      rcases hu i with ⟨hm, C, hC⟩
      have hint_u : MeasureTheory.Integrable (u i) (MeasureTheory.Measure.dirac aStar) :=
        MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable C
          (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hC a)
      refine ⟨hint_u, fun ν c ⟨hν_prob, hmix⟩ => ?_⟩
      rw [MeasureTheory.integral_dirac' _ _ hm.stronglyMeasurable]
      have hdev_le : ∀ b : A i, u i (Function.update aStar i b) ≤ u i aStar := by
        intro b
        by_cases hb : b = aStar i
        · subst hb; simp [Function.update_eq_self]
        · set a' := Function.update aStar i b
          have ha' : a' ≠ aStar := by
            intro h; have := congr_fun h i; simp [a'] at this; exact hb this
          have hsum_neg : ∑ j, v j a' < 0 := hlt a' ha'
          have hother : ∀ j, j ≠ i → 0 ≤ v j a' := by
            intro j hj
            have hupd : Function.update a' j (aStar j) = a' := by
              ext k
              by_cases hk : k = j
              · subst hk; simp [a', Function.update_of_ne hj]
              · simp [Function.update_of_ne hk]
            rw [← hupd]; exact hge j a'
          have hvi_neg : v i a' < 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum_neg
            have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, v j a' :=
              Finset.sum_nonneg fun j hj => hother j (Finset.ne_of_mem_erase hj)
            linarith
          rw [hv'] at hvi_neg; have hgi := hγ i; nlinarith
      have hmix_le : mixedAgainstM u i ν aStar ≤ u i aStar := by
        simp only [mixedAgainstM]
        have hm_b : Measurable (fun b : A i => u i (Function.update aStar i b)) :=
          hm.comp (hupd_meas i aStar)
        have hint_b : MeasureTheory.Integrable (fun b : A i => u i (Function.update aStar i b)) ν :=
          MeasureTheory.Integrable.of_bound hm_b.aestronglyMeasurable C
            (Filter.Eventually.of_forall fun b => by simpa [Real.norm_eq_abs] using hC _)
        have hle_int : ∫ b, u i (Function.update aStar i b) ∂ν ≤ ∫ _ : A i, u i aStar ∂ν :=
          MeasureTheory.integral_mono hint_b (MeasureTheory.integrable_const _) hdev_le
        simpa [MeasureTheory.probReal_univ] using hle_int
      linarith [hmix aStar]
  · -- Part (2): Symmetric game with maximin strategies and unique pure IRCP -> AffEquiv to enforcement game
    intro u aStar hu hsym hmax hIRCP hsep
    by_cases hne_i : Nonempty ι
    · -- Nonempty player set
      have hmem_star : MeasureTheory.Measure.dirac aStar ∈ measIRCP u := by
        rw [hIRCP]; exact Set.mem_singleton _
      -- Helper: any bounded measurable game has u i integrable w.r.t. any probability measure
      have hint_prob : ∀ (μ : MeasureTheory.Measure (ι → S)) [MeasureTheory.IsProbabilityMeasure μ] (i : ι),
          MeasureTheory.Integrable (u i) μ := fun μ _ i => by
        rcases hu i with ⟨hm, C, hC⟩
        exact MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable C
          (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hC a)
      -- Symmetry preserves GuaranteesM
      have hguar_perm : ∀ (σ : Equiv.Perm ι) (i : ι) (ν : MeasureTheory.Measure S) (c : ℝ),
          GuaranteesM u i ν c → GuaranteesM u (σ i) ν c := by
        intro σ i ν c ⟨hνp, hmix⟩
        refine ⟨hνp, fun a => ?_⟩
        simp only [mixedAgainstM]
        have h1 := hmix (a ∘ σ)
        simp only [mixedAgainstM] at h1
        have heq_f : (fun b => u (σ i) (Function.update a (σ i) b)) =
            (fun b => u i (Function.update (a ∘ σ) i b)) := by
          funext b
          have hupd : Function.update a (σ i) b = (Function.update (a ∘ σ) i b) ∘ σ.symm := by
            ext k
            by_cases hk : k = σ i
            · subst hk; simp
            · have hk' : σ.symm k ≠ i := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
              simp only [Function.update_of_ne hk, Function.comp_apply, Function.update_of_ne hk']; rw [Equiv.apply_symm_apply]
          rw [hupd, hsym σ i]
        rwa [heq_f]
      -- Symmetry preserves measIRCP under pushforward by (· ∘ σ.symm)
      have hperm_meas : ∀ σ : Equiv.Perm ι, Measurable (fun a : ι → S => a ∘ σ.symm) := fun σ =>
        measurable_pi_lambda _ fun k => measurable_pi_apply (σ.symm k)
      have hdirac_perm : ∀ σ : Equiv.Perm ι, MeasureTheory.Measure.dirac (aStar ∘ σ.symm) ∈ measIRCP u := by
        intro σ
        refine ⟨inferInstance, fun i => ⟨hint_prob _ i, fun ν c hc => ?_⟩⟩
        rw [MeasureTheory.integral_dirac' _ _ (hu i).1.stronglyMeasurable]
        have h1 := (hmem_star.2 (σ.symm i)).2 ν c (by simpa using hguar_perm σ.symm i ν c hc)
        rw [MeasureTheory.integral_dirac' _ _ (hu (σ.symm i)).1.stronglyMeasurable] at h1
        have hsym_eq : u i (aStar ∘ σ.symm) = u (σ.symm i) aStar := by
          have := hsym σ (σ.symm i) aStar
          simpa using this
        rwa [hsym_eq]
      -- Therefore aStar is constant across players!
      have haStar_const : ∀ i j : ι, aStar i = aStar j := by
        intro i j
        let σ := Equiv.swap i j
        have hmem := hdirac_perm σ
        rw [hIRCP, Set.mem_singleton_iff] at hmem
        have heq : aStar ∘ σ.symm = aStar := by
          by_contra hne; exact hsep _ hne hmem
        have := congr_fun heq j
        simpa [σ] using this
      -- And u i aStar is constant across players!
      have huStar_const : ∀ i j : ι, u i aStar = u j aStar := by
        intro i j
        let σ := Equiv.swap i j
        have h1 := hsym σ i aStar
        have ha : aStar ∘ σ.symm = aStar := funext fun k => haStar_const (σ.symm k) k
        rw [ha] at h1
        simpa [σ] using h1.symm
      -- Pick a common maximin strategy ν_max for all players
      have : Nonempty ι := hne_i
      rcases hne_i with ⟨i₀⟩
      rcases hmax i₀ with ⟨ν_max, hν_prob, hν_max⟩
      have hν_max_all : ∀ i : ι, IsMaximinStrategy u i ν_max := by
        intro i
        refine ⟨hν_prob, fun ν' c hc => ?_⟩
        let σ := Equiv.swap i₀ i
        have h1 : GuaranteesM u i₀ ν' c := by
          have := hguar_perm σ i ν' c hc; rwa [Equiv.swap_apply_right] at this
        have h2 := hν_max ν' c h1
        have h3 := hguar_perm σ i₀ ν_max c h2
        rwa [Equiv.swap_apply_left] at h3
      -- Product measure Measure.pi (fun _ => ν_max) is in measIRCP u
      haveI : MeasureTheory.IsProbabilityMeasure ν_max := hν_prob
      let μ_prod : MeasureTheory.Measure (ι → S) := MeasureTheory.Measure.pi (fun _ => ν_max)
      have hprod_IRCP : μ_prod ∈ measIRCP u := by
        refine ⟨inferInstance, fun i => ⟨hint_prob μ_prod i, fun ν' c hc => ?_⟩⟩
        have hguar_i : GuaranteesM u i ν_max c := (hν_max_all i).2 ν' c hc

        have hmp : MeasureTheory.MeasurePreserving
            (fun p : (ι → S) × S => Function.update p.1 i p.2) (μ_prod.prod ν_max) μ_prod := by
          refine ⟨?_, ?_⟩
          · refine measurable_pi_lambda _ fun j => ?_
            by_cases hj : j = i
            · subst hj; simp [measurable_snd]
            · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
          · symm
            refine MeasureTheory.Measure.pi_eq fun s hs => ?_
            rw [MeasureTheory.Measure.map_apply (by
              refine measurable_pi_lambda _ fun j => ?_
              by_cases hj : j = i
              · subst hj; simp [measurable_snd]
              · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst)
              (MeasurableSet.univ_pi hs)]
            have hpre : (fun p : (ι → S) × S => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
                (Set.univ.pi (fun j => if j = i then Set.univ else s j)) ×ˢ s i := by
              ext ⟨a, b⟩
              simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
              constructor
              · intro h
                refine ⟨fun j => ?_, by simpa using h i⟩
                by_cases hj : j = i
                · simp [hj]
                · simpa [hj, Function.update_of_ne hj] using h j
              · rintro ⟨h1, h2⟩ j
                by_cases hj : j = i
                · subst hj; simpa using h2
                · simpa [hj, Function.update_of_ne hj] using h1 j
            rw [hpre, MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.pi_pi]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            have hprod_other : ∏ j ∈ Finset.univ.erase i, ν_max (if j = i then Set.univ else s j) =
                ∏ j ∈ Finset.univ.erase i, ν_max (s j) :=
              Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
            rw [← Finset.mul_prod_erase Finset.univ (fun j => ν_max (s j)) (Finset.mem_univ i)]
            simp only [↓reduceIte, MeasureTheory.measure_univ, one_mul, hprod_other]
            ring
        have hint_comp : MeasureTheory.Integrable (fun p : (ι → S) × S => u i (Function.update p.1 i p.2))
            (μ_prod.prod ν_max) :=
          hmp.integrable_comp_of_integrable (hint_prob μ_prod i)
        have heq_int : ∫ a, u i a ∂μ_prod = ∫ a, (∫ b, u i (Function.update a i b) ∂ν_max) ∂μ_prod := by
          conv_lhs => rw [← hmp.map_eq]
          rw [MeasureTheory.integral_map hmp.measurable.aemeasurable (hu i).1.aestronglyMeasurable]
          exact MeasureTheory.integral_prod _ hint_comp
        rw [heq_int]
        have hle_int : ∫ _ : ι → S, c ∂μ_prod ≤ ∫ a, (∫ b, u i (Function.update a i b) ∂ν_max) ∂μ_prod :=
          MeasureTheory.integral_mono (MeasureTheory.integrable_const c) hint_comp.integral_prod_left
            (fun a => hguar_i.2 a)
        simpa [MeasureTheory.probReal_univ] using hle_int
      -- Hence μ_prod = Measure.dirac aStar, so its i-th marginal ν_max = Measure.dirac (aStar i)
      rw [hIRCP, Set.mem_singleton_iff] at hprod_IRCP
      have hν_dirac : ∀ i, ν_max = MeasureTheory.Measure.dirac (aStar i) := by
        intro i
        have hmap1 : MeasureTheory.Measure.map (fun a : ι → S => a i) μ_prod = ν_max := by
          ext E hE
          rw [MeasureTheory.Measure.map_apply (measurable_pi_apply i) hE]
          have hpre : (fun a : ι → S => a i) ⁻¹' E = Set.univ.pi (fun j => if j = i then E else Set.univ) := by
            ext a; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
            constructor
            · intro h j; split_ifs with hj
              · subst hj; exact h
              · trivial
            · intro h; simpa using h i
          rw [hpre, MeasureTheory.Measure.pi_pi, Finset.prod_eq_single i]
          · simp
          · intro j _ hj; simp [hj]
          · simp
        have hmap2 : MeasureTheory.Measure.map (fun a : ι → S => a i) (MeasureTheory.Measure.dirac aStar) =
            MeasureTheory.Measure.dirac (aStar i) :=
          MeasureTheory.Measure.map_dirac' (measurable_pi_apply i) aStar
        rw [← hmap1, hprod_IRCP, hmap2]
      -- Define c_i = iInf_a u i (Function.update a i (aStar i))
      have hupd_meas_b : ∀ (i : ι) (a : ι → S), Measurable (fun b : S => Function.update a i b) := by
        intro i a
        refine measurable_pi_lambda _ fun j => ?_
        by_cases h : j = i
        · subst h; simp; exact measurable_id
        · simp only [Function.update_of_ne h]; exact measurable_const
      have hbdd : ∀ i, BddBelow (Set.range fun a : ι → S => u i (Function.update a i (aStar i))) := by
        intro i; rcases hu i with ⟨_, C, hC⟩
        refine ⟨-C, ?_⟩; rintro _ ⟨a, rfl⟩; exact (abs_le.1 (hC _)).1
      have : Nonempty (ι → S) := ⟨aStar⟩
      let cM : ι → ℝ := fun i => ⨅ a : ι → S, u i (Function.update a i (aStar i))
      have hcM_le : ∀ i a, cM i ≤ u i (Function.update a i (aStar i)) := fun i a =>
        ciInf_le (hbdd i) a
      have hIRCP_iff_cM : ∀ (μ : MeasureTheory.Measure (ι → S)) [MeasureTheory.IsProbabilityMeasure μ],
          μ ∈ measIRCP u ↔ ∀ i, cM i ≤ ∫ a, u i a ∂μ := by
        intro μ _
        simp only [measIRCP, Set.mem_setOf_eq]
        constructor
        · rintro ⟨_, hμ⟩ i
          refine (hμ i).2 (MeasureTheory.Measure.dirac (aStar i)) (cM i) ⟨inferInstance, fun a => ?_⟩
          simp only [mixedAgainstM]
          have hm_b : Measurable (fun b : S => u i (Function.update a i b)) := (hu i).1.comp (hupd_meas_b i a)
          rw [MeasureTheory.integral_dirac' _ _ hm_b.stronglyMeasurable]
          exact hcM_le i a
        · intro h
          refine ⟨inferInstance, fun i => ⟨hint_prob μ i, fun ν' c hc => ?_⟩⟩
          have hgi : GuaranteesM u i (MeasureTheory.Measure.dirac (aStar i)) c := by
            rw [← hν_dirac i]; exact (hν_max_all i).2 ν' c hc
          have hc_le : c ≤ cM i := by
            refine le_ciInf fun a => ?_
            have ha := hgi.2 a
            simp only [mixedAgainstM] at ha
            have hm_b : Measurable (fun b : S => u i (Function.update a i b)) := (hu i).1.comp (hupd_meas_b i a)
            rwa [MeasureTheory.integral_dirac' _ _ hm_b.stronglyMeasurable] at ha
          exact hc_le.trans (h i)
      -- Helper: separating measurable set for b ≠ aStar
      have hsep_set : ∀ b : ι → S, b ≠ aStar → ∃ E : Set (ι → S), MeasurableSet E ∧ aStar ∈ E ∧ b ∉ E := by
        intro b hb
        have hne_m := hsep b hb
        by_contra hall
        push Not at hall
        apply hne_m
        ext E hE
        rw [MeasureTheory.Measure.dirac_apply' b hE, MeasureTheory.Measure.dirac_apply' aStar hE]
        by_cases h1 : aStar ∈ E
        · have h2 : b ∈ E := hall E hE h1
          simp [h1, h2]
        · have h2 : b ∉ E := fun hbE => by
            have := hall Eᶜ hE.compl h1
            exact this hbE
          simp [h1, h2]
      -- Show cM i = u i aStar for every i (if S is subsingleton, trivial; else perturb)
      have hcM_eq : ∀ i, cM i = u i aStar := by
        intro i
        have hle_star : cM i ≤ u i aStar := by
          simpa [Function.update_eq_self] using hcM_le i aStar
        by_cases hsub : ∀ s : S, s = aStar i
        · refine le_antisymm hle_star (le_ciInf fun a => ?_)
          have ha_eq : Function.update a i (aStar i) = aStar := by
            ext j; by_cases hj : j = i
            · subst hj; simp
            · rw [Function.update_of_ne hj, hsub (a j), haStar_const i j]
          rw [ha_eq]
        · push Not at hsub
          rcases hsub with ⟨s', hs'⟩
          by_contra hne_c
          have hlt_c : cM i < u i aStar := lt_of_le_of_ne hle_star hne_c
          set a' := Function.update aStar i s'
          have ha'_ne : a' ≠ aStar := by
            intro h; have := congr_fun h i; simp [a'] at this; exact hs' this
          set d := max 1 (u i aStar - u i a')
          have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          set ε := min ((1 : ℝ) / 2) ((u i aStar - cM i) / (2 * d))
          have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
          have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
          let ρ : MeasureTheory.Measure (ι → S) :=
            ENNReal.ofReal (1 - ε) • MeasureTheory.Measure.dirac aStar +
              ENNReal.ofReal ε • MeasureTheory.Measure.dirac a'
          haveI hρ_prob : MeasureTheory.IsProbabilityMeasure ρ := by
            refine ⟨?_⟩
            simp only [ρ, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
              smul_eq_mul, MeasureTheory.measure_univ, mul_one]
            rw [← ENNReal.ofReal_add (by linarith) hε_pos.le]
            norm_num
          have hρ_int : ∀ j, ∫ a, u j a ∂ρ = (1 - ε) * u j aStar + ε * u j a' := by
            intro j
            have hi1 : MeasureTheory.Integrable (u j) (ENNReal.ofReal (1 - ε) • MeasureTheory.Measure.dirac aStar) :=
              (hint_prob (MeasureTheory.Measure.dirac aStar) j).smul_measure ENNReal.ofReal_ne_top
            have hi2 : MeasureTheory.Integrable (u j) (ENNReal.ofReal ε • MeasureTheory.Measure.dirac a') :=
              (hint_prob (MeasureTheory.Measure.dirac a') j).smul_measure ENNReal.ofReal_ne_top
            rw [MeasureTheory.integral_add_measure hi1 hi2,
              MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
              MeasureTheory.integral_dirac' _ _ (hu j).1.stronglyMeasurable,
              MeasureTheory.integral_dirac' _ _ (hu j).1.stronglyMeasurable,
              ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hε_pos.le]
            simp [smul_eq_mul]
          have hρ_IRCP : ρ ∈ measIRCP u := by
            rw [hIRCP_iff_cM ρ]
            intro j
            rw [hρ_int j]
            by_cases hj : j = i
            · subst hj
              have hε_le : ε ≤ (u j aStar - cM j) / (2 * d) := min_le_right _ _
              have hεd : ε * d ≤ (u j aStar - cM j) / 2 := by
                have := mul_le_mul_of_nonneg_right hε_le (show 0 ≤ 2 * d by linarith)
                rw [div_mul_cancel₀ _ (by linarith)] at this; linarith
              have hdiff_le : u j aStar - u j a' ≤ d := le_max_right _ _
              have : ε * (u j aStar - u j a') ≤ ε * d := mul_le_mul_of_nonneg_left hdiff_le hε_pos.le
              linarith
            · have h1 : cM j ≤ u j aStar := by simpa [Function.update_eq_self] using hcM_le j aStar
              have h2 : cM j ≤ u j a' := by
                have hupd : Function.update a' j (aStar j) = a' := by
                  ext k; by_cases hk : k = j
                  · subst hk; simp [a', Function.update_of_ne hj]
                  · simp [Function.update_of_ne hk]
                simpa [hupd] using hcM_le j a'
              have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - ε by linarith)
              have := mul_le_mul_of_nonneg_left h2 hε_pos.le
              linarith
          rw [hIRCP, Set.mem_singleton_iff] at hρ_IRCP
          rcases hsep_set a' ha'_ne with ⟨E, hE, hstarE, ha'E⟩
          have hval := congr_arg (fun m : MeasureTheory.Measure (ι → S) => m E) hρ_IRCP
          simp only [ρ, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
            smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hE,
            Set.indicator_of_mem hstarE, Set.indicator_of_notMem ha'E,
            Pi.one_apply, mul_one, mul_zero, add_zero] at hval
          have hreal := congr_arg ENNReal.toReal hval
          rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at hreal
          linarith
      -- Finally, v i a = u i a - u i aStar is an enforcement game!
      refine ⟨fun i a => u i a - u i aStar, aStar, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i; simp
      · intro i a; rw [sub_nonneg, ← hcM_eq i]; exact hcM_le i a
      · intro a ha
        by_contra hge0
        push Not at hge0
        -- Symmetrized measure over all permutations of ι
        let N : ℕ := Fintype.card (Equiv.Perm ι)
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
        let w : ENNReal := ENNReal.ofReal ((N : ℝ)⁻¹)
        let μ_sym : MeasureTheory.Measure (ι → S) :=
          ∑ σ : Equiv.Perm ι, w • MeasureTheory.Measure.dirac (a ∘ σ.symm)
        haveI hμ_sym_prob : MeasureTheory.IsProbabilityMeasure μ_sym := by
          refine ⟨?_⟩
          simp only [μ_sym, MeasureTheory.Measure.finset_sum_apply, MeasureTheory.Measure.smul_apply,
            smul_eq_mul, MeasureTheory.measure_univ, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [w, N]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          rw [mul_inv_cancel₀ hN_pos.ne', ENNReal.ofReal_one]
        have hμ_sym_IRCP : μ_sym ∈ measIRCP u := by
          rw [hIRCP_iff_cM μ_sym]
          intro i
          rw [hcM_eq i]
          have hint_term : ∀ σ : Equiv.Perm ι, MeasureTheory.Integrable (u i)
              (w • MeasureTheory.Measure.dirac (a ∘ σ.symm)) := fun σ =>
            (hint_prob (MeasureTheory.Measure.dirac (a ∘ σ.symm)) i).smul_measure ENNReal.ofReal_ne_top
          have hint_sum : ∫ x, u i x ∂μ_sym = (N : ℝ)⁻¹ * ∑ σ : Equiv.Perm ι, u i (a ∘ σ.symm) := by
            dsimp only [μ_sym]
            rw [MeasureTheory.integral_finset_sum_measure (fun σ _ => hint_term σ)]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [MeasureTheory.integral_smul_measure,
              MeasureTheory.integral_dirac' _ _ (hu i).1.stronglyMeasurable]
            simp only [w, ENNReal.toReal_ofReal (inv_nonneg.2 hN_pos.le), smul_eq_mul]
          rw [hint_sum]
          have hsum_sym : ∑ σ : Equiv.Perm ι, (u i (a ∘ σ.symm) - u i aStar) =
              ((N : ℝ) / (Fintype.card ι : ℝ)) * ∑ j : ι, (u j a - u j aStar) := by
            have hrew : ∑ σ : Equiv.Perm ι, (u i (a ∘ σ.symm) - u i aStar) =
                ∑ σ : Equiv.Perm ι, (u (σ.symm i) a - u (σ.symm i) aStar) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              have h1 : u i (a ∘ σ.symm) = u (σ.symm i) a := by
                have := hsym σ (σ.symm i) a; simpa using this
              rw [h1, huStar_const i (σ.symm i)]
            rw [hrew]
            -- Fiberwise over j = σ.symm i: each fiber has the same cardinality N / |ι|
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm ι => σ.symm i)
              (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            have hfib_card : ∀ j : ι, (Finset.univ.filter (fun σ : Equiv.Perm ι => σ.symm i = j)).card =
                (Finset.univ.filter (fun σ : Equiv.Perm ι => σ.symm i = i)).card := by
              intro j
              refine Finset.card_bij (fun σ _ => σ * Equiv.swap i j) ?_ ?_ ?_
              · intro σ hσ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
                simp [Equiv.Perm.mul_def, hσ]
              · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
              · intro σ hσ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
                refine ⟨σ * Equiv.swap i j, by simp [Equiv.Perm.mul_def, hσ], by simp [mul_assoc]⟩
            set K := (Finset.univ.filter (fun σ : Equiv.Perm ι => σ.symm i = i)).card
            have hN_eq : N = Fintype.card ι * K := by
              have h1 : N = ∑ j : ι, (Finset.univ.filter (fun σ : Equiv.Perm ι => σ.symm i = j)).card := by
                dsimp only [N]
                have hcard_sum : (Finset.univ : Finset (Equiv.Perm ι)).card =
                    ∑ σ : Equiv.Perm ι, (1 : ℕ) := by simp
                rw [← Finset.card_univ, hcard_sum, ← Finset.sum_fiberwise_of_maps_to
                  (g := fun σ : Equiv.Perm ι => σ.symm i) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
                simp
              rw [h1]
              simp_rw [hfib_card]
              simp [K]
            have hcard_i_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
            have hK_eq : (K : ℝ) = (N : ℝ) / (Fintype.card ι : ℝ) := by
              rw [eq_div_iff hcard_i_pos.ne']
              have : (N : ℝ) = (Fintype.card ι : ℝ) * (K : ℝ) := by exact_mod_cast hN_eq
              linarith
            rw [← hK_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => σ.symm i = j),
                (u (σ.symm i) a - u (σ.symm i) aStar) =
                ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => σ.symm i = j),
                (u j a - u j aStar) :=
              Finset.sum_congr rfl fun σ hσ => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; rw [hσ]
            rw [hconst, Finset.sum_const, hfib_card j, nsmul_eq_mul]
          have hcard_i_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
          have hsum_nonneg : 0 ≤ ∑ σ : Equiv.Perm ι, (u i (a ∘ σ.symm) - u i aStar) := by
            rw [hsum_sym]
            exact mul_nonneg (div_nonneg hN_pos.le hcard_i_pos.le) hge0
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_nonneg
          have h1 : (N : ℝ) * u i aStar ≤ ∑ σ : Equiv.Perm ι, u i (a ∘ σ.symm) := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN_pos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at h2
          exact h2
        rw [hIRCP, Set.mem_singleton_iff] at hμ_sym_IRCP
        -- Construct measurable set E* containing aStar and no a ∘ σ.symm
        have ha_perm_ne : ∀ σ : Equiv.Perm ι, a ∘ σ.symm ≠ aStar := by
          intro σ heq; apply ha
          funext k
          have h1 := congr_fun heq (σ k)
          simp only [Function.comp_apply] at h1; rw [Equiv.symm_apply_apply] at h1
          rw [h1, haStar_const (σ k) k]
        choose E hEm hEstar hEa using fun σ => hsep_set (a ∘ σ.symm) (ha_perm_ne σ)
        let E_all : Set (ι → S) := ⋂ σ : Equiv.Perm ι, E σ
        have hE_all_m : MeasurableSet E_all := MeasurableSet.iInter hEm
        have hstar_all : aStar ∈ E_all := Set.mem_iInter.2 hEstar
        have ha_all : ∀ σ : Equiv.Perm ι, a ∘ σ.symm ∉ E_all := fun σ h => hEa σ (Set.mem_iInter.1 h σ)
        have hval := congr_arg (fun m : MeasureTheory.Measure (ι → S) => m E_all) hμ_sym_IRCP
        simp only [μ_sym, MeasureTheory.Measure.finset_sum_apply, MeasureTheory.Measure.smul_apply,
          smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hE_all_m,
          Set.indicator_of_mem hstar_all, Pi.one_apply] at hval
        have hzero_sum : ∑ σ : Equiv.Perm ι, w * Set.indicator E_all 1 (a ∘ σ.symm) = 0 :=
          Finset.sum_eq_zero fun σ _ => by simp [Set.indicator_of_notMem (ha_all σ)]
        rw [hzero_sum] at hval
        exact zero_ne_one hval
      · refine ⟨fun _ => 1, fun i => - u i aStar, fun _ => zero_lt_one, fun i a => by ring⟩
    · -- Empty player set: trivial
      haveI : IsEmpty ι := not_nonempty_iff.1 hne_i
      refine ⟨fun i a => u i a - u i aStar, aStar, ⟨fun i => IsEmpty.elim ‹_› i,
        fun i => IsEmpty.elim ‹_› i, fun a ha => absurd (Subsingleton.elim a aStar) ha⟩,
        ⟨fun _ => 1, fun i => - u i aStar, fun _ => zero_lt_one, fun i a => by ring⟩⟩

end DelegUnique

