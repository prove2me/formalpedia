-- Prove2me | solution 1 for MatroidProphetKW.RankOne.Supplement.eq_19
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:14.485218+00:00
-- url     : https://prove2.me/submissions/7157cc66-48e2-43ee-bd48-d47aa25a0544

import Mathlib
import Definitions.hex_fb.hex_02.Def_MatroidProphetKW_Single_Setting
import Definitions.hex_75.hex_43.Def_MatroidProphetKW_Single_Algorithm
import Definitions.hex_91.hex_83.Def_MatroidProphetKW_Inter_Setting
import Definitions.hex_53.hex_75.Def_MatroidProphetKW_RankOne_Supplement_ValueDist
import Definitions.hex_04.hex_57.Def_MatroidProphetKW_RankOne_Supplement_Mechanisms

open MeasureTheory

open MatroidProphetKW
open MatroidProphetKW.RankOne
open MatroidProphetKW.RankOne.Supplement

/-- (19) (Kleinberg–Weinberg, arXiv:1201.4764v1, p. 14): in a BMUMD setting with independent
regular valuations, the expected virtual surplus of `M^copies` (Algorithm 3) is at
least `1/α` times `E_v[max_{S ∈ ℐ} ∑_{x ∈ S} φ_x(v_x)]`, which bounds
the virtual surplus of every feasible copies allocation: `α = 2` for a matroid
with the thresholds (9) of §3.3, and `α = 4p − 2` for the intersection of `p ≥ 1` matroids with
the thresholds of §4.2 at `α = 2p`. -/
theorem solution {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (owner : α → Fin n)
    (D : α → ValueDist) (hreg : ∀ x, (D x).Regular) :
    (∀ M : Matroid α, M.E = Set.univ → IsUnitDemand (fun S => M.Indep (↑S : Set α)) owner →
      (1 / 2 : ℝ) * ∫ v, MatroidProphetKW.Single.optW M (fun x => (D x).phi (v x)) ∂(prior D) ≤
        copiesVirtualSurplus D (fun S => M.Indep (↑S : Set α))
          (MatroidProphetKW.Single.kwT M (fun x => (D x).wLaw)) owner) ∧
    (∀ (p : ℕ) (M : Fin p → Matroid α), 0 < p → (∀ j, (M j).E = Set.univ) →
      IsUnitDemand (MatroidProphetKW.Inter.IsIndep M) owner →
      1 / (4 * (p : ℝ) - 2) *
          ∫ v, MatroidProphetKW.Inter.OPT M (fun x => (D x).phi (v x)) ∂(prior D) ≤
        copiesVirtualSurplus D (MatroidProphetKW.Inter.IsIndep M)
          (MatroidProphetKW.Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner) := by
            have exch (M : Matroid α) (hE : M.E = Set.univ) (B A A' R1 R2 : Finset α) (x : α)
                (hAA' : A ⊆ A') (hx : x ∉ A')
                (h1 : R1 ⊆ B \ A) (h1' : M.Indep (↑(A ∪ R1) : Set α))
                (h2 : R2 ⊆ B \ insert x A') (h2' : M.Indep (↑(insert x A' ∪ R2) : Set α)) :
                ∃ R3 R4 : Finset α, R3 ⊆ B \ A' ∧ M.Indep (↑(A' ∪ R3) : Set α) ∧ R4 ⊆ B \ insert x A ∧
                  M.Indep (↑(insert x A ∪ R4) : Set α) ∧
                  ∀ w : α → ℝ, MatroidProphetKW.Single.wt w R3 + MatroidProphetKW.Single.wt w R4 =
                    MatroidProphetKW.Single.wt w R1 + MatroidProphetKW.Single.wt w R2 := by
              have hxA : x ∉ A := fun h => hx (hAA' h)
              have hxR2 : x ∉ R2 := fun h => by have := h2 h; simp at this
              by_cases hxR1 : x ∈ R1
              · refine ⟨insert x R2, R1.erase x, ?_, ?_, ?_, ?_, ?_⟩
                · intro y hy
                  rcases Finset.mem_insert.1 hy with rfl | hy
                  · have := h1 hxR1
                    simp at this ⊢; exact ⟨this.1, hx⟩
                  · have := h2 hy
                    simp at this ⊢ <;> tauto
                · have : A' ∪ insert x R2 = insert x A' ∪ R2 := by ext y; simp <;> tauto
                  rw [this]; exact h2'
                · intro y hy
                  have hy' := Finset.mem_erase.1 hy
                  have := h1 hy'.2
                  simp at this ⊢ <;> tauto
                · have : insert x A ∪ R1.erase x = A ∪ R1 := by
                    ext y; by_cases hyx : y = x
                    · subst hyx; simp [hxR1]
                    · simp [hyx]
                  rw [this]; exact h1'
                · intro w
                  unfold MatroidProphetKW.Single.wt
                  rw [Finset.sum_insert hxR2, ← Finset.add_sum_erase _ _ hxR1]; ring
              · have hxI : x ∉ A ∪ R1 := by simp [hxA, hxR1]
                have hsub1 : R1 ⊆ B \ insert x A := by
                  intro y hy
                  have := h1 hy
                  have hne : y ≠ x := fun h => hxR1 (h ▸ hy)
                  simp at this ⊢ <;> tauto
                have hsub2 : R2 ⊆ B \ A' := by
                  intro y hy
                  have := h2 hy
                  simp at this ⊢ <;> tauto
                by_cases hins : M.Indep (↑(insert x A ∪ R1) : Set α)
                · exact ⟨R2, R1, hsub2, h2'.subset (Finset.coe_subset.2
                    (Finset.union_subset_union_left (Finset.subset_insert x A'))), hsub1, hins,
                    fun w => by ring⟩
                · have hxI' : x ∉ (↑(A ∪ R1) : Set α) := by simpa using hxI
                  have heq1 : (↑(insert x A ∪ R1) : Set α) = insert x (↑(A ∪ R1) : Set α) := by
                    ext y; simp <;> tauto
                  have hcl : x ∈ M.closure (↑(A ∪ R1) : Set α) := by
                    by_contra hcon
                    apply hins
                    rw [heq1]
                    exact (h1'.insert_indep_iff_of_notMem hxI').2 ⟨by rw [hE]; trivial, hcon⟩
                  have hC := h1'.fundCircuit_isCircuit hcl hxI'
                  have hxC : x ∈ M.fundCircuit x (↑(A ∪ R1) : Set α) := M.mem_fundCircuit x _
                  have hxcl := hC.mem_closure_sdiff_singleton_of_mem hxC
                  have hI2 : M.Indep (↑(A' ∪ R2) : Set α) := h2'.subset (Finset.coe_subset.2
                    (Finset.union_subset_union_left (Finset.subset_insert x A')))
                  have hxn : x ∉ (↑(A' ∪ R2) : Set α) := by simp [hx, hxR2]
                  have hxncl : x ∉ M.closure (↑(A' ∪ R2) : Set α) := by
                    have : (↑(insert x A' ∪ R2) : Set α) = insert x (↑(A' ∪ R2) : Set α) := by
                      ext y; simp
                    rw [this] at h2'
                    exact ((hI2.insert_indep_iff_of_notMem hxn).1 h2').2
                  have hex : ∃ y ∈ M.fundCircuit x (↑(A ∪ R1) : Set α) \ {x},
                      y ∉ M.closure (↑(A' ∪ R2) : Set α) := by
                    by_contra hcon
                    push Not at hcon
                    exact hxncl (M.closure_subset_closure_of_subset_closure hcon hxcl)
                  obtain ⟨y, ⟨hyC, hyx⟩, hycl⟩ := hex
                  have hyx' : y ≠ x := hyx
                  have hyI : y ∈ A ∪ R1 := by
                    have := M.fundCircuit_subset_insert x _ hyC
                    rcases this with h | h
                    · exact absurd h hyx'
                    · exact_mod_cast h
                  have hIcl : (↑(A' ∪ R2) : Set α) ⊆ M.closure (↑(A' ∪ R2) : Set α) :=
                    M.subset_closure _ (by rw [hE]; exact Set.subset_univ _)
                  have hyA'R2 : y ∉ A' ∪ R2 := fun h => hycl (hIcl (by exact_mod_cast h))
                  have hyA' : y ∉ A' := fun h => hyA'R2 (Finset.mem_union_left _ h)
                  have hyR2 : y ∉ R2 := fun h => hyA'R2 (Finset.mem_union_right _ h)
                  have hyA : y ∉ A := fun h => hyA' (hAA' h)
                  have hyR1 : y ∈ R1 := by
                    rcases Finset.mem_union.1 hyI with h | h
                    · exact absurd h hyA
                    · exact h
                  have hind := (h1'.mem_fundCircuit_iff hcl hxI').1 hyC
                  refine ⟨insert y R2, R1.erase y, ?_, ?_, ?_, ?_, ?_⟩
                  · intro z hz
                    rcases Finset.mem_insert.1 hz with rfl | hz
                    · have := h1 hyR1
                      simp at this ⊢; exact ⟨this.1, hyA'⟩
                    · exact hsub2 hz
                  · have : (↑(A' ∪ insert y R2) : Set α) = insert y (↑(A' ∪ R2) : Set α) := by
                      ext z; simp
                    rw [this]
                    exact (hI2.insert_indep_iff_of_notMem (by exact_mod_cast hyA'R2)).2
                      ⟨by rw [hE]; trivial, hycl⟩
                  · exact (Finset.erase_subset _ _).trans hsub1
                  · have : (↑(insert x A ∪ R1.erase y) : Set α) = insert x (↑(A ∪ R1) : Set α) \ {y} := by
                      ext z
                      by_cases hzy : z = y
                      · subst hzy; simp [hyA, hyx']
                      · simp [hzy] <;> tauto
                    rw [this]; exact hind
                  · intro w
                    unfold MatroidProphetKW.Single.wt
                    rw [Finset.sum_insert hyR2, ← Finset.add_sum_erase _ _ hyR1]; ring

            have prc (D : ValueDist) (hreg : D.Regular) (t : ℝ) (ht : 0 ≤ t) :
                ∀ᵐ (s : ℝ) ∂D.law, (D.phiInv t ≤ (s : WithTop ℝ) → t ≤ D.phi s) ∧
                  (¬ D.phiInv t ≤ (s : WithTop ℝ) → D.phi s ≤ t) := by
              classical
              have hac : D.law ≪ volume.restrict D.I := withDensity_absolutelyContinuous _ _
              have h1 : ∀ᵐ s ∂D.law, s ∈ D.I :=
                hac.ae_le (ae_restrict_mem D.I_interval.measurableSet)
              have h2 : ∀ᵐ s ∂D.law, s ≠ sInf {v | v ∈ D.I ∧ t ≤ D.phi v} :=
                hac.ae_le (Measure.ae_ne _ _)
              have hcdf : ∀ v, D.cdf v ≤ 1 := fun v => measureReal_le_one
              have hle : ∀ v ∈ D.I, D.phi v ≤ v := by
                intro v hv
                unfold ValueDist.phi
                have : 0 ≤ (1 - D.cdf v) / D.f v := div_nonneg (by linarith [hcdf v]) (D.f_pos v hv).le
                linarith
              have hbdd : BddBelow {v | v ∈ D.I ∧ t ≤ D.phi v} :=
                ⟨t, fun v hv => hv.2.trans (hle v hv.1)⟩
              filter_upwards [h1, h2] with s hs hne
              by_cases hN : {v | v ∈ D.I ∧ t ≤ D.phi v}.Nonempty
              · have hp : D.phiInv t = ((sInf {v | v ∈ D.I ∧ t ≤ D.phi v} : ℝ) : WithTop ℝ) := by
                  unfold ValueDist.phiInv; rw [if_pos hN]
                rw [hp, WithTop.coe_le_coe]
                constructor
                · intro hle'
                  have hlt : sInf {v | v ∈ D.I ∧ t ≤ D.phi v} < s := lt_of_le_of_ne hle' (Ne.symm hne)
                  obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt hN hlt
                  exact hr.2.trans (hreg hr.1 hs hrs.le)
                · intro hnle
                  by_contra hcon
                  exact hnle (csInf_le hbdd ⟨hs, (not_le.1 hcon).le⟩)
              · have hp : D.phiInv t = ⊤ := by
                  unfold ValueDist.phiInv; rw [if_neg hN]
                rw [hp]
                constructor
                · intro h
                  exact absurd h (by simp)
                · intro _
                  by_contra hcon
                  exact hN ⟨s, hs, (not_le.1 hcon).le⟩

            have upd (μ : α → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] (x : α) :
                MeasurePreserving (fun z : (α → ℝ) × ℝ => Function.update z.1 x z.2)
                  ((Measure.pi μ).prod (μ x)) (Measure.pi μ) := by
              have hm : Measurable (fun z : (α → ℝ) × ℝ => Function.update z.1 x z.2) := by
                refine measurable_pi_lambda _ (fun i => ?_)
                by_cases hi : i = x
                · subst hi; simpa using measurable_snd
                · simp only [Function.update_of_ne hi]
                  exact (measurable_pi_apply i).comp measurable_fst
              refine ⟨hm, ?_⟩
              symm
              apply Measure.pi_eq
              intro s hs
              rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
              have : (fun z : (α → ℝ) × ℝ => Function.update z.1 x z.2) ⁻¹' (Set.univ.pi s) =
                  (Set.univ.pi (Function.update s x Set.univ)) ×ˢ (s x) := by
                ext z
                simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
                constructor
                · intro h
                  refine ⟨fun i => ?_, by simpa using h x⟩
                  by_cases hi : i = x
                  · subst hi; simp
                  · simpa [Function.update_of_ne hi] using h i
                · rintro ⟨h1, h2⟩ i
                  by_cases hi : i = x
                  · subst hi; simpa using h2
                  · simpa [Function.update_of_ne hi] using h1 i
              rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
                ← Finset.mul_prod_erase (a := x) Finset.univ (fun i => μ i (s i)) (Finset.mem_univ x)]
              have h2 : ∏ i ∈ Finset.univ.erase x, μ i (Function.update s x Set.univ i) =
                  ∏ i ∈ Finset.univ.erase x, μ i (s i) := by
                refine Finset.prod_congr rfl (fun i hi => ?_)
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
              rw [h2]
              simp [mul_comm]

            have step (μ : α → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] (x : α)
                (S : ℝ → Prop) (hS : MeasurableSet {t | S t}) (h : ℝ → ℝ) (hh : Measurable h)
                (F0 F1 : (α → ℝ) → ℝ) (hF0 : Integrable F0 (Measure.pi μ)) (hF1 : Integrable F1 (Measure.pi μ))
                (hi0 : ∀ v t, F0 (Function.update v x t) = F0 v)
                (hi1 : ∀ v t, F1 (Function.update v x t) = F1 v)
                (T0 m : ℝ) (hT0 : 0 ≤ T0)
                (hae : ∀ᵐ t ∂(μ x), (S t → T0 ≤ h t) ∧ (¬ S t → h t ≤ T0))
                (hint : Integrable (fun t => max (h t) 0) (μ x))
                (hm1 : m ≤ T0 + ∫ v, F1 v ∂(Measure.pi μ)) (hm0 : m ≤ ∫ v, F0 v ∂(Measure.pi μ))
                (F : (α → ℝ) → ℝ) (hF : ∀ v, (S (v x) → F v = h (v x) + F1 v) ∧ (¬ S (v x) → F v = F0 v)) :
                Integrable F (Measure.pi μ) ∧
                  (∫ t, max (h t - T0) 0 ∂(μ x)) + m ≤ ∫ v, F v ∂(Measure.pi μ) := by
              classical
              have hFeq : F = fun v => (if S (v x) then h (v x) else 0) + (if S (v x) then F1 v else F0 v) := by
                funext v
                by_cases hs : S (v x)
                · simp [hs, (hF v).1 hs]
                · simp [hs, (hF v).2 hs]
              have hev : MeasurePreserving (fun v : α → ℝ => v x) (Measure.pi μ) (μ x) :=
                measurePreserving_eval μ x
              have hSv : MeasurableSet {v : α → ℝ | S (v x)} := (measurable_pi_apply x) hS
              have hI1 : Integrable (fun t => if S t then h t else 0) (μ x) := by
                refine hint.mono' (Measurable.ite hS hh measurable_const).aestronglyMeasurable ?_
                filter_upwards [hae] with t ht
                by_cases hs : S t
                · have := ht.1 hs
                  simp only [hs, if_true, Real.norm_eq_abs]
                  rw [abs_of_nonneg (hT0.trans this)]
                  exact le_max_left _ _
                · simp [hs]
              have hI2 : Integrable (fun v : α → ℝ => if S (v x) then F1 v else F0 v) (Measure.pi μ) := by
                have := Integrable.piecewise hSv hF1.integrableOn hF0.integrableOn
                exact this
              have hI1' : Integrable (fun v : α → ℝ => if S (v x) then h (v x) else 0) (Measure.pi μ) :=
                hev.integrable_comp_of_integrable hI1
              have hFI : Integrable F (Measure.pi μ) := by rw [hFeq]; exact hI1'.add hI2
              refine ⟨hFI, ?_⟩
              have hup := upd μ x
              have e1 : ∫ v, F v ∂(Measure.pi μ) =
                  ∫ z, F (Function.update z.1 x z.2) ∂((Measure.pi μ).prod (μ x)) := by
                have hq := integral_map (μ := (Measure.pi μ).prod (μ x)) hup.measurable.aemeasurable (f := F)
                  (by rw [hup.map_eq]; exact hFI.aestronglyMeasurable)
                rw [hup.map_eq] at hq
                exact hq
              have hFI2 : Integrable (fun z : (α → ℝ) × ℝ => F (Function.update z.1 x z.2))
                  ((Measure.pi μ).prod (μ x)) := hup.integrable_comp_of_integrable hFI
              rw [e1, integral_prod_symm _ hFI2]
              have hmm : Integrable (fun t => max (h t - T0) 0) (μ x) := by
                refine hint.mono' ((hh.sub_const _).max measurable_const).aestronglyMeasurable ?_
                refine Filter.Eventually.of_forall (fun t => ?_)
                rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                exact max_le_max (by linarith) le_rfl
              have e2 : (∫ t, max (h t - T0) 0 ∂(μ x)) + m = ∫ t, (max (h t - T0) 0 + m) ∂(μ x) := by
                rw [integral_add hmm (integrable_const _)]; simp
              rw [e2]
              refine integral_mono_ae (hmm.add (integrable_const _)) hFI2.integral_prod_right ?_
              filter_upwards [hae] with t ht
              by_cases hs : S t
              · have : ∀ v : α → ℝ, F (Function.update v x t) = h t + F1 v := by
                  intro v
                  have := (hF (Function.update v x t)).1 (by simpa using hs)
                  rw [this, hi1]; simp
                simp only [this]
                rw [integral_add (integrable_const _) hF1]
                have h3 := ht.1 hs
                simp
                rw [max_eq_left (by linarith)]
                linarith
              · have : ∀ v : α → ℝ, F (Function.update v x t) = F0 v := by
                  intro v
                  have := (hF (Function.update v x t)).2 (by simpa using hs)
                  rw [this, hi0]
                simp only [this]
                have h3 := ht.2 hs
                rw [max_eq_right (by linarith)]
                linarith

            have inner (owner : α → Fin n) (D : α → ValueDist) (feas : Finset α → Prop)
                (T : Finset α → α → ℝ) (hdown : ∀ S S', feas S → S' ⊆ S → feas S')
                (hU : IsUnitDemand feas owner) (Λ : Finset α → ℝ) (E : Finset α → α → ℝ)
                (hT : ∀ A x, x ∉ A → feas (insert x A) → T A x = Λ (insert x A) - Λ A)
                (hT0 : ∀ A x, x ∉ A → feas (insert x A) → 0 ≤ T A x)
                (hEz : ∀ A x, x ∈ A ∨ ¬ feas (insert x A) → E A x = 0)
                (hEv : ∀ A A' x, A ⊆ A' → x ∉ A' → feas (insert x A') →
                  E A' x ≤ ∫ t, max ((D x).phi t - T A x) 0 ∂(D x).law)
                (hint : ∀ x, feas {x} → Integrable (fun t => max ((D x).phi t) 0) (D x).law)
                (hprice : ∀ A x, feas (insert x A) → x ∉ A → ∀ᵐ (t : ℝ) ∂(D x).law,
                  (price D feas T A x ≤ (t : WithTop ℝ) → T A x ≤ (D x).phi t) ∧
                  (¬ price D feas T A x ≤ (t : WithTop ℝ) → (D x).phi t ≤ T A x))
                (A U : Finset α) (i : Fin n) (hUi : ∀ y ∈ U, i < owner y) (hAi : ∀ y ∈ A, owner y < i)
                (F0 : (α → ℝ) → ℝ) (F1 : α → (α → ℝ) → ℝ)
                (hF0 : Integrable F0 (prior D)) (hi0 : ∀ y, y ∉ U → ∀ v t, F0 (Function.update v y t) = F0 v)
                (hb0 : ∀ c, (∀ A', feas A' → A ⊆ A' → A' ⊆ A ∪ U → c ≤ Λ A' - Λ A + ∑ x ∈ U, E A' x) →
                  c ≤ ∫ v, F0 v ∂(prior D))
                (hF1 : ∀ z, feas (insert z A) → owner z = i → Integrable (F1 z) (prior D))
                (hi1 : ∀ z, feas (insert z A) → owner z = i →
                  ∀ y, y ∉ U → ∀ v t, F1 z (Function.update v y t) = F1 z v)
                (hb1 : ∀ z, feas (insert z A) → owner z = i →
                  ∀ c, (∀ A', feas A' → insert z A ⊆ A' → A' ⊆ insert z A ∪ U →
                    c ≤ Λ A' - Λ (insert z A) + ∑ x ∈ U, E A' x) → c ≤ ∫ v, F1 z v ∂(prior D))
                (q : (α → ℝ) → α → Bool)
                (hq : ∀ v x, q v x = true ↔ price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ))
                (L : List α) (hL : L.Nodup) (hLi : ∀ y ∈ L, owner y = i) :
                Integrable (fun v => (L.find? (q v)).elim (F0 v) (fun x => (D x).phi (v x) + F1 x v)) (prior D) ∧
                (∀ y, y ∉ U → y ∉ L → ∀ v t,
                  ((L.find? (q (Function.update v y t))).elim (F0 (Function.update v y t))
                    (fun x => (D x).phi ((Function.update v y t) x) + F1 x (Function.update v y t))) =
                  ((L.find? (q v)).elim (F0 v) (fun x => (D x).phi (v x) + F1 x v))) ∧
                ∀ c, (∀ A', feas A' → A ⊆ A' → A' ⊆ A ∪ (U ∪ L.toFinset) →
                    c ≤ Λ A' - Λ A + ∑ x ∈ U ∪ L.toFinset, E A' x) →
                  c ≤ ∫ v, (L.find? (q v)).elim (F0 v) (fun x => (D x).phi (v x) + F1 x v) ∂(prior D) := by
              classical
              induction L with
              | nil =>
                refine ⟨by simpa using hF0, ?_, ?_⟩
                · intro y hy _ v t; simpa using hi0 y hy v t
                · intro c hc; simp at hc ⊢; exact hb0 c hc
              | cons x L ih =>
                obtain ⟨hxL, hL'⟩ := List.nodup_cons.1 hL
                obtain ⟨ihI, ihinv, ihb⟩ := ih hL' (fun y hy => hLi y (List.mem_cons_of_mem _ hy))
                have hxi : owner x = i := hLi x List.mem_cons_self
                have hxU : x ∉ U := fun h => by have := hUi x h; rw [hxi] at this; exact lt_irrefl _ this
                have hxA : x ∉ A := fun h => by have := hAi x h; rw [hxi] at this; exact lt_irrefl _ this
                have hxUL : x ∉ U ∪ L.toFinset := by simp [hxU, hxL]
                have hset : U ∪ (x :: L).toFinset = insert x (U ∪ L.toFinset) := by
                  rw [List.toFinset_cons, Finset.union_insert]
                by_cases hf : feas (insert x A)
                · have hF : ∀ v, (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ) →
                      ((x :: L).find? (q v)).elim (F0 v) (fun x => (D x).phi (v x) + F1 x v) =
                        (D x).phi (v x) + F1 x v) ∧ (¬ price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ) →
                      ((x :: L).find? (q v)).elim (F0 v) (fun x => (D x).phi (v x) + F1 x v) =
                        (L.find? (q v)).elim (F0 v) (fun x => (D x).phi (v x) + F1 x v)) := by
                    intro v
                    constructor
                    · intro h
                      rw [List.find?_cons_of_pos ((hq v x).2 h)]; rfl
                    · intro h
                      rw [List.find?_cons_of_neg (fun h' => h ((hq v x).1 h'))]
                  have hmeas : MeasurableSet {t : ℝ | price D feas T A x ≤ (t : WithTop ℝ)} := by
                    have hgen : ∀ p : WithTop ℝ, MeasurableSet {t : ℝ | p ≤ (t : WithTop ℝ)} := by
                      intro p
                      induction p using WithTop.recTopCoe with
                      | top =>
                        have : {t : ℝ | (⊤ : WithTop ℝ) ≤ (t : WithTop ℝ)} = ∅ := by
                          ext t; simp
                        rw [this]; exact MeasurableSet.empty
                      | coe r =>
                        have : {t : ℝ | (r : WithTop ℝ) ≤ (t : WithTop ℝ)} = Set.Ici r := by
                          ext t; simp
                        rw [this]; exact measurableSet_Ici
                    exact hgen _
                  have hstep := fun m => step (fun x => (D x).law) x
                    (fun t => price D feas T A x ≤ (t : WithTop ℝ)) hmeas (D x).phi (D x).measurable_phi
                    (fun v => (L.find? (q v)).elim (F0 v) (fun x => (D x).phi (v x) + F1 x v)) (F1 x)
                    ihI (hF1 x hf hxi) (ihinv x hxU hxL) (hi1 x hf hxi x hxU) (T A x) m (hT0 A x hxA hf)
                    (hprice A x hf hxA) (hint x (hdown _ _ hf (by simp)))
                  have he0 : 0 ≤ ∫ t, max ((D x).phi t - T A x) 0 ∂(D x).law :=
                    integral_nonneg (fun t => le_max_right _ _)
                  refine ⟨?_, ?_, ?_⟩
                  · exact (hstep (min (T A x + ∫ v, F1 x v ∂(prior D)) (∫ v, (L.find? (q v)).elim (F0 v) (fun x => (D x).phi (v x) + F1 x v) ∂(prior D))) (min_le_left _ _) (min_le_right _ _) _ hF).1
                  · intro y hyU hyL v t
                    have hyx : x ≠ y := fun h => hyL (h ▸ List.mem_cons_self)
                    have hyL' : y ∉ L := fun h => hyL (List.mem_cons_of_mem _ h)
                    have hvx : (Function.update v y t) x = v x := Function.update_of_ne hyx _ _
                    by_cases hp : price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ)
                    · rw [(hF v).1 hp, (hF (Function.update v y t)).1 (by rw [hvx]; exact hp), hvx,
                        hi1 x hf hxi y hyU]
                    · rw [(hF v).2 hp, (hF (Function.update v y t)).2 (by rw [hvx]; exact hp),
                        ihinv y hyU hyL']
                  · intro c hc
                    have := (hstep (c - ∫ t, max ((D x).phi t - T A x) 0 ∂(D x).law) ?_ ?_ _ hF).2
                    · have h3 : (∫ t, max ((D x).phi t - T A x) 0 ∂(D x).law) +
                        (c - ∫ t, max ((D x).phi t - T A x) 0 ∂(D x).law) = c := by ring
                      rw [h3] at this; exact this
                    · have := hb1 x hf hxi (c - (∫ t, max ((D x).phi t - T A x) 0 ∂(D x).law) - T A x) ?_
                      · change _ ≤ T A x + ∫ v, F1 x v ∂(prior D)
                        linarith
                      · intro A' hA' hsub hsup
                        have hxA' : x ∈ A' := hsub (Finset.mem_insert_self _ _)
                        have h4 := hc A' hA' ((Finset.subset_insert _ _).trans hsub)
                          (by
                            rw [hset]; intro y hy
                            have h := hsup hy
                            rw [Finset.mem_union, Finset.mem_insert] at h
                            rw [Finset.mem_union, Finset.mem_insert, Finset.mem_union]
                            rcases h with (h | h) | h
                            · exact Or.inr (Or.inl h)
                            · exact Or.inl h
                            · exact Or.inr (Or.inr (Or.inl h)))
                        have h5 : ∑ y ∈ U ∪ (x :: L).toFinset, E A' y = ∑ y ∈ U, E A' y := by
                          symm
                          apply Finset.sum_subset Finset.subset_union_left
                          intro y hy hyU
                          by_cases hyA' : y ∈ A'
                          · exact hEz _ _ (Or.inl hyA')
                          refine hEz _ _ (Or.inr (fun hfe => ?_))
                          have hyL : y ∈ x :: L := List.mem_toFinset.1 ((Finset.mem_union.1 hy).resolve_left hyU)
                          have := hU _ hfe i
                          have hlt : 1 < ((insert y A').filter (fun x => owner x = i)).card := by
                            rw [Finset.one_lt_card]
                            exact ⟨x, by simp [hxA', hxi], y, by simp [hLi y hyL],
                              fun h => hyA' (h ▸ hxA')⟩
                          omega
                        rw [h5] at h4
                        have h6 := hT A x hxA hf
                        linarith
                    · refine ihb _ ?_
                      intro A' hA' hsub hsup
                      have h4 := hc A' hA' hsub
                        (by rw [hset]; exact hsup.trans (Finset.union_subset_union_right (Finset.subset_insert _ _)))
                      rw [hset, Finset.sum_insert hxUL] at h4
                      have hxA' : x ∉ A' := fun h => by
                        have := hsup h
                        simp [hxA, hxU, hxL] at this
                      have h5 : E A' x ≤ ∫ t, max ((D x).phi t - T A x) 0 ∂(D x).law := by
                        by_cases hfe : feas (insert x A')
                        · exact hEv A A' x hsub hxA' hfe
                        · rw [hEz _ _ (Or.inr hfe)]; exact he0
                      linarith
                · have hpt : price D feas T A x = ⊤ := by unfold price; rw [if_neg hf]
                  have hfind : ∀ v, (x :: L).find? (q v) = L.find? (q v) := by
                    intro v
                    refine List.find?_cons_of_neg (fun h => ?_)
                    have := (hq v x).1 h
                    rw [hpt] at this
                    simp at this
                  simp only [hfind]
                  refine ⟨ihI, fun y hyU hyL => ihinv y hyU (fun h => hyL (List.mem_cons_of_mem _ h)), ?_⟩
                  intro c hc
                  apply ihb
                  intro A' hA' hsub hsup
                  have h4 := hc A' hA' hsub
                        (by rw [hset]; exact hsup.trans (Finset.union_subset_union_right (Finset.subset_insert _ _)))
                  rw [hset, Finset.sum_insert hxUL, hEz A' x (Or.inr (fun hfe => hf (hdown _ _ hfe
                    (Finset.insert_subset_insert _ hsub))))] at h4
                  linarith

            have game (owner : α → Fin n) (D : α → ValueDist) (feas : Finset α → Prop)
                (T : Finset α → α → ℝ) (hdown : ∀ S S', feas S → S' ⊆ S → feas S') (hemp : feas ∅)
                (hU : IsUnitDemand feas owner) (Λ : Finset α → ℝ) (E : Finset α → α → ℝ)
                (hT : ∀ A x, x ∉ A → feas (insert x A) → T A x = Λ (insert x A) - Λ A)
                (hT0 : ∀ A x, x ∉ A → feas (insert x A) → 0 ≤ T A x)
                (hEz : ∀ A x, x ∈ A ∨ ¬ feas (insert x A) → E A x = 0)
                (hEv : ∀ A A' x, A ⊆ A' → x ∉ A' → feas (insert x A') →
                  E A' x ≤ ∫ t, max ((D x).phi t - T A x) 0 ∂(D x).law)
                (hint : ∀ x, feas {x} → Integrable (fun t => max ((D x).phi t) 0) (D x).law)
                (hprice : ∀ A x, feas (insert x A) → x ∉ A → ∀ᵐ (t : ℝ) ∂(D x).law,
                  (price D feas T A x ≤ (t : WithTop ℝ) → T A x ≤ (D x).phi t) ∧
                  (¬ price D feas T A x ≤ (t : WithTop ℝ) → (D x).phi t ≤ T A x))
                (c : ℝ) (hc : ∀ A, feas A → c ≤ Λ A - Λ ∅ + ∑ x, E A x) :
                c ≤ copiesVirtualSurplus D feas T owner := by
              classical
              obtain ⟨gain, hg0, hgs⟩ : ∃ gain : ℕ → Finset α → (α → ℝ) → ℝ,
                  (∀ A v, gain 0 A v = 0) ∧ ∀ m A v (h : n - (m + 1) < n), gain (m + 1) A v =
                    (copiesChoice D feas T owner A ⟨n - (m + 1), h⟩ v).elim (gain m A v)
                      (fun x => (D x).phi (v x) + gain m (insert x A) v) := by
                refine ⟨fun m => Nat.rec (motive := fun _ => Finset α → (α → ℝ) → ℝ) (fun _ _ => 0)
                  (fun m ih A v => if h : n - (m + 1) < n then
                    (copiesChoice D feas T owner A ⟨n - (m + 1), h⟩ v).elim (ih A v)
                      (fun x => (D x).phi (v x) + ih (insert x A) v) else 0) m, fun A v => rfl, ?_⟩
                intro m A v h
                simp only [h, dif_pos]
              have hperm : ∀ A i, (advGroupOrder D feas T owner A i).Perm
                  (Finset.univ.filter (fun x => owner x = i)).toList := by
                intro A i
                unfold advGroupOrder sortGroup
                exact List.perm_insertionSort _ _
              have hnd : ∀ A i, (advGroupOrder D feas T owner A i).Nodup := fun A i =>
                (hperm A i).nodup_iff.2 (Finset.nodup_toList _)
              have hmem : ∀ A i x, x ∈ advGroupOrder D feas T owner A i ↔ owner x = i := by
                intro A i x; rw [(hperm A i).mem_iff]; simp
              have key : ∀ m, m ≤ n → ∀ A, feas A → (∀ y ∈ A, (owner y : ℕ) < n - m) →
                  Integrable (gain m A) (prior D) ∧
                  (∀ y, y ∉ Finset.univ.filter (fun y => n - m ≤ (owner y : ℕ)) →
                    ∀ v t, gain m A (Function.update v y t) = gain m A v) ∧
                  ∀ c, (∀ A', feas A' → A ⊆ A' →
                      A' ⊆ A ∪ Finset.univ.filter (fun y => n - m ≤ (owner y : ℕ)) →
                      c ≤ Λ A' - Λ A + ∑ x ∈ Finset.univ.filter (fun y => n - m ≤ (owner y : ℕ)), E A' x) →
                    c ≤ ∫ v, gain m A v ∂(prior D) := by
                intro m
                induction m with
                | zero =>
                  intro _ A hA _
                  have hz : gain 0 A = fun _ => 0 := funext (hg0 A)
                  rw [hz]
                  refine ⟨integrable_zero _ _ _, fun _ _ _ _ => rfl, ?_⟩
                  intro c hc
                  have := hc A hA (Finset.Subset.refl _) Finset.subset_union_left
                  rw [Finset.sum_eq_zero] at this
                  · simpa using this
                  · intro x hx
                    simp at hx
                    exact absurd (owner x).2 (by omega)
                | succ m ih =>
                  intro hm A hA hAo
                  have hlt : n - (m + 1) < n := by omega
                  have hU' : Finset.univ.filter (fun y => n - (m + 1) ≤ (owner y : ℕ)) =
                      Finset.univ.filter (fun y => n - m ≤ (owner y : ℕ)) ∪
                        (advGroupOrder D feas T owner A ⟨n - (m + 1), hlt⟩).toFinset := by
                    ext y
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                      List.mem_toFinset, hmem, Fin.ext_iff]
                    omega
                  have hin := inner owner D feas T hdown hU Λ E hT hT0 hEz hEv hint hprice A
                    (Finset.univ.filter (fun y => n - m ≤ (owner y : ℕ))) ⟨n - (m + 1), hlt⟩
                    (by intro y hy; simp at hy; rw [Fin.lt_def]; simp; omega)
                    (by intro y hy; rw [Fin.lt_def]; exact hAo y hy)
                    (gain m A) (fun z => gain m (insert z A))
                  have ih0 := ih (by omega) A hA (fun y hy => by have := hAo y hy; omega)
                  have ih1 : ∀ z, feas (insert z A) → owner z = ⟨n - (m + 1), hlt⟩ → _ := fun z hz ho =>
                    ih (by omega) (insert z A) hz (by
                      intro y hy
                      rcases Finset.mem_insert.1 hy with rfl | hy
                      · rw [ho]; simp; omega
                      · have := hAo y hy; omega)
                  have hin2 := hin ih0.1 ih0.2.1 ih0.2.2 (fun z hz ho => (ih1 z hz ho).1)
                    (fun z hz ho => (ih1 z hz ho).2.1) (fun z hz ho => (ih1 z hz ho).2.2)
                    (fun v x => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ)))
                    (fun v x => by simp) (advGroupOrder D feas T owner A ⟨n - (m + 1), hlt⟩) (hnd _ _)
                    (fun y hy => (hmem _ _ _).1 hy)
                  have hgeq : gain (m + 1) A = fun v =>
                      ((advGroupOrder D feas T owner A ⟨n - (m + 1), hlt⟩).find?
                        (fun x => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ)))).elim (gain m A v)
                      (fun x => (D x).phi (v x) + gain m (insert x A) v) := by
                    funext v
                    rw [hgs m A v hlt]
                    unfold copiesChoice
                    congr!
                  rw [hgeq, hU']
                  refine ⟨hin2.1, ?_, hin2.2.2⟩
                  intro y hy v t
                  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hy
                  exact hin2.2.1 y hy.1 hy.2 v t
              have hst : ∀ v k, k ≤ n → (∀ y ∈ copiesStage D feas T owner v k, (owner y : ℕ) < k) ∧
                  ∑ x ∈ copiesStage D feas T owner v k, (D x).phi (v x) +
                    gain (n - k) (copiesStage D feas T owner v k) v = gain n ∅ v := by
                intro v k
                induction k with
                | zero => intro _; simp [copiesStage]
                | succ k ih =>
                  intro hk
                  obtain ⟨ih1, ih2⟩ := ih (by omega)
                  have hkn : k < n := by omega
                  have e1 : n - k = (n - (k + 1)) + 1 := by omega
                  have e2 : n - ((n - (k + 1)) + 1) = k := by omega
                  have hlt : n - ((n - (k + 1)) + 1) < n := by omega
                  have hi : (⟨n - ((n - (k + 1)) + 1), hlt⟩ : Fin n) = ⟨k, hkn⟩ := Fin.ext e2
                  rw [e1, hgs _ _ _ hlt, hi] at ih2
                  rcases hch : copiesChoice D feas T owner (copiesStage D feas T owner v k) ⟨k, hkn⟩ v with _ | x
                  · have hs : copiesStage D feas T owner v (k + 1) = copiesStage D feas T owner v k := by
                      rw [copiesStage]; simp [hkn, hch]
                    rw [hch] at ih2
                    rw [hs]
                    exact ⟨fun y hy => by have := ih1 y hy; omega, by simpa using ih2⟩
                  · have hs : copiesStage D feas T owner v (k + 1) =
                        insert x (copiesStage D feas T owner v k) := by
                      rw [copiesStage]; simp [hkn, hch]
                    rw [hch] at ih2
                    have hox : owner x = ⟨k, hkn⟩ := by
                      unfold copiesChoice at hch
                      exact (hmem _ _ _).1 (List.mem_of_find?_eq_some hch)
                    have hxn : x ∉ copiesStage D feas T owner v k := by
                      intro h
                      have := ih1 x h
                      rw [hox] at this; simp at this
                    rw [hs]
                    refine ⟨?_, ?_⟩
                    · intro y hy
                      rcases Finset.mem_insert.1 hy with rfl | hy
                      · rw [hox]; simp
                      · have := ih1 y hy; omega
                    · rw [Finset.sum_insert hxn]
                      rw [← ih2, Option.elim_some]
                      ring
              have hfin : copiesVirtualSurplus D feas T owner = ∫ v, gain n ∅ v ∂(prior D) := by
                unfold copiesVirtualSurplus copiesAlloc
                congr 1
                funext v
                have := (hst v n le_rfl).2
                rw [Nat.sub_self, hg0] at this
                linarith
              rw [hfin]
              refine (key n le_rfl ∅ hemp (by simp)).2.2 c ?_
              intro A' hA' _ _
              have : Finset.univ.filter (fun y => n - n ≤ (owner y : ℕ)) = (Finset.univ : Finset α) := by
                ext y; simp
              rw [this]
              exact hc A' hA'

            have gnn (owner : α → Fin n) (D : α → ValueDist) (feas : Finset α → Prop)
                (T : Finset α → α → ℝ)
                (hT0 : ∀ A x, x ∉ A → feas (insert x A) → 0 ≤ T A x)
                (hprice : ∀ A x, feas (insert x A) → x ∉ A → ∀ᵐ (t : ℝ) ∂(D x).law,
                  (price D feas T A x ≤ (t : WithTop ℝ) → T A x ≤ (D x).phi t) ∧
                  (¬ price D feas T A x ≤ (t : WithTop ℝ) → (D x).phi t ≤ T A x)) :
                0 ≤ copiesVirtualSurplus D feas T owner := by
              classical
              unfold copiesVirtualSurplus copiesAlloc
              apply integral_nonneg_of_ae
              have h1 : ∀ᵐ v ∂(prior D), ∀ A x, feas (insert x A) → x ∉ A →
                  (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ) → T A x ≤ (D x).phi (v x)) := by
                rw [ae_all_iff]; intro A
                rw [ae_all_iff]; intro x
                by_cases hf : feas (insert x A)
                swap
                · exact Filter.Eventually.of_forall (fun v h => absurd h hf)
                by_cases hx : x ∉ A
                swap
                · exact Filter.Eventually.of_forall (fun v _ h => absurd h hx)
                have hev : MeasurePreserving (fun v : α → ℝ => v x) (prior D) (D x).law :=
                  measurePreserving_eval (fun x => (D x).law) x
                filter_upwards [hev.quasiMeasurePreserving.ae (hprice A x hf hx)] with v hv _ _
                exact hv.1
              filter_upwards [h1] with v hv
              refine Finset.sum_nonneg ?_
              have : ∀ k, k ≤ n → ∀ y ∈ copiesStage D feas T owner v k, (owner y : ℕ) < k ∧
                  0 ≤ (D y).phi (v y) := by
                intro k
                induction k with
                | zero => intro _ y hy; simp [copiesStage] at hy
                | succ k ih =>
                  intro hk y hy
                  have ih1 := ih (by omega)
                  have hkn : k < n := by omega
                  rcases hch : copiesChoice D feas T owner (copiesStage D feas T owner v k) ⟨k, hkn⟩ v with _ | x
                  · have hs : copiesStage D feas T owner v (k + 1) = copiesStage D feas T owner v k := by
                      rw [copiesStage]; simp [hkn, hch]
                    rw [hs] at hy
                    exact ⟨by have := (ih1 y hy).1; omega, (ih1 y hy).2⟩
                  · have hs : copiesStage D feas T owner v (k + 1) =
                        insert x (copiesStage D feas T owner v k) := by
                      rw [copiesStage]; simp [hkn, hch]
                    unfold copiesChoice at hch
                    have hox : owner x = ⟨k, hkn⟩ := by
                      have := List.mem_of_find?_eq_some hch
                      unfold advGroupOrder sortGroup at this
                      rw [(List.perm_insertionSort _ _).mem_iff] at this
                      simpa using this
                    have hxn : x ∉ copiesStage D feas T owner v k := by
                      intro h
                      have := (ih1 x h).1
                      rw [hox] at this; simp at this
                    rw [hs] at hy
                    rcases Finset.mem_insert.1 hy with rfl | hy
                    · refine ⟨by rw [hox]; simp, ?_⟩
                      have hp := List.find?_some hch
                      have hp : price D feas T (copiesStage D feas T owner v k) y ≤ ((v y : ℝ) : WithTop ℝ) := by
                        simpa using hp
                      have hf : feas (insert y (copiesStage D feas T owner v k)) := by
                        by_contra hcon
                        unfold price at hp
                        rw [if_neg hcon] at hp
                        simp at hp
                      exact (hT0 _ _ hxn hf).trans (hv _ _ hf hxn hp)
                    · exact ⟨by have := (ih1 y hy).1; omega, (ih1 y hy).2⟩
              exact fun y hy => (this n le_rfl y hy).2

            have core (owner : α → Fin n) (D : α → ValueDist) (hreg : ∀ x, (D x).Regular)
                (p : ℕ) (hp : 0 < p) (M : Fin p → Matroid α) (hE : ∀ j, (M j).E = Set.univ)
                (feas : Finset α → Prop) (hfeas : ∀ S, feas S ↔ ∀ j, (M j).Indep (↑S : Set α))
                (hU : IsUnitDemand feas owner)
                (Bf : (α → ℝ) → Finset α) (Rf : Fin p → Finset α → (α → ℝ) → Finset α)
                (hBm : ∀ S, MeasurableSet {w | Bf w = S}) (hRm : ∀ j A S, MeasurableSet {w | Rf j A w = S})
                (hBi : ∀ w, feas (Bf w))
                (hBmax : ∀ w, (∀ x, 0 ≤ w x) → ∀ S, feas S →
                  MatroidProphetKW.Single.wt w S ≤ MatroidProphetKW.Single.wt w (Bf w))
                (hR1 : ∀ (j : Fin p) (A : Finset α) (w : α → ℝ), (M j).Indep (↑A : Set α) →
                  Rf j A w ⊆ Bf w \ A ∧ (M j).Indep (↑(A ∪ Rf j A w) : Set α))
                (hR2 : ∀ (j : Fin p) (A : Finset α) (w : α → ℝ), (∀ x, 0 ≤ w x) → (M j).Indep (↑A : Set α) → ∀ R, R ⊆ Bf w \ A →
                  (M j).Indep (↑(A ∪ R) : Set α) →
                  MatroidProphetKW.Single.wt w R ≤ MatroidProphetKW.Single.wt w (Rf j A w))
                (optf : (α → ℝ) → ℝ)
                (hopt : ∀ w, optf w = MatroidProphetKW.Single.wt (fun x => max (w x) 0)
                  (Bf (fun x => max (w x) 0)))
                (T : Finset α → α → ℝ)
                (hT : ∀ A x, T A x = ∑ j, 1 / (2 * (p : ℝ)) *
                  ∫ w', (MatroidProphetKW.Single.wt w' (Rf j A w') -
                    MatroidProphetKW.Single.wt w' (Rf j (insert x A) w'))
                    ∂(Measure.pi (fun x => (D x).wLaw))) :
                1 / (4 * (p : ℝ) - 2) * ∫ v, optf (fun x => (D x).phi (v x)) ∂(prior D) ≤
                  copiesVirtualSurplus D feas T owner := by
              classical
              have hP : (1 : ℝ) ≤ p := by exact_mod_cast hp
              have hdown : ∀ S S', feas S → S' ⊆ S → feas S' := by
                intro S S' hS hSS
                rw [hfeas] at hS ⊢
                exact fun j => (hS j).subset (by exact_mod_cast hSS)
              have hemp : feas ∅ := by rw [hfeas]; intro j; simp
              set ν : Measure (α → ℝ) := Measure.pi (fun x => (D x).wLaw) with hνdef
              have hcm : ∀ x, Measurable (fun t => max ((D x).phi t) 0) := fun x =>
                (D x).measurable_phi.max measurable_const
              have hΨm : Measurable (fun v : α → ℝ => fun x => max ((D x).phi (v x)) 0) :=
                measurable_pi_lambda _ (fun x => (hcm x).comp (measurable_pi_apply x))
              have hν : Measure.map (fun v : α → ℝ => fun x => max ((D x).phi (v x)) 0) (prior D) = ν := by
                rw [hνdef]
                unfold prior ValueDist.wLaw
                exact Measure.pi_map_pi (fun x => (hcm x).aemeasurable)
              have hν0 : ∀ᵐ w ∂ν, ∀ x, 0 ≤ w x := by
                rw [← hν]
                rw [ae_map_iff hΨm.aemeasurable]
                · exact Filter.Eventually.of_forall (fun v x => le_max_right _ _)
                · have : {w : α → ℝ | ∀ x, 0 ≤ w x} = ⋂ x, {w | 0 ≤ w x} := by ext; simp
                  rw [this]
                  exact MeasurableSet.iInter (fun x => measurableSet_le measurable_const (measurable_pi_apply x))
              have hwtm : ∀ S : Finset α, Measurable (fun w : α → ℝ => MatroidProphetKW.Single.wt w S) := by
                intro S
                unfold MatroidProphetKW.Single.wt
                exact Finset.measurable_sum _ (fun x _ => measurable_pi_apply x)
              have hselm : ∀ f : (α → ℝ) → Finset α, (∀ S, MeasurableSet {w | f w = S}) →
                  Measurable (fun w => MatroidProphetKW.Single.wt w (f w)) := by
                intro f hf
                have : (fun w => MatroidProphetKW.Single.wt w (f w)) =
                    fun w => ∑ S, if f w = S then MatroidProphetKW.Single.wt w S else 0 := by
                  funext w; simp
                rw [this]
                exact Finset.measurable_sum _ (fun S _ => Measurable.ite (hf S) (hwtm S) measurable_const)
              have hwtnn : ∀ (w : α → ℝ), (∀ x, 0 ≤ w x) → ∀ S, 0 ≤ MatroidProphetKW.Single.wt w S :=
                fun w hw S => Finset.sum_nonneg (fun x _ => hw x)
              have hwtmono : ∀ (w : α → ℝ), (∀ x, 0 ≤ w x) → ∀ S S' : Finset α, S ⊆ S' →
                  MatroidProphetKW.Single.wt w S ≤ MatroidProphetKW.Single.wt w S' :=
                fun w hw S S' h => Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)
              have hgmono : ∀ j A x w, (∀ x, 0 ≤ w x) → feas (insert x A) →
                  MatroidProphetKW.Single.wt w (Rf j (insert x A) w) ≤
                    MatroidProphetKW.Single.wt w (Rf j A w) := by
                intro j A x w hw hf
                have hi := (hfeas _).1 hf j
                have hA : (M j).Indep (↑A : Set α) := hi.subset (by simp)
                obtain ⟨h1, h2⟩ := hR1 j (insert x A) w hi
                exact hR2 j A w hw hA _
                  (h1.trans (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _)))
                  (h2.subset (Finset.coe_subset.2 (Finset.union_subset_union_left (Finset.subset_insert x A))))
              have hT0 : ∀ A x, x ∉ A → feas (insert x A) → 0 ≤ T A x := by
                intro A x _ hf
                rw [hT]
                refine Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) ?_)
                refine integral_nonneg_of_ae ?_
                filter_upwards [hν0] with w hw
                have := hgmono j A x w hw hf
                simp; linarith
              have hprice : ∀ A x, feas (insert x A) → x ∉ A → ∀ᵐ (t : ℝ) ∂(D x).law,
                  (price D feas T A x ≤ (t : WithTop ℝ) → T A x ≤ (D x).phi t) ∧
                  (¬ price D feas T A x ≤ (t : WithTop ℝ) → (D x).phi t ≤ T A x) := by
                intro A x hf hx
                have : price D feas T A x = (D x).phiInv (T A x) := by unfold price; rw [if_pos hf]
                rw [this]
                exact prc (D x) (hreg x) (T A x) (hT0 A x hx hf)
              have hBmeas := hselm Bf hBm
              have hlhs : ∫ v, optf (fun x => (D x).phi (v x)) ∂(prior D) =
                  ∫ w, MatroidProphetKW.Single.wt w (Bf w) ∂ν := by
                rw [← hν, integral_map hΨm.aemeasurable hBmeas.aestronglyMeasurable]
                simp only [hopt]
              rw [hlhs]
              have hevx : ∀ x, MeasurePreserving (fun w : α → ℝ => w x) ν (D x).wLaw := fun x =>
                measurePreserving_eval (fun x => (D x).wLaw) x
              have hBx : ∀ w x, x ∈ Bf w → feas {x} := fun w x hx =>
                hdown _ _ (hBi w) (by simpa using hx)
              by_cases hint : ∀ x, feas {x} → Integrable (fun t => max ((D x).phi t) 0) (D x).law
              swap
              · push Not at hint
                obtain ⟨x, hfx, hnx⟩ := hint
                have hz : ∫ w, MatroidProphetKW.Single.wt w (Bf w) ∂ν = 0 := by
                  apply integral_undef
                  intro hI
                  apply hnx
                  have h1 : Integrable (fun w : α → ℝ => w x) ν := by
                    refine hI.mono' (measurable_pi_apply x).aestronglyMeasurable ?_
                    filter_upwards [hν0] with w hw
                    rw [Real.norm_eq_abs, abs_of_nonneg (hw x)]
                    have := hBmax w hw {x} hfx
                    simpa [MatroidProphetKW.Single.wt] using this
                  have h2 : Integrable (fun t : ℝ => t) (D x).wLaw :=
                    ((hevx x).integrable_comp measurable_id.aestronglyMeasurable).1 h1
                  unfold ValueDist.wLaw at h2
                  exact (integrable_map_measure measurable_id.aestronglyMeasurable
                    (hcm x).aemeasurable).1 h2
                rw [hz, mul_zero]
                exact gnn owner D feas T hT0 hprice
              have hwx : ∀ x, feas {x} → Integrable (fun w : α → ℝ => w x) ν := by
                intro x hx
                have h2 : Integrable (fun t : ℝ => t) (D x).wLaw := by
                  unfold ValueDist.wLaw
                  exact (integrable_map_measure measurable_id.aestronglyMeasurable
                    (hcm x).aemeasurable).2 (hint x hx)
                exact (hevx x).integrable_comp_of_integrable h2
              have hdom : Integrable (fun w : α → ℝ => ∑ x ∈ Finset.univ.filter (fun x => feas {x}), w x) ν :=
                integrable_finsetSum _ (fun x hx => hwx x (by simpa using hx))
              have hsub : ∀ f : (α → ℝ) → Finset α, (∀ S, MeasurableSet {w | f w = S}) →
                  (∀ w, f w ⊆ Bf w) → Integrable (fun w => MatroidProphetKW.Single.wt w (f w)) ν := by
                intro f hf hfB
                refine hdom.mono' (hselm f hf).aestronglyMeasurable ?_
                filter_upwards [hν0] with w hw
                rw [Real.norm_eq_abs, abs_of_nonneg (hwtnn w hw _)]
                exact hwtmono w hw _ _ (fun x hx => by simpa using hBx w x (hfB w hx))
              have hBint := hsub Bf hBm (fun w => Finset.Subset.refl _)
              have hGint : ∀ j A, feas A → Integrable (fun w => MatroidProphetKW.Single.wt w (Rf j A w)) ν :=
                fun j A hA => hsub _ (hRm j A) (fun w => (hR1 j A w ((hfeas A).1 hA j)).1.trans
                  Finset.sdiff_subset)
              set Λ : Finset α → ℝ := fun A => - ∑ j, 1 / (2 * (p : ℝ)) *
                ∫ w, MatroidProphetKW.Single.wt w (Rf j A w) ∂ν with hΛ
              have hTΛ : ∀ A x, x ∉ A → feas (insert x A) → T A x = Λ (insert x A) - Λ A := by
                intro A x _ hf
                have hA := hdown _ _ hf (Finset.subset_insert x A)
                rw [hT, hΛ]
                simp only
                rw [neg_sub_neg, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [integral_sub (hGint j A hA) (hGint j _ hf)]; ring
              have hTmono : ∀ A A' x, A ⊆ A' → x ∉ A' → feas (insert x A') → T A x ≤ T A' x := by
                intro A A' x hAA hx hf
                have hfA : feas (insert x A) := hdown _ _ hf (Finset.insert_subset_insert _ hAA)
                rw [hT, hT]
                refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
                refine integral_mono_ae
                  ((hGint j A (hdown _ _ hfA (Finset.subset_insert x A))).sub (hGint j _ hfA))
                  ((hGint j A' (hdown _ _ hf (Finset.subset_insert x A'))).sub (hGint j _ hf)) ?_
                filter_upwards [hν0] with w hw
                have hi' := (hfeas _).1 hf j
                have hi := (hfeas _).1 hfA j
                have hA : (M j).Indep (↑A : Set α) := hi.subset (by simp)
                have hA' : (M j).Indep (↑A' : Set α) := hi'.subset (by simp)
                obtain ⟨a1, a2⟩ := hR1 j A w hA
                obtain ⟨b1, b2⟩ := hR1 j (insert x A') w hi'
                obtain ⟨R3, R4, c1, c2, c3, c4, c5⟩ := exch (M j) (hE j) (Bf w) A A' _ _ x hAA hx a1 a2 b1 b2
                have d1 := hR2 j A' w hw hA' R3 c1 c2
                have d2 := hR2 j (insert x A) w hw hi R4 c3 c4
                have d3 := c5 w
                linarith
              have htel : ∀ A V, Disjoint A V → feas (A ∪ V) → ∑ x ∈ V, T A x ≤ Λ (A ∪ V) - Λ A := by
                intro A V
                induction V using Finset.induction_on with
                | empty => intro _ _; simp
                | insert y V hy ih =>
                  intro hd hf
                  rw [Finset.disjoint_insert_right] at hd
                  have hun : A ∪ insert y V = insert y (A ∪ V) := Finset.union_insert _ _ _
                  rw [hun] at hf ⊢
                  have hyn : y ∉ A ∪ V := by simp [hd.1, hy]
                  have h1 := ih hd.2 (hdown _ _ hf (Finset.subset_insert _ _))
                  have h2 := hTmono A (A ∪ V) y Finset.subset_union_left hyn hf
                  rw [hTΛ (A ∪ V) y hyn hf] at h2
                  rw [Finset.sum_insert hy]
                  linarith
              have hΛ0 : ∀ A, Λ A ≤ 0 := by
                intro A
                rw [hΛ]
                simp only [neg_nonpos]
                refine Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) ?_)
                refine integral_nonneg_of_ae ?_
                filter_upwards [hν0] with w hw
                exact hwtnn w hw _
              have hmi : ∀ x c, 0 ≤ c → feas {x} → Integrable (fun w : α → ℝ => max (w x - c) 0) ν := by
                intro x c hc0 hx
                have hm : Measurable (fun w : α → ℝ => max (w x - c) 0) :=
                  ((measurable_pi_apply x : Measurable (fun w : α → ℝ => w x)).sub_const c).max measurable_const
                refine (hwx x hx).mono' hm.aestronglyMeasurable ?_
                filter_upwards [hν0] with w hw
                rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                exact max_le (by linarith) (hw x)
              have hmeq : ∀ x c, 0 ≤ c → ∫ w : α → ℝ, max (w x - c) 0 ∂ν =
                  ∫ t, max ((D x).phi t - c) 0 ∂(D x).law := by
                intro x c hc0
                have hm : Measurable (fun t : ℝ => max (t - c) 0) :=
                  (measurable_id.sub_const c).max measurable_const
                have e1 : ∫ t, max (t - c) 0 ∂(D x).wLaw = ∫ w : α → ℝ, max (w x - c) 0 ∂ν := by
                  rw [← (hevx x).map_eq, integral_map (hevx x).measurable.aemeasurable
                    hm.aestronglyMeasurable]
                rw [← e1]
                unfold ValueDist.wLaw
                rw [integral_map (hcm x).aemeasurable hm.aestronglyMeasurable]
                congr 1
                funext t
                rcases le_total ((D x).phi t) 0 with h | h
                · rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
                · rw [max_eq_left h]
              set e : Finset α → α → (α → ℝ) → ℝ := fun A x w =>
                if x ∉ A ∧ feas (insert x A) then max (w x - T A x) 0 else 0 with he
              have hei : ∀ A x, Integrable (e A x) ν := by
                intro A x
                rw [he]
                by_cases h : x ∉ A ∧ feas (insert x A)
                · simp only [h, if_true, not_false_eq_true, and_self]
                  exact hmi x _ (hT0 A x h.1 h.2) (hdown _ _ h.2 (by simp))
                · simp only [h, if_false]
                  exact integrable_zero _ _ _
              have he0 : ∀ A x w, 0 ≤ e A x w := by
                intro A x w
                simp only [he]
                split_ifs
                · exact le_max_right _ _
                · exact le_rfl
              refine game owner D feas T hdown hemp hU Λ (fun A x => ∫ w, e A x w ∂ν) hTΛ hT0 ?_ ?_ hint hprice
                _ ?_
              · intro A x h
                have : ¬ (x ∉ A ∧ feas (insert x A)) :=
                  fun h' => h.elim h'.1 (fun h2 => h2 h'.2)
                simp only [he, this, if_false, integral_zero]
              · intro A A' x hAA hx hf
                have hfA : feas (insert x A) := hdown _ _ hf (Finset.insert_subset_insert _ hAA)
                have hxA : x ∉ A := fun h => hx (hAA h)
                have hfx : feas {x} := hdown _ _ hf (by simp)
                rw [← hmeq x _ (hT0 A x hxA hfA)]
                refine integral_mono (hei A' x) (hmi x _ (hT0 A x hxA hfA) hfx) (fun w => ?_)
                have : x ∉ A' ∧ feas (insert x A') := ⟨hx, hf⟩
                simp only [he, if_pos this]
                exact max_le_max (by linarith [hTmono A A' x hAA hx hf]) le_rfl
              · intro A hA
                set b := ∫ w, MatroidProphetKW.Single.wt w (Bf w) ∂ν with hb
                set G : Fin p → Finset α → ℝ := fun j A => ∫ w, MatroidProphetKW.Single.wt w (Rf j A w) ∂ν
                  with hG
                have hG0 : ∀ j, b ≤ G j ∅ := by
                  intro j
                  refine integral_mono_ae hBint (hGint j ∅ hemp) ?_
                  filter_upwards [hν0] with w hw
                  exact hR2 j ∅ w hw (by simp) (Bf w) (by simp)
                    (by simpa using (hfeas _).1 (hBi w) j)
                have hΛA : Λ A = - (1 / (2 * (p : ℝ)) * ∑ j, G j A) := by
                  rw [hΛ, Finset.mul_sum]
                have hΛe : Λ ∅ ≤ - (1 / (2 * (p : ℝ)) * (p * b)) := by
                  have : Λ ∅ = - (1 / (2 * (p : ℝ)) * ∑ j, G j ∅) := by rw [hΛ, Finset.mul_sum]
                  rw [this]
                  have h1 : (p : ℝ) * b ≤ ∑ j, G j ∅ := by
                    have := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hG0 j)
                    simpa using this
                  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (2 * (p : ℝ)) by positivity)
                  linarith
                have hX0 : 0 ≤ ∑ x, ∫ w, e A x w ∂ν :=
                  Finset.sum_nonneg (fun x _ => integral_nonneg (fun w => he0 A x w))
                have hpt : ∀ᵐ w ∂ν, MatroidProphetKW.Single.wt w (Bf w) - ∑ j,
                    (MatroidProphetKW.Single.wt w (Bf w) - MatroidProphetKW.Single.wt w (Rf j A w)) + Λ A ≤
                    ∑ x, e A x w := by
                  filter_upwards [hν0] with w hw
                  have hRs : ∀ j, Rf j A w ⊆ Bf w \ A ∧ (M j).Indep (↑(A ∪ Rf j A w) : Set α) := fun j =>
                    hR1 j A w ((hfeas A).1 hA j)
                  set V : Finset α := (Bf w).filter (fun x => ∀ j, x ∈ Rf j A w) with hV
                  have hAV : feas (A ∪ V) := by
                    rw [hfeas]
                    intro j
                    refine (hRs j).2.subset ?_
                    have : A ∪ V ⊆ A ∪ Rf j A w := by
                      refine Finset.union_subset_union_right (fun x hx => ?_)
                      exact (Finset.mem_filter.1 hx).2 j
                    exact_mod_cast this
                  have hdisj : Disjoint A V := by
                    rw [Finset.disjoint_right]
                    intro x hx
                    have := (hRs ⟨0, hp⟩).1 ((Finset.mem_filter.1 hx).2 ⟨0, hp⟩)
                    exact (Finset.mem_sdiff.1 this).2
                  have h1 := htel A V hdisj hAV
                  have h2 := hΛ0 (A ∪ V)
                  have h3 : ∑ x ∈ V, (w x - T A x) ≤ ∑ x, e A x w := by
                    refine le_trans (Finset.sum_le_sum (g := fun x => e A x w) (fun x hx => ?_))
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) (fun x _ _ => he0 A x w))
                    have : x ∉ A ∧ feas (insert x A) := ⟨Finset.disjoint_right.1 hdisj hx,
                      hdown _ _ hAV (by
                        intro y hy
                        rcases Finset.mem_insert.1 hy with rfl | hy
                        · exact Finset.mem_union_right _ hx
                        · exact Finset.mem_union_left _ hy)⟩
                    simp only [he, if_pos this]
                    exact le_max_left _ _
                  have h4 : MatroidProphetKW.Single.wt w (Bf w) - ∑ j,
                    (MatroidProphetKW.Single.wt w (Bf w) - MatroidProphetKW.Single.wt w (Rf j A w)) ≤
                      ∑ x ∈ V, w x := by
                    have h5 : ∀ j, MatroidProphetKW.Single.wt w (Bf w) -
                        MatroidProphetKW.Single.wt w (Rf j A w) =
                        ∑ x ∈ Bf w, if x ∈ Rf j A w then 0 else w x := by
                      intro j
                      have hs : Rf j A w ⊆ Bf w := (hRs j).1.trans Finset.sdiff_subset
                      have : MatroidProphetKW.Single.wt w (Rf j A w) =
                          ∑ x ∈ Bf w, if x ∈ Rf j A w then w x else 0 := by
                        unfold MatroidProphetKW.Single.wt
                        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hs]
                      rw [this]
                      unfold MatroidProphetKW.Single.wt
                      rw [← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl (fun x _ => ?_)
                      split_ifs <;> simp
                    simp only [h5]
                    rw [Finset.sum_comm, hV, Finset.sum_filter]
                    unfold MatroidProphetKW.Single.wt
                    rw [← Finset.sum_sub_distrib]
                    refine Finset.sum_le_sum (fun x _ => ?_)
                    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin p)), 0 ≤ if x ∈ Rf j A w then 0 else w x := by
                      intro j _
                      split_ifs
                      · exact le_rfl
                      · exact hw x
                    by_cases hx : ∀ j, x ∈ Rf j A w
                    · rw [if_pos hx]
                      have := Finset.sum_nonneg hnn
                      linarith
                    · rw [if_neg hx]
                      push Not at hx
                      obtain ⟨j, hj⟩ := hx
                      have := Finset.single_le_sum hnn (Finset.mem_univ j)
                      rw [if_neg hj] at this
                      linarith
                  rw [Finset.sum_sub_distrib] at h3
                  linarith
                have hI1 : Integrable (fun w => ∑ j, (MatroidProphetKW.Single.wt w (Bf w) -
                    MatroidProphetKW.Single.wt w (Rf j A w))) ν :=
                  integrable_finsetSum _ (fun j _ => hBint.sub (hGint j A hA))
                have hId : ∀ j, Integrable (fun w => MatroidProphetKW.Single.wt w (Bf w) -
                    MatroidProphetKW.Single.wt w (Rf j A w)) ν := fun j => hBint.sub (hGint j A hA)
                have hI0 : Integrable (fun w => MatroidProphetKW.Single.wt w (Bf w) -
                    ∑ j, (MatroidProphetKW.Single.wt w (Bf w) -
                    MatroidProphetKW.Single.wt w (Rf j A w))) ν := hBint.sub hI1
                have hfinal := integral_mono_ae (hI0.add (integrable_const (Λ A)))
                  (integrable_finsetSum Finset.univ (fun x _ => hei A x)) hpt
                rw [integral_finsetSum _ (fun x _ => hei A x)] at hfinal
                have e1 : ∫ w, (MatroidProphetKW.Single.wt w (Bf w) - ∑ j,
                    (MatroidProphetKW.Single.wt w (Bf w) - MatroidProphetKW.Single.wt w (Rf j A w)) + Λ A) ∂ν =
                    b - (p * b - ∑ j, G j A) + Λ A := by
                  rw [integral_add hI0 (integrable_const _), integral_sub hBint hI1,
                    integral_finsetSum _ (fun j _ => hId j)]
                  have : ∀ j, ∫ w, (MatroidProphetKW.Single.wt w (Bf w) -
                      MatroidProphetKW.Single.wt w (Rf j A w)) ∂ν = b - G j A := fun j =>
                    integral_sub hBint (hGint j A hA)
                  simp only [this]
                  rw [Finset.sum_sub_distrib]
                  simp
                  rfl
                have hfinal' : b - (p * b - ∑ j, G j A) + Λ A ≤ ∑ x, ∫ w, e A x w ∂ν := by
                  rw [← e1]; exact hfinal
                rw [hΛA] at hfinal' ⊢
                generalize (∑ j, G j A) = g at *
                generalize (∑ x, ∫ w, e A x w ∂ν) = X at *
                generalize Λ ∅ = L at *
                have hp1 : (0 : ℝ) < 2 * p - 1 := by linarith
                have hP0 : (0 : ℝ) < p := by linarith
                have h1 : 1 / (2 * (p : ℝ) - 1) * X ≤ X := by
                  have : 1 / (2 * (p : ℝ) - 1) ≤ 1 := by
                    rw [div_le_one hp1]; linarith
                  nlinarith
                have h2 := mul_le_mul_of_nonneg_left hfinal' (show 0 ≤ 1 / (2 * (p : ℝ) - 1) by positivity)
                have h3 : 1 / (4 * (p : ℝ) - 2) * b = 1 / (2 * (p : ℝ) - 1) *
                    (b - (p * b - g) + -(1 / (2 * (p : ℝ)) * g)) + (1 / (2 * (p : ℝ)) * (p * b) -
                      1 / (2 * (p : ℝ)) * g) := by
                  have : (4 * (p : ℝ) - 2) = 2 * (2 * p - 1) := by ring
                  rw [this]
                  have hne : (2 * (p : ℝ) - 1) ≠ 0 := hp1.ne'
                  field_simp
                  ring
                rw [h3]
                linarith

            have codem (f : (α → ℝ) → Finset α)
                (hf : ∀ w w' : α → ℝ, (∀ S S', MatroidProphetKW.Single.wt w S ≤ MatroidProphetKW.Single.wt w S' ↔
                  MatroidProphetKW.Single.wt w' S ≤ MatroidProphetKW.Single.wt w' S') → f w = f w') :
                ∀ S, MeasurableSet {w | f w = S} := by
              classical
              intro S
              have hwtm : ∀ S : Finset α, Measurable (fun w : α → ℝ => MatroidProphetKW.Single.wt w S) := by
                intro S
                unfold MatroidProphetKW.Single.wt
                exact Finset.measurable_sum _ (fun x _ => measurable_pi_apply x)
              set code : (α → ℝ) → (Finset α × Finset α → Prop) := fun w q =>
                MatroidProphetKW.Single.wt w q.1 ≤ MatroidProphetKW.Single.wt w q.2 with hcode
              have hm : Measurable code := by
                refine measurable_pi_lambda _ (fun q => ?_)
                exact measurableSet_setOfPred.1 (measurableSet_le (hwtm q.1) (hwtm q.2))
              have : {w | f w = S} = code ⁻¹' (code '' {w | f w = S}) := by
                apply Set.Subset.antisymm (Set.subset_preimage_image _ _)
                rintro w ⟨w', hw', heq⟩
                have : f w' = f w := hf w' w (fun S S' => iff_of_eq (congrFun heq (S, S')))
                change f w = S
                rw [← this]; exact hw'
              rw [this]
              exact hm (Set.toFinite _).measurableSet

            have supopt (feas : Finset α → Prop) (hdown : ∀ S S', feas S → S' ⊆ S → feas S')
                (s : Finset (Finset α)) (hs : ∀ S, S ∈ s ↔ feas S) (hne : s.Nonempty) (w : α → ℝ)
                (B : Finset α) (hB : feas B) (hBmax : ∀ S, feas S →
                  MatroidProphetKW.Single.wt (fun x => max (w x) 0) S ≤
                    MatroidProphetKW.Single.wt (fun x => max (w x) 0) B) :
                s.sup' hne (MatroidProphetKW.Single.wt w) = MatroidProphetKW.Single.wt (fun x => max (w x) 0) B := by
              classical
              apply le_antisymm
              · refine Finset.sup'_le _ _ (fun S hS => le_trans ?_ (hBmax S ((hs S).1 hS)))
                exact Finset.sum_le_sum (fun x _ => le_max_left _ _)
              · have h1 : MatroidProphetKW.Single.wt (fun x => max (w x) 0) B =
                    MatroidProphetKW.Single.wt w (B.filter (fun x => 0 ≤ w x)) := by
                  unfold MatroidProphetKW.Single.wt
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl (fun x _ => ?_)
                  split_ifs with h
                  · exact max_eq_left h
                  · exact max_eq_right (not_le.1 h).le
                rw [h1]
                exact Finset.le_sup' _ ((hs _).2 (hdown _ _ hB (Finset.filter_subset _ _)))

            have single (owner : α → Fin n) (D : α → ValueDist) (hreg : ∀ x, (D x).Regular)
                (M : Matroid α) (hE : M.E = Set.univ) (hU : IsUnitDemand (fun S => M.Indep (↑S : Set α)) owner) :
                  (1 / 2 : ℝ) * ∫ v, MatroidProphetKW.Single.optW M (fun x => (D x).phi (v x)) ∂(prior D) ≤
                    copiesVirtualSurplus D (fun S => M.Indep (↑S : Set α))
                      (MatroidProphetKW.Single.kwT M (fun x => (D x).wLaw)) owner := by
              classical
              have hch : ∀ (P Q : Finset α → Prop) (hP : ∃ x, P x) (hQ : ∃ x, Q x), (∀ x, P x ↔ Q x) →
                  hP.choose = hQ.choose := by
                intro P Q hP hQ h
                have : P = Q := funext (fun x => propext (h x))
                subst this; rfl
              have hBspec : ∀ w, M.IsBase (↑(MatroidProphetKW.Single.maxBase M w) : Set α) ∧
                  ∀ B' : Finset α, M.IsBase (↑B' : Set α) → MatroidProphetKW.Single.wt w B' ≤
                    MatroidProphetKW.Single.wt w (MatroidProphetKW.Single.maxBase M w) := by
                intro w
                have h := (Finset.exists_max_image (MatroidProphetKW.Single.bases M)
                  (MatroidProphetKW.Single.wt w) (MatroidProphetKW.Single.bases_nonempty M)).choose_spec
                refine ⟨?_, fun B' hB' => h.2 B' (by simpa [MatroidProphetKW.Single.bases] using hB')⟩
                have h1 : MatroidProphetKW.Single.maxBase M w ∈ MatroidProphetKW.Single.bases M := h.1
                simpa [MatroidProphetKW.Single.bases] using h1
              have hBc : ∀ w w' : α → ℝ, (∀ S S', MatroidProphetKW.Single.wt w S ≤ MatroidProphetKW.Single.wt w S' ↔
                  MatroidProphetKW.Single.wt w' S ≤ MatroidProphetKW.Single.wt w' S') →
                  MatroidProphetKW.Single.maxBase M w = MatroidProphetKW.Single.maxBase M w' := by
                intro w w' h
                unfold MatroidProphetKW.Single.maxBase
                apply hch
                intro x
                simp only [h]
              have hext : ∀ (w : α → ℝ) (A R : Finset α), R ⊆ MatroidProphetKW.Single.maxBase M w \ A →
                  M.Indep (↑(A ∪ R) : Set α) → ∃ R' ∈ MatroidProphetKW.Single.remCands M A w, R ⊆ R' := by
                intro w A R hR hi
                obtain ⟨J, hJ, h1, h2⟩ := hi.exists_isBase_subset_union_isBase (hBspec w).1
                have hf : (Set.toFinite J).toFinset = (Set.toFinite J).toFinset := rfl
                set J' := (Set.toFinite J).toFinset with hJ'
                have hJmem : ∀ x, x ∈ J' ↔ x ∈ J := by intro x; simp [hJ']
                have hAJ : ∀ x ∈ A, x ∈ J := fun x hx => h1 (by simp [hx])
                refine ⟨J' \ A, ?_, ?_⟩
                · unfold MatroidProphetKW.Single.remCands
                  rw [Finset.mem_filter, Finset.mem_powerset]
                  refine ⟨?_, ?_⟩
                  · intro x hx
                    rw [Finset.mem_sdiff, hJmem] at hx
                    have h3 := h2 hx.1
                    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_union] at h3
                    rw [Finset.mem_sdiff]
                    refine ⟨?_, hx.2⟩
                    rcases h3 with (h3 | h3) | h3
                    · exact absurd h3 hx.2
                    · exact (Finset.mem_sdiff.1 (hR h3)).1
                    · exact h3
                  · have : (↑(A ∪ J' \ A) : Set α) = J := by
                      ext x
                      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, hJmem]
                      constructor
                      · rintro (h | h)
                        · exact hAJ x h
                        · exact h.1
                      · intro h
                        by_cases hx : x ∈ A
                        · exact Or.inl hx
                        · exact Or.inr ⟨h, hx⟩
                    rw [this]; exact hJ
                · intro x hx
                  rw [Finset.mem_sdiff, hJmem]
                  exact ⟨h1 (by simp [hx]), (Finset.mem_sdiff.1 (hR hx)).2⟩
              have hRspec : ∀ (w : α → ℝ) (A : Finset α), M.Indep (↑A : Set α) →
                  MatroidProphetKW.Single.Rset M A w ∈ MatroidProphetKW.Single.remCands M A w ∧
                  ∀ R ∈ MatroidProphetKW.Single.remCands M A w, MatroidProphetKW.Single.wt w R ≤
                    MatroidProphetKW.Single.wt w (MatroidProphetKW.Single.Rset M A w) := by
                intro w A hA
                have hne : (MatroidProphetKW.Single.remCands M A w).Nonempty := by
                  obtain ⟨R', h, _⟩ := hext w A ∅ (by simp) (by simpa using hA)
                  exact ⟨R', h⟩
                unfold MatroidProphetKW.Single.Rset
                rw [dif_pos hne]
                exact (Finset.exists_max_image (MatroidProphetKW.Single.remCands M A w)
                  (MatroidProphetKW.Single.wt w) hne).choose_spec
              have hRc : ∀ (A : Finset α) (w w' : α → ℝ), (∀ S S', MatroidProphetKW.Single.wt w S ≤ MatroidProphetKW.Single.wt w S' ↔
                  MatroidProphetKW.Single.wt w' S ≤ MatroidProphetKW.Single.wt w' S') →
                  MatroidProphetKW.Single.Rset M A w = MatroidProphetKW.Single.Rset M A w' := by
                intro A w w' h
                have e : MatroidProphetKW.Single.remCands M A w = MatroidProphetKW.Single.remCands M A w' := by
                  unfold MatroidProphetKW.Single.remCands
                  rw [hBc w w' h]
                unfold MatroidProphetKW.Single.Rset
                by_cases hne : (MatroidProphetKW.Single.remCands M A w).Nonempty
                · rw [dif_pos hne, dif_pos (e ▸ hne)]
                  apply hch
                  intro x
                  simp only [h, e]
                · rw [dif_neg hne, dif_neg (e ▸ hne)]
              have hmaxS : ∀ w : α → ℝ, (∀ x, 0 ≤ w x) → ∀ S : Finset α, M.Indep (↑S : Set α) →
                  MatroidProphetKW.Single.wt w S ≤
                    MatroidProphetKW.Single.wt w (MatroidProphetKW.Single.maxBase M w) := by
                intro w hw S hS
                obtain ⟨J, hJ, hSJ⟩ := hS.exists_isBase_superset
                refine le_trans ?_ ((hBspec w).2 (Set.toFinite J).toFinset (by simpa using hJ))
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => hw x)
                simpa using hSJ (by simpa using hx)
              have := core owner D hreg 1 one_pos (fun _ => M) (fun _ => hE) (fun S => M.Indep (↑S : Set α))
                (fun S => by simp) hU (MatroidProphetKW.Single.maxBase M)
                (fun _ A w => MatroidProphetKW.Single.Rset M A w) (codem _ hBc)
                (fun _ A => codem _ (hRc A)) (fun w => (hBspec w).1.indep) hmaxS
                (by
                  intro j A w hA
                  have h := (hRspec w A hA).1
                  unfold MatroidProphetKW.Single.remCands at h
                  rw [Finset.mem_filter, Finset.mem_powerset] at h
                  exact ⟨h.1, h.2.indep⟩)
                (by
                  intro j A w hw hA R hR hi
                  obtain ⟨R', h1, h2⟩ := hext w A R hR hi
                  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg h2 (fun x _ _ => hw x))
                    ((hRspec w A hA).2 R' h1))
                (MatroidProphetKW.Single.optW M)
                (by
                  intro w
                  unfold MatroidProphetKW.Single.optW
                  exact supopt (fun S => M.Indep (↑S : Set α))
                    (fun S S' hS h => hS.subset (by exact_mod_cast h)) _
                    (fun S => by simp [MatroidProphetKW.Single.indepSets]) _ w _ (hBspec _).1.indep
                    (hmaxS _ (fun x => le_max_right _ _)))
                (MatroidProphetKW.Single.kwT M (fun x => (D x).wLaw))
                (by
                  intro A x
                  unfold MatroidProphetKW.Single.kwT
                  simp)
              norm_num at this ⊢
              exact this

            have inter (owner : α → Fin n) (D : α → ValueDist) (hreg : ∀ x, (D x).Regular)
                (p : ℕ) (M : Fin p → Matroid α) (hp : 0 < p) (hE : ∀ j, (M j).E = Set.univ)
                (hU : IsUnitDemand (MatroidProphetKW.Inter.IsIndep M) owner) :
                  1 / (4 * (p : ℝ) - 2) *
                      ∫ v, MatroidProphetKW.Inter.OPT M (fun x => (D x).phi (v x)) ∂(prior D) ≤
                    copiesVirtualSurplus D (MatroidProphetKW.Inter.IsIndep M)
                      (MatroidProphetKW.Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner := by
              classical
              have hfirst : ∀ S : Finset (Finset α), S.Nonempty → MatroidProphetKW.Inter.firstOf S ∈ S := by
                intro S hS
                unfold MatroidProphetKW.Inter.firstOf
                rw [dif_pos hS]
                have := Finset.min'_mem (S.image (Fintype.equivFin (Finset α))) (hS.image _)
                obtain ⟨R, hR, hRe⟩ := Finset.mem_image.1 this
                rw [← hRe]; simpa using hR
              have harg : ∀ (P : Finset α → Prop) (f : Finset α → ℝ), (∃ S, P S) →
                  P (MatroidProphetKW.Inter.argmaxOn P f) ∧
                    ∀ T, P T → f T ≤ f (MatroidProphetKW.Inter.argmaxOn P f) := by
                intro P f hP
                have hne : ((Finset.univ : Finset (Finset α)).filter
                    (fun S => P S ∧ ∀ T, P T → f T ≤ f S)).Nonempty := by
                  obtain ⟨S0, hS0⟩ := hP
                  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
                    ((Finset.univ : Finset (Finset α)).filter (fun S => P S)) f ⟨S0, by simp [hS0]⟩
                  refine ⟨S, ?_⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax ⊢
                  exact ⟨hS, hmax⟩
                have := hfirst _ hne
                have h2 := (Finset.mem_filter.1 this).2
                unfold MatroidProphetKW.Inter.argmaxOn
                convert h2
              have hcong : ∀ (P Q : Finset α → Prop) (w w' : α → ℝ), (∀ S, P S ↔ Q S) →
                  (∀ S S', MatroidProphetKW.Single.wt w S ≤ MatroidProphetKW.Single.wt w S' ↔
                  MatroidProphetKW.Single.wt w' S ≤ MatroidProphetKW.Single.wt w' S') →
                  MatroidProphetKW.Inter.argmaxOn P (MatroidProphetKW.Single.wt w) =
                    MatroidProphetKW.Inter.argmaxOn Q (MatroidProphetKW.Single.wt w') := by
                intro P Q w w' hPQ h
                unfold MatroidProphetKW.Inter.argmaxOn
                congr 1
                ext S
                simp only [Finset.mem_filter, hPQ, h]
              have hBspec : ∀ w, MatroidProphetKW.Inter.IsIndep M (MatroidProphetKW.Inter.B M w) ∧
                  ∀ S, MatroidProphetKW.Inter.IsIndep M S → MatroidProphetKW.Single.wt w S ≤
                    MatroidProphetKW.Single.wt w (MatroidProphetKW.Inter.B M w) := by
                intro w
                exact harg (fun S => MatroidProphetKW.Inter.IsIndep M S) _ ⟨∅, fun j => by simp⟩
              have hBc : ∀ w w' : α → ℝ, (∀ S S', MatroidProphetKW.Single.wt w S ≤ MatroidProphetKW.Single.wt w S' ↔
                  MatroidProphetKW.Single.wt w' S ≤ MatroidProphetKW.Single.wt w' S') →
                  MatroidProphetKW.Inter.B M w = MatroidProphetKW.Inter.B M w' :=
                fun w w' h => hcong _ _ w w' (fun S => Iff.rfl) h
              have hRc : ∀ (j : Fin p) (A : Finset α) (w w' : α → ℝ), (∀ S S', MatroidProphetKW.Single.wt w S ≤ MatroidProphetKW.Single.wt w S' ↔
                  MatroidProphetKW.Single.wt w' S ≤ MatroidProphetKW.Single.wt w' S') →
                  MatroidProphetKW.Inter.Rj M j A w = MatroidProphetKW.Inter.Rj M j A w' := by
                intro j A w w' h
                unfold MatroidProphetKW.Inter.Rj
                apply hcong _ _ w w' _ h
                intro S
                rw [hBc w w' h]
              have hext : ∀ (j : Fin p) (w : α → ℝ) (A R : Finset α), R ⊆ MatroidProphetKW.Inter.B M w \ A →
                  (M j).Indep (↑(A ∪ R) : Set α) → ∃ R' : Finset α, (R' ⊆ MatroidProphetKW.Inter.B M w \ A ∧
                    (M j).Indep (↑(A ∪ R') : Set α) ∧ (↑(MatroidProphetKW.Inter.B M w) : Set α) ⊆
                      (M j).closure (↑(A ∪ R') : Set α)) ∧ R ⊆ R' := by
                intro j w A R hR hi
                obtain ⟨J, hJ, h1⟩ := hi.subset_isBasis_of_subset
                  (X := (↑(A ∪ MatroidProphetKW.Inter.B M w) : Set α)) (by
                    have : A ∪ R ⊆ A ∪ MatroidProphetKW.Inter.B M w :=
                      Finset.union_subset_union_right (hR.trans Finset.sdiff_subset)
                    exact_mod_cast this) (by rw [hE]; exact Set.subset_univ _)
                set J' := (Set.toFinite J).toFinset with hJ'
                have hJmem : ∀ x, x ∈ J' ↔ x ∈ J := by intro x; simp [hJ']
                have hAJ : ∀ x ∈ A, x ∈ J := fun x hx => h1 (by simp [hx])
                have heq : (↑(A ∪ J' \ A) : Set α) = J := by
                  ext x
                  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, hJmem]
                  constructor
                  · rintro (h | h)
                    · exact hAJ x h
                    · exact h.1
                  · intro h
                    by_cases hx : x ∈ A
                    · exact Or.inl hx
                    · exact Or.inr ⟨h, hx⟩
                refine ⟨J' \ A, ⟨?_, ?_, ?_⟩, ?_⟩
                · intro x hx
                  rw [Finset.mem_sdiff, hJmem] at hx
                  have h3 := hJ.subset hx.1
                  simp only [Finset.mem_coe, Finset.mem_union] at h3
                  rw [Finset.mem_sdiff]
                  exact ⟨h3.resolve_left hx.2, hx.2⟩
                · rw [heq]; exact hJ.indep
                · rw [heq]
                  refine Set.Subset.trans ?_ hJ.subset_closure
                  intro x hx; simp at hx ⊢; exact Or.inr hx
                · intro x hx
                  rw [Finset.mem_sdiff, hJmem]
                  exact ⟨h1 (by simp [hx]), (Finset.mem_sdiff.1 (hR hx)).2⟩
              have hRspec : ∀ (j : Fin p) (w : α → ℝ) (A : Finset α), (M j).Indep (↑A : Set α) → _ :=
                fun j w A hA => harg (fun R => R ⊆ MatroidProphetKW.Inter.B M w \ A ∧
                  (M j).Indep (↑(A ∪ R) : Set α) ∧ (↑(MatroidProphetKW.Inter.B M w) : Set α) ⊆
                    (M j).closure (↑(A ∪ R) : Set α)) (MatroidProphetKW.Single.wt w) (by
                    obtain ⟨R', h, _⟩ := hext j w A ∅ (by simp) (by simpa using hA)
                    exact ⟨R', h⟩)
              refine core owner D hreg p hp M hE (MatroidProphetKW.Inter.IsIndep M)
                (fun S => Iff.rfl) hU (MatroidProphetKW.Inter.B M)
                (fun j A w => MatroidProphetKW.Inter.Rj M j A w) (codem _ hBc)
                (fun j A => codem _ (hRc j A)) (fun w => (hBspec w).1) (fun w _ => (hBspec w).2)
                (by
                  intro j A w hA
                  have h := (hRspec j w A hA).1
                  exact ⟨h.1, h.2.1⟩)
                (by
                  intro j A w hw hA R hR hi
                  obtain ⟨R', h1, h2⟩ := hext j w A R hR hi
                  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg h2 (fun x _ _ => hw x))
                    ((hRspec j w A hA).2 R' h1))
                (MatroidProphetKW.Inter.OPT M)
                (by
                  intro w
                  unfold MatroidProphetKW.Inter.OPT
                  exact supopt (MatroidProphetKW.Inter.IsIndep M)
                    (fun S S' hS h j => (hS j).subset (by exact_mod_cast h)) _
                    (fun S => by simp) _ w _ (hBspec _).1 (hBspec _).2)
                _
                (by
                  intro A x
                  unfold MatroidProphetKW.Inter.Tsum MatroidProphetKW.Inter.Tij MatroidProphetKW.Inter.law
                  rfl)

            exact ⟨fun M hE hU => single owner D hreg M hE hU,
              fun p M hp hE hU => inter owner D hreg p M hp hE hU⟩
