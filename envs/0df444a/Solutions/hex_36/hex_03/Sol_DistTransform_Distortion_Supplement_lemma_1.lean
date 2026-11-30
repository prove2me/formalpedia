-- Prove2me | solution 1 for DistTransform.Distortion.Supplement.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:54.989474+00:00
-- url     : https://prove2.me/submissions/18663be9-8f4d-405b-b246-8fba18155b7f

import Mathlib
import Definitions.hex_67.hex_67.Def_DistTransform_Distortion_Supplement_RiskModel

open DistTransform
open DistTransform.Distortion
open DistTransform.Distortion.Supplement

open MeasureTheory

/-- Lemma 1, p. 16, on the full bounded quantile cone and at both mixture endpoints. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : TailRiskSharing.VaRConv.IsAtomless P) (ρ : LawInvariantRisk P)
    (hρ : TailRiskTheory.Generator.IsConvexRiskMeasure P ρ.val) :
    ∀ F ∈ Minf, ∀ G ∈ Minf, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      rhoHat P ρ (comonoSum (affineLaw lam 0 F) (affineLaw (1 - lam) 0 G)) ≤
        lam * rhoHat P ρ F + (1 - lam) * rhoHat P ρ G := by
          classical
          set_option maxHeartbeats 1600000 in
          have hUniform : ∃ U : Ω → ℝ, Measurable U ∧
              (∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | U ω ≤ x} = x) ∧
              (∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : ℝ) 1) := by
            let S := {s : Set Ω // MeasurableSet s}
            let rel : S → S → Prop := fun s t => s.val ≤ᵐ[P] t.val
            let mass : S → ℝ := fun s => P.real s.val
            have mass_nonneg (s : S) : 0 ≤ mass s := ENNReal.toReal_nonneg
            have mass_le_one (s : S) : mass s ≤ 1 := by
              simpa [mass] using (measureReal_mono (μ := P) (Set.subset_univ s.val))
            have mass_mono {s t : S} (h : rel s t) : mass s ≤ mass t := by
              exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
                (measure_mono_ae h)
            have sup_chain (D : Set S) (hne : D.Nonempty)
                (htotal : ∀ s ∈ D, ∀ t ∈ D, rel s t ∨ rel t s) :
                ∃ a : S, mass a = sSup (mass '' D) ∧
                  (∀ s ∈ D, rel s a) ∧ (∀ b : S, (∀ s ∈ D, rel s b) → rel a b) := by
              have hb : BddAbove (mass '' D) := ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact mass_le_one s⟩
              have ho {s t : S} (hs : s ∈ D) (ht : t ∈ D) (hle : mass s ≤ mass t) : rel s t := by
                rcases htotal s hs t ht with h | h
                · exact h
                · have he := ae_eq_of_ae_subset_of_measure_ge h
                    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hle)
                    t.property.nullMeasurableSet (measure_ne_top _ _)
                  exact he.symm.le
              obtain ⟨u, hu, hlim, humem⟩ := exists_seq_tendsto_sSup (hne.image mass) hb
              choose f hf hfval using humem
              let a : S := ⟨⋃ n, (f n).val, MeasurableSet.iUnion fun n => (f n).property⟩
              have hac (n : ℕ) : P.real (Set.accumulate (fun i => (f i).val) n) = mass (f n) := by
                apply measureReal_congr
                have hh : ∀ᵐ ω ∂P, ∀ i : ℕ, i ≤ n → ω ∈ (f i).val → ω ∈ (f n).val := by
                  apply ae_all_iff.mpr
                  intro i
                  by_cases hi : i ≤ n
                  · filter_upwards [ho (hf i) (hf n) (by rw [hfval i, hfval n]; exact hu hi)] with ω hω
                    exact fun _ => hω
                  · exact Filter.Eventually.of_forall fun _ h => (hi h).elim
                filter_upwards [hh] with ω hω
                apply propext
                change ω ∈ Set.accumulate (fun i => (f i).val) n ↔ ω ∈ (f n).val
                simp only [Set.mem_accumulate]
                exact ⟨fun ⟨i, hi, h⟩ => hω i hi h, fun h => ⟨n, le_rfl, h⟩⟩
              have hmass : mass a = sSup (mass '' D) := by
                have hh := (ENNReal.continuousAt_toReal (measure_ne_top P (⋃ n, Set.accumulate (fun i => (f i).val) n))).tendsto.comp
                  (tendsto_measure_iUnion_atTop (μ := P)
                    (Set.monotone_accumulate (s := fun i => (f i).val)))
                simp only [Set.iUnion_accumulate] at hh
                have heq : (fun n => (P (Set.accumulate (fun i => (f i).val) n)).toReal) = u := by
                  funext n
                  exact (hac n).trans (hfval n)
                change Filter.Tendsto (fun n => (P (Set.accumulate (fun i => (f i).val) n)).toReal) _ _ at hh
                rw [heq] at hh
                exact (tendsto_nhds_unique hh hlim)
              have hseqbound (b : S) (h : ∀ n, rel (f n) b) : rel a b := by
                have hh := ae_all_iff.mpr h
                filter_upwards [hh] with ω hω
                exact fun h => by
                  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
                  exact hω n hn
              have hbound (b : S) (h : ∀ s ∈ D, rel s b) : rel a b :=
                hseqbound b (fun n => h (f n) (hf n))
              refine ⟨a, hmass, ?_, hbound⟩
              intro s hs
              by_cases h : ∃ n, mass s ≤ mass (f n)
              · obtain ⟨n, hn⟩ := h
                filter_upwards [ho hs (hf n) hn] with ω hω
                exact fun h => Set.mem_iUnion.mpr ⟨n, hω h⟩
              · have hh : rel a s := hseqbound s (fun n =>
                  ho (hf n) hs (le_of_not_ge (fun hn => h ⟨n, hn⟩)))
                have hle : mass a ≤ mass s := mass_mono hh
                have hge : mass s ≤ mass a := by rw [hmass]; exact le_csSup hb ⟨s, hs, rfl⟩
                have he := ae_eq_of_ae_subset_of_measure_ge hh
                  ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hge)
                  a.property.nullMeasurableSet (measure_ne_top _ _)
                exact he.symm.le
            let C := maxChain rel
            have hC : IsMaxChain rel C := maxChain_spec
            have totalC (s : S) (hs : s ∈ C) (t : S) (ht : t ∈ C) : rel s t ∨ rel t s := by
              by_cases h : s = t
              · subst t; exact Or.inl Filter.EventuallyLE.rfl
              · exact hC.1 hs ht h
            have memC (s : S) (h : ∀ t ∈ C, rel s t ∨ rel t s) : s ∈ C := by
              have hh := hC.2 (hC.1.insert (fun t ht _ => h t ht)) (Set.subset_insert s C)
              rw [hh]
              exact Set.mem_insert s C
            let botS : S := ⟨∅, MeasurableSet.empty⟩
            let topS : S := ⟨Set.univ, MeasurableSet.univ⟩
            have hbot : botS ∈ C := memC _ (fun _ _ => Or.inl (Filter.Eventually.of_forall (Set.empty_subset _)))
            have htop : topS ∈ C := memC _ (fun _ _ => Or.inr (Filter.Eventually.of_forall (Set.subset_univ _)))
            have orderC {s t : S} (hs : s ∈ C) (ht : t ∈ C) (h : mass s ≤ mass t) : rel s t := by
              rcases totalC s hs t ht with hh | hh
              · exact hh
              · exact (ae_eq_of_ae_subset_of_measure_ge hh
                  ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h)
                  t.property.nullMeasurableSet (measure_ne_top _ _)).symm.le
            let comp : S → S := fun s => ⟨s.valᶜ, s.property.compl⟩
            have mass_comp (s : S) : mass (comp s) = 1 - mass s := by
              simpa [mass, comp] using (measureReal_compl (μ := P) s.property)
            have rel_comp {s t : S} (h : rel s t) : rel (comp t) (comp s) := by
              filter_upwards [h] with ω hω
              exact fun hn hs => hn (hω hs)
            have full_mass (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : ∃ s ∈ C, mass s = r := by
              rcases eq_or_lt_of_le hr.1 with hr0 | hr0
              · exact ⟨botS, hbot, by simpa [mass, botS] using hr0⟩
              rcases eq_or_lt_of_le hr.2 with hr1 | hr1
              · exact ⟨topS, htop, by simpa [mass, topS] using hr1.symm⟩
              let D : Set S := {s | s ∈ C ∧ mass s ≤ r}
              have hDn : D.Nonempty := ⟨botS, hbot, by simpa [mass, botS] using hr.1⟩
              obtain ⟨a, ha, hDa, haub⟩ := sup_chain D hDn (fun s hs t ht => totalC s hs.1 t ht.1)
              have har : mass a ≤ r := by
                rw [ha]; apply csSup_le (hDn.image mass)
                rintro _ ⟨s, hs, rfl⟩; exact hs.2
              let E : Set S := comp '' {s | s ∈ C ∧ r < mass s}
              have hEn : E.Nonempty := ⟨comp topS, topS, ⟨htop, by simpa [mass, topS] using hr1⟩, rfl⟩
              obtain ⟨b0, hb0, hEb, hbub⟩ := sup_chain E hEn (by
                rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
                exact (totalC s hs.1 t ht.1).elim (fun h => Or.inr (rel_comp h)) (fun h => Or.inl (rel_comp h)))
              let b := comp b0
              have hbr : r ≤ mass b := by
                have hh : mass b0 ≤ 1 - r := by
                  rw [hb0]; apply csSup_le (hEn.image mass)
                  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
                  rw [mass_comp]; linarith [ht.2]
                dsimp [b]; rw [mass_comp]; linarith
              have hbhigh (t : S) (ht : t ∈ C) (htr : r < mass t) : rel b t := by
                have hh := rel_comp (hEb (comp t) ⟨t, ⟨ht, htr⟩, rfl⟩)
                simpa [b, comp] using hh
              have hab : rel a b := by
                have hh : rel b0 (comp a) := hbub _ (by
                  rintro _ ⟨t, ht, rfl⟩
                  apply rel_comp
                  apply haub
                  intro s hs
                  exact orderC hs.1 ht.1 (hs.2.trans ht.2.le))
                have hh' := rel_comp hh
                simpa [comp, b] using hh'
              have hamem : a ∈ C := memC a (fun t ht => by
                by_cases hh : mass t ≤ r
                · exact Or.inr (hDa t ⟨ht, hh⟩)
                · exact Or.inl (hab.trans (hbhigh t ht (lt_of_not_ge hh))))
              have hbmem : b ∈ C := memC b (fun t ht => by
                by_cases hh : mass t ≤ r
                · exact Or.inr ((hDa t ⟨ht, hh⟩).trans hab)
                · exact Or.inl (hbhigh t ht (lt_of_not_ge hh)))
              by_cases he : mass a = r
              · exact ⟨a, hamem, he⟩
              by_cases he' : mass b = r
              · exact ⟨b, hbmem, he'⟩
              have hablt : mass a < mass b := lt_of_le_of_lt har (lt_of_le_of_ne hbr (Ne.symm he'))
              let d : Set Ω := b.val \ a.val
              have md : MeasurableSet d := b.property.diff a.property
              have hmda : P.real d = mass b - mass a := by
                have hh : P.real (a.val ∪ b.val) = mass b := by
                  apply measureReal_congr
                  filter_upwards [hab] with ω hω
                  apply propext
                  change ω ∈ a.val ∪ b.val ↔ ω ∈ b.val
                  simp only [Set.mem_union]
                  exact ⟨fun h => h.elim hω id, Or.inr⟩
                have hh' := measureReal_add_sdiff (μ := P) a.property (t := b.val)
                dsimp [d, mass] at *
                linarith
              have hdpos : 0 < P d := by
                have hh : 0 < P.real d := by rw [hmda]; linarith
                exact pos_iff_ne_zero.mpr (fun hz => by simp [Measure.real, hz] at hh)
              obtain ⟨t, htd, mt, htpos, htlt⟩ := hP d md hdpos
              let c : S := ⟨a.val ∪ t, a.property.union mt⟩
              have htc : mass c = mass a + P.real t := by
                exact measureReal_union (Set.disjoint_left.mpr (fun ω ha ht => (htd ht).2 ha)) mt
              have htlt' : P.real t < P.real d :=
                (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 htlt
              have htpos' : 0 < P.real t := ENNReal.toReal_pos htpos.ne' (measure_ne_top _ _)
              have hac : rel a c := Filter.Eventually.of_forall Set.subset_union_left
              have hcb : rel c b := by
                filter_upwards [hab] with ω hω
                exact fun h => h.elim hω (fun ht => (htd ht).1)
              have hcmem : c ∈ C := memC c (fun s hs => by
                by_cases hh : mass s ≤ r
                · exact Or.inr ((hDa s ⟨hs, hh⟩).trans hac)
                · exact Or.inl (hcb.trans (hbhigh s hs (lt_of_not_ge hh))))
              by_cases hcr : mass c ≤ r
              · have hh := mass_mono (hDa c ⟨hcmem, hcr⟩)
                linarith
              · have hh := mass_mono (hbhigh c hcmem (lt_of_not_ge hcr))
                linarith
            let Q := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}
            have qone : (0 : ℝ) ≤ ((1 : ℚ) : ℝ) ∧ ((1 : ℚ) : ℝ) ≤ 1 := by norm_num
            letI : Nonempty Q := ⟨⟨1, qone⟩⟩
            choose A hAC hAm using (fun q : Q => full_mass (q.val : ℝ) q.property)
            let v : Q → Ω → ℝ := fun q ω => if ω ∈ (A q).val then (q.val : ℝ) else 1
            let U : Ω → ℝ := fun ω => ⨅ q : Q, v q ω
            have hv (q : Q) : Measurable (v q) := measurable_const.ite (A q).property measurable_const
            have hU : Measurable U := Measurable.iInf hv
            have hv0 (ω : Ω) (q : Q) : 0 ≤ v q ω := by
              dsimp [v]; split_ifs <;> linarith [q.property.1]
            have hv1 (ω : Ω) (q : Q) : v q ω ≤ 1 := by
              dsimp [v]; split_ifs <;> linarith [q.property.2]
            have hbv (ω : Ω) : BddBelow (Set.range (fun q => v q ω)) :=
              ⟨0, by rintro _ ⟨q, rfl⟩; exact hv0 ω q⟩
            have hU0 (ω : Ω) : 0 ≤ U ω := le_ciInf (fun q => hv0 ω q)
            have hU1 (ω : Ω) : U ω ≤ 1 := (ciInf_le (hbv ω) (⟨1, qone⟩ : Q)).trans (hv1 ω _)
            have hAU (q : Q) : (A q).val ⊆ {ω | U ω ≤ (q.val : ℝ)} := by
              intro ω hω
              exact (ciInf_le (hbv ω) q).trans (by
                dsimp only [v]
                split_ifs
                exact le_rfl)
            have hUA (q : Q) : {ω | U ω < (q.val : ℝ)} ≤ᵐ[P] (A q).val := by
              have hh : ∀ᵐ ω ∂P, ∀ r : Q, (r.val : ℝ) ≤ (q.val : ℝ) → ω ∈ (A r).val → ω ∈ (A q).val := by
                apply ae_all_iff.mpr
                intro r
                by_cases hr : (r.val : ℝ) ≤ (q.val : ℝ)
                · filter_upwards [orderC (hAC r) (hAC q) (by rw [hAm r, hAm q]; exact hr)] with ω hω
                  exact fun _ => hω
                · exact Filter.Eventually.of_forall fun _ h => (hr h).elim
              filter_upwards [hh] with ω hω hlt
              obtain ⟨r, hr⟩ := (ciInf_lt_iff (hbv ω)).1 hlt
              by_cases hmem : ω ∈ (A r).val
              · have hrq : (r.val : ℝ) < (q.val : ℝ) := by
                  dsimp only [v] at hr
                  split_ifs at hr
                  exact hr
                exact hω r hrq.le hmem
              · have hbad : 1 < (q.val : ℝ) := by
                  dsimp only [v] at hr
                  split_ifs at hr
                  exact hr
                exact (not_lt_of_ge q.property.2 hbad).elim
            have hUcdf (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : P.real {ω | U ω ≤ x} = x := by
              let z := P.real {ω | U ω ≤ x}
              have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
              have hz1 : z ≤ 1 := by simpa [z] using (measureReal_mono (μ := P) (Set.subset_univ {ω | U ω ≤ x}))
              apply le_antisymm
              · by_contra! h
                obtain ⟨q, hxq, hqz⟩ := exists_rat_btwn h
                let r : Q := ⟨q, (hx.1.trans hxq.le), (hqz.le.trans hz1)⟩
                have hh : {ω | U ω ≤ x} ≤ᵐ[P] (A r).val := by
                  filter_upwards [hUA r] with ω hω hle
                  exact hω (lt_of_le_of_lt hle hxq)
                have hh' := mass_mono (s := ⟨{ω | U ω ≤ x}, measurableSet_le hU measurable_const⟩) hh
                rw [hAm r] at hh'
                change z ≤ (q : ℝ) at hh'
                linarith
              · by_contra! h
                obtain ⟨q, hzq, hqx⟩ := exists_rat_btwn h
                let r : Q := ⟨q, (hz0.trans hzq.le), (hqx.le.trans hx.2)⟩
                have hh : (A r).val ⊆ {ω | U ω ≤ x} := fun ω hω => (hAU r hω).trans hqx.le
                have hh' := measureReal_mono (μ := P) hh
                change mass (A r) ≤ z at hh'
                rw [hAm r] at hh'
                change (q : ℝ) ≤ z at hh'
                linarith
            have hUmap : P.map U = volume.restrict (Set.Icc (0 : ℝ) 1) := by
              apply Measure.ext_of_Iic
              intro x
              rw [Measure.map_apply hU measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
              have he : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min x 1) := by ext y; simp; tauto
              rw [he, Real.volume_Icc]
              apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
              rw [ENNReal.toReal_ofReal']
              change P.real {ω | U ω ≤ x} = max (min x 1 - 0) 0
              by_cases hx0 : x < 0
              · have hh : {ω | U ω ≤ x} = ∅ := by ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; linarith [hU0 ω]
                rw [hh]; simp [Measure.real, min_eq_left (by linarith : x ≤ 1), max_eq_right hx0.le]
              · by_cases hx1 : 1 ≤ x
                · have hh : {ω | U ω ≤ x} = Set.univ := by ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact (hU1 ω).trans hx1
                  rw [hh]; simp [min_eq_right hx1]
                · rw [hUcdf x ⟨le_of_not_gt hx0, le_of_not_ge hx1⟩]
                  simp [min_eq_left (le_of_not_ge hx1), max_eq_left (le_of_not_gt hx0)]
            have hUmap' : P.map U = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
              rw [hUmap, restrict_Ioo_eq_restrict_Icc]
            have hUae : ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : ℝ) 1 := by
              apply (ae_map_iff hU.aemeasurable measurableSet_Ioo).1
              rw [hUmap']
              exact ae_restrict_mem measurableSet_Ioo
            exact ⟨U, hU, hUcdf, hUae⟩
          obtain ⟨U, hU, hUcdf, hUae⟩ := hUniform
          have qbds (F : ProbabilityMeasure ℝ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
              {x : ℝ | p ≤ ProbabilityTheory.cdf (F : Measure ℝ) x}.Nonempty ∧
              BddBelow {x : ℝ | p ≤ ProbabilityTheory.cdf (F : Measure ℝ) x} := by
            obtain ⟨b, hb⟩ := ((tendsto_order.1 (ProbabilityTheory.tendsto_cdf_atTop (F : Measure ℝ))).1 p hp.2).exists
            obtain ⟨a, ha⟩ := ((tendsto_order.1 (ProbabilityTheory.tendsto_cdf_atBot (F : Measure ℝ))).2 p hp.1).exists
            refine ⟨⟨b, hb.le⟩, a, ?_⟩
            intro x hx
            by_contra! h
            have hh := (ProbabilityTheory.cdf (F : Measure ℝ)).mono h.le
            exact (not_le_of_gt ha) (hx.trans hh)
          have qle (F : ProbabilityMeasure ℝ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
              leftQuantile F p ≤ x ↔ p ≤ ProbabilityTheory.cdf (F : Measure ℝ) x := by
            obtain ⟨hne, hbb⟩ := qbds F p hp
            constructor
            · intro h
              rw [← (ProbabilityTheory.cdf (F : Measure ℝ)).iInf_Ioi_eq x]
              apply le_ciInf
              intro y
              obtain ⟨z, hz, hzy⟩ := (csInf_lt_iff hbb hne).1 (h.trans_lt y.property)
              exact hz.trans ((ProbabilityTheory.cdf (F : Measure ℝ)).mono hzy.le)
            · exact fun h => csInf_le hbb h
          let q : ProbabilityMeasure ℝ → ℝ → ℝ := fun F t =>
            if t ∈ Set.Ioo (0 : ℝ) 1 then leftQuantile F t else 0
          have qeq (F : ProbabilityMeasure ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : q F t = leftQuantile F t := by
            dsimp only [q]; exact if_pos ht
          have qm (F : ProbabilityMeasure ℝ) : Measurable (q F) := by
            apply measurable_of_Iic
            intro x
            have he : (q F) ⁻¹' Set.Iic x =
                (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf (F : Measure ℝ) x)) ∪
                (if 0 ≤ x then (Set.Ioo (0 : ℝ) 1)ᶜ else ∅) := by
              ext t
              by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
              · change q F t ≤ x ↔ _
                rw [qeq F ht]
                by_cases hx : 0 ≤ x
                · simp only [if_pos hx, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic,
                    Set.mem_compl_iff, ht, true_and, not_true_eq_false, or_false]
                  exact qle F t ht x
                · simp only [if_neg hx, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic,
                    Set.mem_empty_iff_false, ht, true_and, or_false]
                  exact qle F t ht x
              · have hqt : q F t = 0 := by dsimp only [q]; exact if_neg ht
                change q F t ≤ x ↔ _
                rw [hqt]
                by_cases hx : 0 ≤ x
                · simp only [if_pos hx, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic,
                    Set.mem_compl_iff, ht, false_and, not_false_eq_true, false_or, hx, ite_true, Set.mem_compl_iff, ht, not_false_eq_true]
                · simp only [if_neg hx, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic,
                    Set.mem_empty_iff_false, Set.mem_compl_iff, ht, false_and, false_or, hx, ite_false]
            rw [he]
            exact (measurableSet_Ioo.inter measurableSet_Iic).union (by
              split_ifs
              · exact measurableSet_Ioo.compl
              · exact MeasurableSet.empty)
          have qmono (F : ProbabilityMeasure ℝ) : MonotoneOn (q F) (Set.Ioo (0 : ℝ) 1) := by
            intro p hp t ht hpt
            rw [qeq F hp, qeq F ht]
            apply (qle F p hp _).2
            exact hpt.trans ((qle F t ht _).1 le_rfl)
          have qlaw (F : ProbabilityMeasure ℝ) : HasLaw P (fun ω => q F (U ω)) F := by
            intro x
            change P.real {ω | q F (U ω) ≤ x} = ProbabilityTheory.cdf (F : Measure ℝ) x
            rw [← hUcdf (ProbabilityTheory.cdf (F : Measure ℝ) x)
              ⟨ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩]
            apply measureReal_congr
            filter_upwards [hUae] with ω hω
            apply propext
            change q F (U ω) ≤ x ↔ U ω ≤ ProbabilityTheory.cdf (F : Measure ℝ) x
            rw [qeq F hω]
            exact qle F (U ω) hω x
          have qbounded (F : ProbabilityMeasure ℝ) (hF : F ∈ Minf) :
              ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, |q F t| ≤ K := by
            obtain ⟨a, b, hab⟩ := hF
            have hb : ProbabilityTheory.cdf (F : Measure ℝ) b = 1 := by
              rw [ProbabilityTheory.cdf_eq_real]
              apply le_antisymm
              · simpa using measureReal_mono (μ := (F : Measure ℝ)) (Set.subset_univ (Set.Iic b))
              · have hh := measureReal_mono (μ := (F : Measure ℝ)) (Set.Icc_subset_Iic_self : Set.Icc a b ⊆ Set.Iic b)
                simpa [Measure.real, hab] using hh
            have ha (x : ℝ) (hx : x < a) : ProbabilityTheory.cdf (F : Measure ℝ) x = 0 := by
              rw [ProbabilityTheory.cdf_eq_real, Measure.real]
              have hzero : (F : Measure ℝ) (Set.Icc a b)ᶜ = 0 := by
                rw [measure_compl measurableSet_Icc (measure_ne_top _ _), hab, measure_univ, tsub_self]
              have hsub : Set.Iic x ⊆ (Set.Icc a b)ᶜ := by intro y hy hy'; exact (not_lt_of_ge (hy'.1.trans hy)) hx
              rw [measure_mono_null hsub hzero, ENNReal.toReal_zero]
            refine ⟨|a| + |b|, by positivity, ?_⟩
            intro t ht
            have hqtb : q F t ≤ b := by rw [qeq F ht]; exact (qle F t ht b).2 (by rw [hb]; exact ht.2.le)
            have haq : a ≤ q F t := by
              by_contra! hh
              have hh' := (qle F t ht (q F t)).1 (by rw [qeq F ht])
              rw [ha _ hh] at hh'
              linarith [ht.1]
            apply abs_le.mpr
            constructor
            · have hh := neg_abs_le a; linarith [abs_nonneg b]
            · have hh := le_abs_self b; linarith [abs_nonneg a]
          have qLinf (F : ProbabilityMeasure ℝ) (hF : F ∈ Minf) :
              (fun ω => q F (U ω)) ∈ TailRiskSharing.TailConv.Linf P := by
            obtain ⟨K, hK, hbound⟩ := qbounded F hF
            refine ⟨(qm F).comp hU, K, ?_⟩
            filter_upwards [hUae] with ω hω
            exact hbound _ hω
          have law_coe (X : Ω → ℝ) (hX : Measurable X) :
              (law P X : Measure ℝ) = P.map X := by
            set_option backward.isDefEq.respectTransparency false in
            unfold law
            rw [dif_pos hX]
            rfl
          have law_has (X : Ω → ℝ) (hX : Measurable X) : HasLaw P X (law P X) := by
            intro x
            rw [ProbabilityTheory.cdf_eq_real, law_coe X hX, map_measureReal_apply hX measurableSet_Iic]
            rfl
          have law_unique (X : Ω → ℝ) (hX : Measurable X) (F : ProbabilityMeasure ℝ)
              (hXF : HasLaw P X F) : law P X = F := by
            apply ProbabilityMeasure.toMeasure_injective
            apply Measure.eq_of_cdf
            apply StieltjesFunction.ext
            intro x
            exact (law_has X hX x).symm.trans (hXF x)
          let lin : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ → ℝ → ℝ → ℝ :=
            fun F G a b t => a * q F t + b * q G t
          have lin_meas (F G : ProbabilityMeasure ℝ) (a b : ℝ) : Measurable (lin F G a b) :=
            (measurable_const.mul (qm F)).add (measurable_const.mul (qm G))
          have lin_mono (F G : ProbabilityMeasure ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
              MonotoneOn (lin F G a b) (Set.Ioo (0 : ℝ) 1) := by
            intro t ht p hp htp
            exact add_le_add (mul_le_mul_of_nonneg_left (qmono F ht hp htp) ha)
              (mul_le_mul_of_nonneg_left (qmono G ht hp htp) hb)
          have lin_approx (F G : ProbabilityMeasure ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
              (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) (hx : x < lin F G a b p) :
              ∃ t ∈ Set.Ioo (0 : ℝ) 1, t < p ∧ x < lin F G a b t := by
            let δ := (lin F G a b p - x) / (a + b + 1)
            have hdpos : 0 < δ := div_pos (sub_pos.mpr hx) (by linarith)
            have hd : (a + b + 1) * δ = lin F G a b p - x := by
              dsimp [δ]
              field_simp
            have hcF : ProbabilityTheory.cdf (F : Measure ℝ) (q F p - δ) < p := by
              apply lt_of_not_ge
              intro h
              have hh := (qle F p hp _).2 h
              rw [← qeq F hp] at hh
              linarith
            have hcG : ProbabilityTheory.cdf (G : Measure ℝ) (q G p - δ) < p := by
              apply lt_of_not_ge
              intro h
              have hh := (qle G p hp _).2 h
              rw [← qeq G hp] at hh
              linarith
            have hc : max 0 (max (ProbabilityTheory.cdf (F : Measure ℝ) (q F p - δ))
                (ProbabilityTheory.cdf (G : Measure ℝ) (q G p - δ))) < p :=
              max_lt hp.1 (max_lt hcF hcG)
            obtain ⟨t, ht, htp⟩ := exists_between hc
            have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
            have htI : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, htp.trans hp.2⟩
            have htF : ProbabilityTheory.cdf (F : Measure ℝ) (q F p - δ) < t :=
              lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
            have htG : ProbabilityTheory.cdf (G : Measure ℝ) (q G p - δ) < t :=
              lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
            have hqF : q F p - δ < q F t := by
              apply lt_of_not_ge
              intro h
              have hh := (qle F t htI (q F p - δ)).1 (by rw [← qeq F htI]; exact h)
              exact (not_le_of_gt htF) hh
            have hqG : q G p - δ < q G t := by
              apply lt_of_not_ge
              intro h
              have hh := (qle G t htI (q G p - δ)).1 (by rw [← qeq G htI]; exact h)
              exact (not_le_of_gt htG) hh
            refine ⟨t, htI, htp, ?_⟩
            have hF := mul_le_mul_of_nonneg_left hqF.le ha
            have hG := mul_le_mul_of_nonneg_left hqG.le hb
            dsimp [lin] at *
            nlinarith
          have lin_quantile (F G : ProbabilityMeasure ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
              (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
              leftQuantile (law P (fun ω => lin F G a b (U ω))) p = lin F G a b p := by
            let X := fun ω => lin F G a b (U ω)
            have hX : Measurable X := (lin_meas F G a b).comp hU
            let H := law P X
            have hH : HasLaw P X H := law_has X hX
            have hm := lin_mono F G a b ha hb
            apply le_antisymm
            · apply (qle H p hp _).2
              have hsub : {ω | U ω ≤ p} ≤ᵐ[P] {ω | X ω ≤ lin F G a b p} := by
                filter_upwards [hUae] with ω hω hh
                exact hm hω hp hh
              have hh := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
                (measure_mono_ae hsub)
              change P.real {ω | U ω ≤ p} ≤ P.real {ω | X ω ≤ lin F G a b p} at hh
              rw [hUcdf p ⟨hp.1.le, hp.2.le⟩] at hh
              exact hh.trans_eq (hH _)
            · by_contra! h
              obtain ⟨t, ht, htp, hxt⟩ := lin_approx F G a b ha hb p hp _ h
              have hsub : {ω | X ω ≤ leftQuantile H p} ≤ᵐ[P] {ω | U ω ≤ t} := by
                filter_upwards [hUae] with ω hω hh
                change U ω ≤ t
                by_contra! hut
                have hh' := hm ht hω hut.le
                exact (not_le_of_gt hxt) (hh'.trans hh)
              have hh := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
                (measure_mono_ae hsub)
              change P.real {ω | X ω ≤ leftQuantile H p} ≤ P.real {ω | U ω ≤ t} at hh
              rw [hUcdf t ⟨ht.1.le, ht.2.le⟩] at hh
              have hpq := (qle H p hp _).1 le_rfl
              rw [← hH _] at hpq
              change p ≤ P.real {ω | X ω ≤ leftQuantile H p} at hpq
              linarith
          have q_unique (F G : ProbabilityMeasure ℝ)
              (he : ∀ p ∈ Set.Ioo (0 : ℝ) 1, leftQuantile F p = leftQuantile G p) : F = G := by
            apply ProbabilityMeasure.toMeasure_injective
            apply Measure.eq_of_cdf
            apply StieltjesFunction.ext
            intro x
            have hle (A B : ProbabilityMeasure ℝ)
                (hAB : ∀ p ∈ Set.Ioo (0 : ℝ) 1, leftQuantile A p = leftQuantile B p) :
                ProbabilityTheory.cdf (A : Measure ℝ) x ≤ ProbabilityTheory.cdf (B : Measure ℝ) x := by
              by_contra! hh
              obtain ⟨p, hBp, hpA⟩ := exists_between hh
              have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨lt_of_le_of_lt (ProbabilityTheory.cdf_nonneg _ _) hBp,
                  lt_of_lt_of_le hpA (ProbabilityTheory.cdf_le_one _ _)⟩
              have hqa := (qle A p hp x).2 hpA.le
              rw [hAB p hp] at hqa
              exact (not_le_of_gt hBp) ((qle B p hp x).1 hqa)
            exact le_antisymm (hle F G he) (hle G F (fun p hp => (he p hp).symm))
          have affine_law (F : ProbabilityMeasure ℝ) (a : ℝ) :
              law P (fun ω => lin F F a 0 (U ω)) = affineLaw a 0 F := by
            have hmX : Measurable (fun ω => q F (U ω)) := (qm F).comp hU
            have hmap : P.map (fun ω => q F (U ω)) = (F : Measure ℝ) :=
              (law_coe _ hmX).symm.trans (congrArg (fun H : ProbabilityMeasure ℝ => (H : Measure ℝ))
                (law_unique _ hmX F (qlaw F)))
            apply ProbabilityMeasure.toMeasure_injective
            rw [law_coe (fun ω => lin F F a 0 (U ω)) ((lin_meas F F a 0).comp hU)]
            change P.map (fun ω => lin F F a 0 (U ω)) =
              (F : Measure ℝ).map (fun x : ℝ => a * x + 0)
            have hma : Measurable (fun x : ℝ => a * x + 0) :=
              (measurable_const.mul measurable_id).add measurable_const
            rw [← hmap, Measure.map_map hma hmX]
            congr 1
            funext ω
            simp only [Function.comp_apply, lin, zero_mul, add_zero]
          have affine_quantile (F : ProbabilityMeasure ℝ) (a : ℝ) (ha : 0 ≤ a)
              (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
              leftQuantile (affineLaw a 0 F) p = a * leftQuantile F p := by
            rw [← affine_law F a, lin_quantile F F a 0 ha le_rfl p hp]
            simp only [lin, zero_mul, add_zero, qeq F hp]
          have sum_law (F G : ProbabilityMeasure ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
              comonoSum (affineLaw a 0 F) (affineLaw b 0 G) =
                law P (fun ω => lin F G a b (U ω)) := by
            let H := law P (fun ω => lin F G a b (U ω))
            have hH : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
                leftQuantile H p = leftQuantile (affineLaw a 0 F) p + leftQuantile (affineLaw b 0 G) p := by
              intro p hp
              rw [lin_quantile F G a b ha hb p hp, affine_quantile F a ha p hp, affine_quantile G b hb p hp]
              simp only [lin, qeq F hp, qeq G hp]
            have hs : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
                leftQuantile (comonoSum (affineLaw a 0 F) (affineLaw b 0 G)) p =
                  leftQuantile (affineLaw a 0 F) p + leftQuantile (affineLaw b 0 G) p := by
              exact Classical.epsilon_spec_aux ⟨constantLaw 0⟩
                (fun K : ProbabilityMeasure ℝ => ∀ p ∈ Set.Ioo (0 : ℝ) 1,
                  leftQuantile K p = leftQuantile (affineLaw a 0 F) p + leftQuantile (affineLaw b 0 G) p)
                ⟨H, hH⟩
            exact q_unique _ H (fun p hp => (hs p hp).trans (hH p hp).symm)
          have lin_Linf (F G : ProbabilityMeasure ℝ) (hF : F ∈ Minf) (hG : G ∈ Minf) (a b : ℝ) :
              (fun ω => lin F G a b (U ω)) ∈ TailRiskSharing.TailConv.Linf P := by
            obtain ⟨K, hK, hFK⟩ := qbounded F hF
            obtain ⟨L, hL, hGL⟩ := qbounded G hG
            refine ⟨(lin_meas F G a b).comp hU, |a| * K + |b| * L, ?_⟩
            filter_upwards [hUae] with ω hω
            calc
              |lin F G a b (U ω)| ≤ |a * q F (U ω)| + |b * q G (U ω)| := abs_add_le _ _
              _ = |a| * |q F (U ω)| + |b| * |q G (U ω)| := by rw [abs_mul, abs_mul]
              _ ≤ |a| * K + |b| * L := add_le_add
                (mul_le_mul_of_nonneg_left (hFK _ hω) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (hGL _ hω) (abs_nonneg _))
          intro F hF G hG lam hlam
          have hb : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
          have hs := sum_law F G lam (1 - lam) hlam.1 hb
          have hz : HasLaw P (fun ω => lin F G lam (1 - lam) (U ω))
              (comonoSum (affineLaw lam 0 F) (affineLaw (1 - lam) 0 G)) := by
            rw [hs]
            exact law_has _ ((lin_meas F G lam (1 - lam)).comp hU)
          rw [rhoHat_eq P ρ _ _ (lin_Linf F G hF hG lam (1 - lam)) hz,
            rhoHat_eq P ρ F _ (qLinf F hF) (qlaw F),
            rhoHat_eq P ρ G _ (qLinf G hG) (qlaw G)]
          exact hρ.2 _ (qLinf F hF) _ (qLinf G hG) lam hlam.1 hlam.2
