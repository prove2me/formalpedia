-- Prove2me | solution 1 for simpleLocalTimePoissonFamilyV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:41:38.138375+00:00
-- url     : https://prove2.me/submissions/9aaa37a1-230f-4aaf-836b-ee179edb1352

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_c2.hex_ed.Thm_Kyprianou_Ch02_pointFamilyFinitePRMCoreCh02V1
import Theorems.hex_f8.hex_ff.Thm_Kyprianou_Ch02_pointFamilyPRMResidualV3
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
private theorem diffusePoissonFamilyLabelsV10
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Nonempty E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E) [SigmaFinite m]
    (K : ℕ → Ω → ℕ) (Y : ℕ → ℕ → Ω → E)
    (h : IsPoissonPointFamily K Y m P) (t : E → NNReal) (ht : Measurable t)
    (hnull : ∀ s : NNReal, m (t ⁻¹' {s}) = 0) :
    ∀ᵐ w ∂P, (∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < t (Y i.1 i.2 w)) ∧
      (∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
        t (Y i.1 i.2 w) = t (Y j.1 j.2 w) → i = j) := by
  classical
  have piece (k : ℕ) (hk : m (prmPiece m k) ≠ 0) (s : NNReal) :
      prmPieceLaw m k (t ⁻¹' {s}) = 0 := by
    rw [prmPieceLaw, if_neg hk, Measure.smul_apply, Measure.restrict_apply (ht (measurableSet_singleton s))]
    simp [measure_mono_null inter_subset_left (hnull s)]
  have empty (k : ℕ) (hk : m (prmPiece m k) = 0) : ∀ᵐ w ∂P, K k w = 0 := by
    have hn := (h.law_count k).map_eq
    rw [hk] at hn
    simp only [ENNReal.toNNReal_zero] at hn
    rw [ae_iff]
    change P ((K k) ⁻¹' ({0} : Set ℕ)ᶜ) = 0
    rw [← Measure.map_apply (h.measurable_count k) (measurableSet_singleton 0).compl, hn]
    simp [poissonMeasure_singleton]
  have pos (i : ℕ × ℕ) : ∀ᵐ w ∂P, i.2 < K i.1 w → 0 < t (Y i.1 i.2 w) := by
    by_cases hk : m (prmPiece m i.1) = 0
    · filter_upwards [empty i.1 hk] with w hw using by omega
    · have hn := (h.law_point i.1 i.2).map_eq
      have hz := piece i.1 hk 0
      rw [← hn, Measure.map_apply (h.measurable_point _ _) (ht (measurableSet_singleton 0))] at hz
      have hnz : ∀ᵐ w ∂P, t (Y i.1 i.2 w) ≠ 0 := by
        simpa only [ae_iff, not_not, Set.preimage, mem_singleton_iff, Set.mem_setOf_eq] using hz
      filter_upwards [hnz] with w hw using fun _ => pos_iff_ne_zero.mpr hw
  have diff (i j : ℕ × ℕ) : ∀ᵐ w ∂P, i.2 < K i.1 w → j.2 < K j.1 w →
      t (Y i.1 i.2 w) = t (Y j.1 j.2 w) → i = j := by
    by_cases he : i = j
    · exact Filter.Eventually.of_forall (fun _ _ _ _ => he)
    by_cases hz : m (prmPiece m j.1) = 0
    · filter_upwards [empty j.1 hz] with w hw using by omega
    let D : Set (E × E) := {p | t p.1 = t p.2}
    have hD : MeasurableSet D := measurableSet_eq_fun (ht.comp measurable_fst) (ht.comp measurable_snd)
    have hpair : IndepFun (Y i.1 i.2) (Y j.1 j.2) P :=
      h.indep.indepFun (i := Sum.inr i) (j := Sum.inr j) (by simpa using he)
    have hi := h.measurable_point i.1 i.2
    have hj := h.measurable_point j.1 j.2
    have hh := hpair.map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable
    rw [(h.law_point _ _).map_eq, (h.law_point _ _).map_eq] at hh
    have hzero : ((prmPieceLaw m i.1).prod (prmPieceLaw m j.1)) D = 0 := by
      rw [Measure.prod_apply hD]
      rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hD)]
      exact Filter.Eventually.of_forall fun x => by simpa [D, preimage, eq_comm] using piece j.1 hz (t x)
    rw [← hh, Measure.map_apply (hi.prodMk hj) hD] at hzero
    have hd : ∀ᵐ w ∂P, t (Y i.1 i.2 w) ≠ t (Y j.1 j.2 w) := by
      rw [ae_iff]; simpa only [not_not] using (show P {w | t (Y i.1 i.2 w) = t (Y j.1 j.2 w)} = 0 from hzero)
    filter_upwards [hd] with w hw using fun _ _ hbad => (hw hbad).elim
  exact ((ae_all_iff.mpr pos).and (ae_all_iff.mpr fun i => ae_all_iff.mpr (diff i)))


private theorem poissonFamilyRealizedAtomEnumerationV10
    {Ω E : Type} [MeasurableSpace E] (K : ℕ → Ω → ℕ) (Y : ℕ → ℕ → Ω → E)
    (t : E → NNReal) (w : Ω)
    (hpos : ∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < t (Y i.1 i.2 w))
    (hdiff : ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      t (Y i.1 i.2 w) = t (Y j.1 j.2 w) → i = j) :
    ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < t a) ∧
      (∀ a ∈ A, ∀ b ∈ A, t a = t b → a = b) ∧
      poissonRandomMeasure K Y w = Measure.sum (fun a : A => Measure.dirac a.val) := by
  classical
  let I : Set (ℕ × ℕ) := {i | i.2 < K i.1 w}
  let f : I → E := fun i => Y i.val.1 i.val.2 w
  have hf : Function.Injective f := by
    intro i j h
    exact Subtype.ext (hdiff i.val j.val i.prop j.prop (congrArg t h))
  refine ⟨Set.range f, Set.countable_range f, ?_, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hpos i.val i.prop
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
    exact congrArg f (Subtype.ext (hdiff i.val j.val i.prop j.prop he))
  · ext S hS
    rw [Measure.sum_apply _ hS, ← (Equiv.ofInjective f hf).tsum_eq (fun a : Set.range f => Measure.dirac a.val S)]
    change _ = ∑' i : I, Measure.dirac (Y i.val.1 i.val.2 w) S
    rw [tsum_subtype I (fun i : ℕ × ℕ => Measure.dirac (Y i.1 i.2 w) S), ENNReal.tsum_prod']
    rw [poissonRandomMeasure,Measure.sum_apply _ hS]
    apply tsum_congr
    intro k
    rw [Measure.sum_apply _ hS]
    apply tsum_congr
    intro n
    by_cases h : n < K k w <;> simp [Set.indicator, I, h]


private theorem nonnegativeLocalTimeLebesgueDiffuseV10 :
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    SigmaFinite τ ∧ ∀ s : NNReal, τ {s} = 0 := by
  dsimp only
  constructor
  · refine ⟨⟨⟨(fun n : ℕ => Iic (n : NNReal)), fun _ => trivial, ?_, ?_⟩⟩⟩
    · intro n
      rw [Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
        Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
      have hh : Real.toNNReal ⁻¹' Iic (n : NNReal) ∩ Ici (0 : ℝ) = Icc (0:ℝ) n := by
        ext x
        change (x.toNNReal ≤ (n:NNReal) ∧ 0 ≤ x) ↔ 0 ≤ x ∧ x ≤ (n:ℝ)
        rw [Real.toNNReal_le_iff_le_coe]
        simpa using and_comm
      rw [hh,Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    · apply eq_univ_of_forall
      intro x
      exact mem_iUnion.mpr (exists_nat_ge x)
  · intro s
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton s),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton s))]
    apply measure_mono_null (t := {(s:ℝ)}) _ (measure_singleton _)
    rintro x ⟨hx,hpos⟩
    change x.toNNReal = s at hx
    exact ((Real.coe_toNNReal x hpos).symm.trans (congrArg NNReal.toReal hx))

private theorem tsum_natCast_pathwise_integer_or_top
    (f : ℕ → ℕ) :
    (∃ n : ℕ, (∑' k, (f k : ENNReal)) = (n : ENNReal)) ∨
      (∑' k, (f k : ENNReal)) = ⊤ := by
  classical
  let t : ENNReal := ∑' k, (f k : ENNReal)
  by_cases ht : t = ⊤
  · exact Or.inr ht
  · obtain ⟨b, hb⟩ := ENNReal.exists_nat_gt ht
    let s : ℕ → ℕ := fun n => ∑ k ∈ Finset.range n, f k
    have hsub (n : ℕ) : (s n : ENNReal) ≤ t := by
      dsimp [s, t]
      rw [Nat.cast_sum]
      exact ENNReal.sum_le_tsum (Finset.range n)
    have hbd (n : ℕ) : s n ≤ b := by
      exact_mod_cast (hsub n).trans hb.le
    have hfin : (Set.range s).Finite :=
      (Set.finite_Iic b).subset (by rintro x ⟨n, rfl⟩; exact hbd n)
    obtain ⟨v, hv, hmax⟩ :=
      hfin.exists_maximal (⟨s 0, ⟨0, rfl⟩⟩)
    have hupper (n : ℕ) : s n ≤ v := by
      by_contra hn
      have hlt : v < s n := lt_of_not_ge hn
      have hback : s n ≤ v := hmax ⟨n, rfl⟩ hlt.le
      exact (not_lt_of_ge hback) hlt
    have ht_iSup : t = ⨆ n : ℕ, (s n : ENNReal) := by
      dsimp [t, s]
      rw [ENNReal.tsum_eq_iSup_nat]
      simp only [Nat.cast_sum]
    have hiSup : (⨆ n : ℕ, (s n : ENNReal)) = (v : ENNReal) := by
      apply le_antisymm
      · exact iSup_le fun n => Nat.cast_le.mpr (hupper n)
      · obtain ⟨n, hn⟩ := hv
        simpa only [hn] using (le_iSup (fun n => (s n : ENNReal)) n)
    exact Or.inl ⟨v, ht_iSup.trans hiSup⟩

private theorem poissonRandomMeasure_pathwise_integer_or_top
    {Ω E : Type} [MeasurableSpace E]
    (K : ℕ → Ω → ℕ) (Y : ℕ → ℕ → Ω → E)
    (ω : Ω) (A : Set E) (hA : MeasurableSet A) :
    (∃ n : ℕ, ProbabilityTheory.poissonRandomMeasure K Y ω A = (n : ENNReal)) ∨
      ProbabilityTheory.poissonRandomMeasure K Y ω A = ⊤ := by
  rw [ProbabilityTheory.poissonRandomMeasure_apply hA]
  exact tsum_natCast_pathwise_integer_or_top
    (fun k => ProbabilityTheory.thinnedCount K Y A k ω)



theorem solution
    (E : Type) [MeasurableSpace E] [Nonempty E] (ν : Measure E) [SigmaFinite ν] :
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    ∃ (sf : SigmaFinite τ),
      letI : SigmaFinite τ := sf
      ∃ (Ω : Type) (measΩ : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := measΩ
        ∃ (P : Measure Ω) (probP : IsProbabilityMeasure P),
          letI : IsProbabilityMeasure P := probP
          ∃ (K : ℕ → Ω → ℕ) (Y : ℕ → ℕ → Ω → NNReal × E),
            let N := poissonRandomMeasure K Y
            IsPoissonPointFamily K Y (τ.prod ν) P ∧ Measurable N ∧
            Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (τ.prod ν) N ∧
            ∀ᵐ w ∂P, ∃ A : Set (NNReal × E),
              A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
              (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
              N w = Measure.sum (fun a : A => Measure.dirac a.val) := by
  classical
  dsimp only
  let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
  letI : SigmaFinite τ := nonnegativeLocalTimeLebesgueDiffuseV10.1
  let m := τ.prod ν
  obtain ⟨Ω, mΩ, P, K, Y, hP, hd⟩ := ProbabilityTheory.exists_isPoissonPointFamily m
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  obtain ⟨hmeas, hlaw, _⟩ := Kyprianou.Ch02.pointFamilyFinitePRMCoreCh02V1 P m K Y hd
  obtain ⟨hnat, hinfinite, hind⟩ := Kyprianou.Ch02.pointFamilyPRMResidualV3 P m K Y hd
  let N := poissonRandomMeasure K Y
  refine ⟨inferInstance, Ω, mΩ, P, hP, K, Y, hd, ?_, ?_, ?_⟩
  · exact Measure.measurable_of_measurable_coe _ (fun S hS => hmeas S hS)
  · exact ⟨⟨hmeas, hnat, hlaw, hinfinite, hind⟩, Filter.Eventually.of_forall
      (fun w A hA => poissonRandomMeasure_pathwise_integer_or_top K Y w A hA)⟩
  · have hnull (s : NNReal) : m (Prod.fst ⁻¹' {s}) = 0 := by
      rw [← Set.prod_univ]
      change τ.prod ν ({s} ×ˢ (univ : Set E)) = 0
      rw [Measure.prod_prod, show τ {s} = 0 from nonnegativeLocalTimeLebesgueDiffuseV10.2 s, zero_mul]
    filter_upwards [diffusePoissonFamilyLabelsV10 P m K Y hd Prod.fst measurable_fst hnull] with w hw
    exact poissonFamilyRealizedAtomEnumerationV10 K Y Prod.fst w hw.1 hw.2
