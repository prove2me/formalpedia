-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.clockLeftContactProgressiveDetector
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:11:04.455404+00:00
-- url     : https://prove2.me/submissions/4336cc14-a65f-458b-8a2b-d7f5c898b9ef

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_c6.hex_02.Thm_Kyprianou_Ch06_WorkerC_maximumContactClosureDifferenceCountable
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The left-support detector is progressively measurable in the raw filtration.
On good paths it differs from the true contact set only countably. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hL : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t)) :
    ∃ C : Set (NNReal × Omega), MeasurableSet C ∧
      (∀ t, @MeasurableSet Omega (F t) {w | (t,w) ∈ C}) ∧
      (∀ t, @MeasurableSet (NNReal × Omega)
        (@MeasurableSpace.prod NNReal Omega inferInstance (F t))
        {z | z.1 ≤ t ∧ z ∈ C}) ∧
      ∀ w, (∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) →
        (∀ t, BddAbove ((fun u => X u w) '' Icc 0 t)) →
        Continuous (fun t => L t w) → HasLocalTimeSupportAtMaximum X L w →
        (({t | (t,w) ∈ C} \ MaximumContactTimes X w) ∪
          (MaximumContactTimes X w \ {t | (t,w) ∈ C})).Countable := by
  classical
  obtain ⟨D,hDc,hDd⟩ := exists_countable_dense NNReal
  letI : Countable D := hDc.to_subtype
  let E (n : Nat) (p q : D) : Set (NNReal × Omega) :=
    {z | p.val < q.val ∧ q.val < z.1 ∧ z.1 < p.val + 1/((n:NNReal)+1) ∧
      L p.val z.2 < L q.val z.2}
  let C := ⋂ n : Nat, ⋃ p : D, ⋃ q : D, E n p q
  have hm (r : NNReal) : Measurable (L r) := (hL r).mono (hF.2 r) le_rfl
  have hE (n : Nat) (p q : D) : MeasurableSet (E n p q) := by
    by_cases hp : p.val < q.val
    · have he : E n p q = {z : NNReal × Omega | q.val < z.1} ∩
          ({z | z.1 < p.val + 1/((n:NNReal)+1)} ∩
            {z | L p.val z.2 < L q.val z.2}) := by
        ext z
        change (p.val < q.val ∧ q.val < z.1 ∧ z.1 < p.val + 1/((n:NNReal)+1) ∧ L p.val z.2 < L q.val z.2) ↔ _
        exact ⟨fun h => h.2,fun h => ⟨hp,h⟩⟩
      rw [he]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_const).inter
          (measurableSet_lt ((hm p.val).comp measurable_snd)
            ((hm q.val).comp measurable_snd)))
    · have he : E n p q = ∅ := by
        ext z
        exact iff_false_intro (fun h => hp h.1)
      rw [he]; exact MeasurableSet.empty
  refine ⟨C, MeasurableSet.iInter (fun n => MeasurableSet.iUnion
    (fun p => MeasurableSet.iUnion (hE n p))), ?_,?_,?_⟩
  · intro t
    letI : MeasurableSpace Omega := F t
    have he : {w | (t,w) ∈ C} = ⋂ n : Nat, ⋃ p : D, ⋃ q : D,
        {w | (t,w) ∈ E n p q} := by
      ext w; simp [C]
    rw [he]
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iUnion
    intro p
    apply MeasurableSet.iUnion
    intro q
    by_cases hp : p.val < q.val ∧ q.val < t ∧ t < p.val + 1/((n:NNReal)+1)
    · have heq : {w | (t,w) ∈ E n p q} = {w | L p.val w < L q.val w} := by
        ext w
        exact ⟨fun h => h.2.2.2,fun h => ⟨hp.1,hp.2.1,hp.2.2,h⟩⟩
      rw [heq]
      exact measurableSet_lt ((hL p.val).mono (hF.1 (hp.1.trans hp.2.1).le) le_rfl)
        ((hL q.val).mono (hF.1 hp.2.1.le) le_rfl)
    · have heq : {w | (t,w) ∈ E n p q} = ∅ := by
        ext w; simp only [mem_setOf_eq,E,mem_empty_iff_false]
        exact iff_false_intro (fun h => hp ⟨h.1,h.2.1,h.2.2.1⟩)
      rw [heq]; exact MeasurableSet.empty
  · intro t
    letI : MeasurableSpace Omega := F t
    have he : {z : NNReal × Omega | z.1 ≤ t ∧ z ∈ C} =
        ⋂ n : Nat, ⋃ p : D, ⋃ q : D,
          {z : NNReal × Omega | z.1 ≤ t ∧ z ∈ E n p q} := by
      ext z
      simp only [mem_setOf_eq,C,mem_iInter,mem_iUnion]
      constructor
      · rintro ⟨ht,hc⟩ n
        obtain ⟨p,q,hpq⟩ := hc n
        exact ⟨p,q,ht,hpq⟩
      · intro h
        obtain ⟨p,q,ht,_⟩ := h 0
        exact ⟨ht,fun n => by
          obtain ⟨p,q,_,hpq⟩ := h n
          exact ⟨p,q,hpq⟩⟩
    rw [he]
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iUnion
    intro p
    apply MeasurableSet.iUnion
    intro q
    by_cases hp : p.val < q.val ∧ q.val < t
    · have heq : {z : NNReal × Omega | z.1 ≤ t ∧ z ∈ E n p q} =
          {z : NNReal × Omega | z.1 ≤ t} ∩
            ({z | q.val < z.1} ∩
              ({z | z.1 < p.val+1/((n:NNReal)+1)} ∩
                {z | L p.val z.2 < L q.val z.2})) := by
        ext z
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hp.1,h.2⟩⟩
      rw [heq]
      have hpL : @Measurable Omega NNReal (F t) inferInstance (L p.val) :=
        (hL p.val).mono (hF.1 (hp.1.trans hp.2).le) le_rfl
      have hqL : @Measurable Omega NNReal (F t) inferInstance (L q.val) :=
        (hL q.val).mono (hF.1 hp.2.le) le_rfl
      exact (measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_fst measurable_const).inter
            (measurableSet_lt (hpL.comp measurable_snd) (hqL.comp measurable_snd))))
    · have heq : {z : NNReal × Omega | z.1 ≤ t ∧ z ∈ E n p q} = ∅ := by
        ext z
        exact iff_false_intro (fun h => hp ⟨h.2.1,h.2.2.1.trans_le h.1⟩)
      rw [heq]
      exact MeasurableSet.empty
  intro w hx hb hc hs
  let K := closure (MaximumContactTimes X w)
  let H := {t | (t,w) ∈ C}
  obtain ⟨f,hf,hSupport⟩ := hs
  let nu := f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac 0
  have hsup : nu.support = K := hSupport
  have hH : H ⊆ K := by
    intro t ht
    by_contra hn
    have hv : Kᶜ ∈ nhds t := isClosed_closure.isOpen_compl.mem_nhds hn
    have hball := Metric.mem_nhds_iff.mp hv
    obtain ⟨e,he,he'⟩ := hball
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    have ht' : ∃ p q : D, (t,w) ∈ E n p q := by
      exact mem_iUnion.mp ((mem_iInter.mp ht) n) |>.imp (fun p hp => mem_iUnion.mp hp)
    obtain ⟨p,q,hpq,hqt,htp,hinc⟩ := ht'
    have hnull : nu (Ioc p.val q.val) = 0 := by
      apply measure_mono_null (t := nu.supportᶜ) _ Measure.measure_compl_support
      intro r hr
      rw [hsup]
      apply he'
      rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (hr.2.trans hqt.le)))]
      have hh : (t:Real) < (p.val:Real) + 1/((n:Real)+1) := by exact_mod_cast htp
      have hh' : (p.val:Real) ≤ (r:Real) := by exact_mod_cast hr.1.le
      linarith
    have hz : f.measure (Ioc p.val q.val) = 0 := by
      apply le_antisymm _ bot_le
      calc
        f.measure (Ioc p.val q.val) ≤ nu (Ioc p.val q.val) := by
          change _ ≤ (f.measure + _) _
          rw [Measure.add_apply]; exact le_self_add
        _ = 0 := hnull
    rw [StieltjesFunction.measure_Ioc,hf,hf] at hz
    exact (not_le_of_gt hinc) (by exact_mod_cast sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz))
  have hleft (t : NNReal) (ht : t ∈ K) (hn : t ∉ H) :
      t = 0 ∨ ∃ a : NNReal, a < t ∧ Disjoint (Ioo a t) K := by
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    right
    have hn' : ∃ n : Nat, ∀ p q : D, (t,w) ∉ E n p q := by
      simpa [H,C] using hn
    obtain ⟨n,hn⟩ := hn'
    let a := t - min (t/2) (1/((n:NNReal)+1)/2)
    have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    have ha : a < t := by
      dsimp [a]; exact tsub_lt_self htpos (lt_min (by positivity) (by positivity))
    refine ⟨a,ha,Set.disjoint_left.mpr ?_⟩
    intro r hr hrK
    obtain ⟨p,hpD,hp⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hr.1)
    obtain ⟨q,hqD,hq⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hr.2)
    have hpr : p < r := hp.2
    have hrq : r < q := hq.1
    have hpositive : 0 < nu (Ioo p q) :=
      (Measure.mem_support_iff_forall r).mp (hsup.symm ▸ hrK)
        (Ioo p q) (isOpen_Ioo.mem_nhds ⟨hpr,hrq⟩)
    have hinc : L p w < L q w := by
      by_contra! hle
      have hzero : f.measure (Ioc p q) = 0 := by
        rw [StieltjesFunction.measure_Ioc,hf,hf,ENNReal.ofReal_eq_zero]
        exact sub_nonpos.mpr (by exact_mod_cast hle)
      have hdir : (Measure.dirac (0:NNReal)) (Ioo p q) = 0 := by
        rw [Measure.dirac_apply' _ isOpen_Ioo.measurableSet]
        simp [not_lt_of_ge (zero_le (a := p))]
      have hnull : nu (Ioo p q) = 0 := by
        change (f.measure + ENNReal.ofReal (L 0 w:Real) • Measure.dirac (0:NNReal)) (Ioo p q) = 0
        rw [Measure.add_apply,Measure.smul_apply,hdir,smul_eq_mul,mul_zero,add_zero]
        exact measure_mono_null (show Ioo p q ⊆ Ioc p q from fun u hu => ⟨hu.1,hu.2.le⟩) hzero
      exact (ne_of_gt hpositive) hnull
    have htp : t < p+1/((n:NNReal)+1) := by
      have hlt : min (t/2) (1/((n:NNReal)+1)/2) < 1/((n:NNReal)+1) :=
        (min_le_right _ _).trans_lt (div_lt_self (by positivity) (by norm_num))
      have hle : min (t/2) (1/((n:NNReal)+1)/2) ≤ t :=
        (min_le_left _ _).trans (div_le_self zero_le (by norm_num))
      have heq : a+min (t/2) (1/((n:NNReal)+1)/2) = t := tsub_add_cancel_of_le hle
      rw [← heq]
      exact add_lt_add hp.1 hlt
    exact hn ⟨p,hpD⟩ ⟨q,hqD⟩ ⟨hpr.trans hrq,hq.2,htp,hinc⟩
  have hcount : (K \ H).Countable := by
    let J := (K \ H) \ {0}
    have hgap (t : J) : ∃ p : D, p.val < t.val ∧ Disjoint (Ioo p.val t.val) K := by
      rcases hleft t.val t.property.1.1 t.property.1.2 with he | ⟨a,ha,hdis⟩
      · exact (t.property.2 he).elim
      · obtain ⟨p,hpD,hp⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ha)
        exact ⟨⟨p,hpD⟩,hp.2,Set.disjoint_left.mpr (fun r hr => Set.disjoint_left.mp hdis
          ⟨hp.1.trans hr.1,hr.2⟩)⟩
    choose g hg hd using hgap
    have hinj : Function.Injective g := by
      intro a b he
      apply Subtype.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with hab | hba
      · exact Set.disjoint_left.mp (hd b) ⟨by rw [← he]; exact hg a,hab⟩ a.property.1.1
      · exact Set.disjoint_left.mp (hd a) ⟨by rw [he]; exact hg b,hba⟩ b.property.1.1
    have hJ : J.Countable := Set.countable_coe_iff.mp hinj.countable
    apply (hJ.union (Set.countable_singleton 0)).mono
    intro t ht
    by_cases h : t = 0
    · exact Or.inr h
    · exact Or.inl ⟨ht,h⟩
  have hmissing := Kyprianou.Ch06.WorkerC.maximumContactClosureDifferenceCountable X w hx hb
  apply (hcount.union hmissing).mono
  intro t ht
  rcases ht with h | h
  · exact Or.inr ⟨hH h.1,h.2⟩
  · exact Or.inl ⟨subset_closure h.1,h.2⟩
