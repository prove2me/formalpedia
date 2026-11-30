-- Prove2me | solution 1 for ConformalRiskControl.jump_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:01:18.401131+00:00
-- url     : https://prove2.me/submissions/d25a3c77-8379-4cbe-927d-8aac5ca00d23

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

open MeasureTheory ProbabilityTheory Filter

namespace ConformalRiskControl

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (hm : 0 < m) (a b : ℝ) (hab : a < b) (B : ℝ) (L : Fin m → Ω → ℝ → ℝ)
    (hiid : IsIID P (Set.Icc a b) L) (hanti : ∀ i ω, AntitoneOn (L i ω) (Set.Icc a b))
    (hrc : ∀ i ω, IsRightContOn (Set.Icc a b) (L i ω))
    (hbd : ∀ᵐ ω ∂P, ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x ∧ L i ω x ≤ B)
    (hjump : ∀ i, ∀ x ∈ Set.Ioc a b, P {ω | 0 < jump (L i ω) x} = 0) :
    ∀ᵐ ω ∂P, ∀ x ∈ Set.Ioc a b, jump (empRisk fun i => L i ω) x ≤ B / m := by
  classical
  have randomCross (i : Fin m) (r : ℚ) (t : ℝ) (ht : t ∈ Set.Ioc a b) :
      P {ω | L i ω t < r ∧ (r:ℝ) < Function.leftLim (L i ω) t} = 0 := by
    apply measure_mono_null _ (hjump i t ht)
    intro ω h
    change 0 < Function.leftLim (L i ω) t - L i ω t
    exact sub_pos.mpr (h.1.trans h.2)
  have rationalWitness (i : Fin m) (ω : Ω) (t : ℝ) (h : 0 < jump (L i ω) t) :
      ∃ r : ℚ, L i ω t < r ∧ (r:ℝ) < Function.leftLim (L i ω) t :=
    exists_rat_btwn (sub_pos.mp h)
  have jumpAverage (ω : Ω) (hb : ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x ∧ L i ω x ≤ B)
      (x : ℝ) (hx : x ∈ Set.Ioc a b) :
      jump (empRisk fun i => L i ω) x = (∑ i, jump (L i ω) x) / m := by
    have ht (i : Fin m) : Tendsto (L i ω) (nhdsWithin x (Set.Iio x)) (nhds (Function.leftLim (L i ω) x)) := by
      obtain ⟨g,hg,he⟩ := (hanti i ω).exists_antitone_extension
        (show BddBelow (L i ω '' Set.Icc a b) from ⟨0,by rintro _ ⟨t,ht,rfl⟩; exact (hb i t ht).1⟩)
        (show BddAbove (L i ω '' Set.Icc a b) from ⟨B,by rintro _ ⟨t,ht,rfl⟩; exact (hb i t ht).2⟩)
      have eq : g =ᶠ[nhdsWithin x (Set.Iio x)] L i ω := by
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with t ht ht'
        exact (he ⟨ht'.le, (show t < x from ht).le.trans hx.2⟩).symm
      have H := (hg.tendsto_leftLim x).congr' eq
      rwa [leftLim_eq_of_tendsto H]
    have H := (tendsto_finsetSum Finset.univ fun i _ => ht i).div_const (m:ℝ)
    unfold jump empRisk
    rw [leftLim_eq_of_tendsto H, Finset.sum_sub_distrib, sub_div]
  have reduce (ω : Ω) (hb : ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x ∧ L i ω x ≤ B)
      (x : ℝ) (hx : x ∈ Set.Ioc a b)
      (hdis : ∀ i j, 0 < jump (L i ω) x → 0 < jump (L j ω) x → i = j) :
      jump (empRisk fun i => L i ω) x ≤ B / m := by
    rw [jumpAverage ω hb x hx]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    have hx' : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2⟩
    have hB := (hb ⟨0,hm⟩ x hx').1.trans (hb ⟨0,hm⟩ x hx').2
    by_cases H : ∃ i, 0 < jump (L i ω) x
    · obtain ⟨i,hi⟩ := H
      have he : ∀ᶠ t in nhdsWithin x (Set.Iio x), L i ω t ≤ B := by
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with t ht ha
        exact (hb i t ⟨ha.le,(show t < x from ht).le.trans hx.2⟩).2
      have hleft : Function.leftLim (L i ω) x ≤ B := by
        by_cases H : ∃ y, Tendsto (L i ω) (nhdsWithin x (Set.Iio x)) (nhds y)
        · exact le_of_tendsto (tendsto_leftLim_of_tendsto H) he
        · rw [leftLim_eq_of_not_tendsto _ H]
          exact (hb i x hx').2
      calc
        _ ≤ ∑ j : Fin m, (if j = i then B else 0) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs with e
          · subst j; unfold jump; linarith [(hb i x hx').1]
          · exact le_of_not_gt (fun hj => e (hdis _ _ hj hi))
        _ = B := by simp
    · push_neg at H
      exact (Finset.sum_nonpos fun i _ => H i).trans hB
  let Q := {q : ℚ // (q : ℝ) ∈ Set.Ioo a b}
  obtain ⟨q₀,hq₀,hq₁⟩ := exists_rat_btwn hab
  letI : Nonempty Q := ⟨⟨q₀,hq₀,hq₁⟩⟩
  let path (i : Fin m) (ω : Ω) (x : Set.Icc a b) := L i ω x
  let point (q : Q) : Set.Icc a b := ⟨(q.val : ℝ),q.property.1.le,q.property.2.le⟩
  let score (r : ℚ) (f : Set.Icc a b → ℝ) (q : Q) : ℝ :=
    if f (point q) < r then (point q).val else b
  let time (r : ℚ) (f : Set.Icc a b → ℝ) := ⨅ q : Q, score r f q
  have mt (r : ℚ) : Measurable (time r) := by
    apply Measurable.iInf
    intro q
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
      measurable_const measurable_const
  have mp (i : Fin m) : Measurable (path i) :=
    measurable_pi_lambda _ fun x => hiid.1 i x x.property
  have locate (i : Fin m) (ω : Ω) (x : ℝ) (hx : x ∈ Set.Ioc a b) (r : ℚ)
      (hr : L i ω x < r ∧ (r:ℝ) < Function.leftLim (L i ω) x) :
      time r (path i ω) = x := by
    have hb₁ : BddBelow (L i ω '' Set.Icc a b) := by
      refine ⟨L i ω b, ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact hanti i ω hz ⟨hab.le,le_rfl⟩ hz.2
    have hb₂ : BddAbove (L i ω '' Set.Icc a b) := by
      refine ⟨L i ω a, ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact hanti i ω ⟨le_rfl,hab.le⟩ hz hz.1
    obtain ⟨g,hg,he⟩ := (hanti i ω).exists_antitone_extension hb₁ hb₂
    have eq : g =ᶠ[nhdsWithin x (Set.Iio x)] L i ω := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with z hz ha
      exact (he ⟨ha.le,(show z < x from hz).le.trans hx.2⟩).symm
    have hl := leftLim_eq_of_tendsto ((hg.tendsto_leftLim x).congr' eq)
    have lower (q : Q) : x ≤ score r (path i ω) q := by
      dsimp only [score]
      split_ifs with h
      · by_contra! hq
        have hh := hg.leftLim_le hq
        rw [← hl, ← he (point q).property] at hh
        exact (hr.2.trans_le hh).not_ge (le_of_lt h)
      · exact hx.2
    have bound := (show BddBelow (Set.range (score r (path i ω))) from
      ⟨x,Set.forall_mem_range.mpr lower⟩)
    apply le_antisymm _ (le_ciInf lower)
    by_contra! bad
    have tb : time r (path i ω) ≤ b := by
      refine (ciInf_le bound (⟨q₀,hq₀,hq₁⟩ : Q)).trans ?_
      simp only [score]
      split_ifs
      · exact hq₁.le
      · exact le_rfl
    obtain ⟨q,hxq,hqt⟩ := exists_rat_btwn bad
    let k : Q := ⟨q,hx.1.trans hxq,hqt.trans_le tb⟩
    have less : path i ω (point k) < r :=
      (hanti i ω ⟨hx.1.le,hx.2⟩ (point k).property hxq.le).trans_lt hr.1
    have hk := ciInf_le bound k
    rw [show score r (path i ω) k = (q:ℝ) by simp [score,less,point,k]] at hk
    exact hqt.not_ge hk
  have pair (i j : Fin m) (r s : ℚ) : ∀ᵐ ω ∂P, ∀ x ∈ Set.Ioc a b, i ≠ j →
      time r (path i ω) = x → time s (path j ω) = x → ¬ 0 < jump (L i ω) x := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ hn => (hn hij).elim
    let X := time r ∘ path i
    let Y := time s ∘ path j
    have hX : Measurable X := (mt r).comp (mp i)
    have hY : Measurable Y := (mt s).comp (mp j)
    have hind : IndepFun X Y P := (hiid.2.1.indepFun hij).comp (mt r) (mt s)
    let ν := P.map Y
    let A : Set ℝ := {x | 0 < ν {x}}
    have hc : A.Countable := by
      simpa [A] using (Measure.countable_meas_level_set_pos (μ := ν) (measurable_id : Measurable (id : ℝ → ℝ)))
    have hgood : ∀ᵐ ω ∂P, ∀ x ∈ A, x ∈ Set.Ioc a b → ¬ 0 < jump (L i ω) x := by
      apply (ae_ball_iff hc).2
      intro x _
      by_cases hx : x ∈ Set.Ioc a b
      · have h : ∀ᵐ ω ∂P, ¬ 0 < jump (L i ω) x := by
          simpa only [ae_iff,not_not] using hjump i x hx
        exact h.mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hx h).elim
    let good (z : ℝ × ℝ) := z.1 ≠ z.2 ∨ z.1 ∈ A
    have mg : MeasurableSet {z | good z} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl.union
        (measurable_fst hc.measurableSet)
    have prod : ∀ᵐ z ∂(P.map X).prod ν, good z := by
      apply (Measure.ae_prod_iff_ae_ae mg).2
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ A
      · exact Eventually.of_forall fun _ => Or.inr hx
      · have hz : ν {x} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hx)
        have hn : ∀ᵐ y ∂ν, y ∉ ({x} : Set ℝ) := by
          simpa [ae_iff] using hz
        exact hn.mono fun y hy => Or.inl fun e => hy (Set.mem_singleton_iff.mpr e.symm)
    rw [← hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable] at prod
    have diag := ae_of_ae_map (hX.prodMk hY).aemeasurable prod
    filter_upwards [diag,hgood] with ω hd hg
    intro x hx _ ex ey
    change X ω = x at ex
    change Y ω = x at ey
    change X ω ≠ Y ω ∨ X ω ∈ A at hd
    rw [ex,ey] at hd
    exact hg x (hd.resolve_left (fun h => h rfl)) hx
  have allPair : ∀ᵐ ω ∂P, ∀ i j r s, ∀ x ∈ Set.Ioc a b, i ≠ j →
      time r (path i ω) = x → time s (path j ω) = x → ¬ 0 < jump (L i ω) x := by
    simpa only [ae_all_iff] using pair
  filter_upwards [allPair,hbd] with ω h hb
  intro x hx
  apply reduce ω hb x hx
  intro i j hi hj
  by_contra hn
  obtain ⟨r,hr⟩ := rationalWitness i ω x hi
  obtain ⟨s,hs⟩ := rationalWitness j ω x hj
  exact h i j r s x hx hn (locate i ω x hx r hr) (locate j ω x hx s hs) hi

end ConformalRiskControl
