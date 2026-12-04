-- Prove2me | solution 1 for admissibleZeroStartClockFiniteInverseRangeEqContactClosureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:20:39.504406+00:00
-- url     : https://prove2.me/submissions/d59606f6-b8b1-4c78-b76d-704a745b8919

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

private theorem centeredClosedIntervalSubsetBall
    (u δ : NNReal) (ε : ℝ) (hδ : (δ : ℝ) < ε) :
    Icc (u-δ) (u+δ) ⊆ Metric.ball u ε := by
  intro x hx
  change dist x u < ε
  change |(x:ℝ)-(u:ℝ)| < ε
  have hu : (x : ℝ) ≤ (u:ℝ) + (δ:ℝ) := by exact_mod_cast hx.2
  have hl : (u:ℝ) - (δ:ℝ) ≤ (x:ℝ) := by
    by_cases h : δ ≤ u
    · simpa only [NNReal.coe_sub h] using (show (↑(u-δ):ℝ) ≤ ↑x from hx.1)
    · have hh : (u:ℝ) ≤ (δ:ℝ) := by exact_mod_cast (le_of_not_ge h)
      linarith [x.2]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem stieltjesSupportEqualsClosedFiniteInverseRangeV1
    (f : StieltjesFunction NNReal) (T : ℝ → WithTop NNReal)
    (h0 : f 0 = 0)
    (hBefore : ∀ (l : ℝ), 0 ≤ l → ∀ u : NNReal, (u : WithTop NNReal) < T l → f u ≤ l)
    (hAfter : ∀ (l : ℝ), 0 ≤ l → ∀ u : NNReal, T l < (u : WithTop NNReal) → l < f u)
    (hUpper : ∀ (l : ℝ), 0 ≤ l → ∀ u : NNReal, l < f u → T l ≤ (u : WithTop NNReal)) :
    f.measure.support = closure {u : NNReal | ∃ l : ℝ, 0 ≤ l ∧ T l = (u : WithTop NNReal)} := by
  let R := {u : NNReal | ∃ l : ℝ, 0 ≤ l ∧ T l = (u : WithTop NNReal)}
  change f.measure.support = closure R
  have hZero : f.measure ({0} : Set NNReal) = 0 := by
    have hb : IsBot (0 : NNReal) := fun x => (show (0 : NNReal) ≤ x from bot_le)
    rw [← botSet_eq_singleton_of_isBot hb, f.measure_botSet]
  have hGrow (a b : NNReal) (hab : a ≤ b) (h : f a < f b) :
      ∃ u ∈ Icc a b, u ∈ R := by
    have hf0 : 0 ≤ f a := h0 ▸ f.mono ((show (0 : NNReal) ≤ a from bot_le))
    have ht := hUpper (f a) hf0 b h
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top) ht)
    have hul : a ≤ u := by
      by_contra! hh
      exact (not_lt_of_ge le_rfl) (hAfter (f a) hf0 a (hu ▸ WithTop.coe_lt_coe.mpr hh))
    refine ⟨u,⟨hul,?_⟩,f a,hf0,hu.symm⟩
    exact WithTop.coe_le_coe.mp (hu.symm ▸ ht)
  apply Subset.antisymm
  · intro u hu
    by_contra hn
    have hU : (closure R)ᶜ ∈ 𝓝 u := isClosed_closure.isOpen_compl.mem_nhds hn
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
    let δ : NNReal := ⟨ε/2, by positivity⟩
    let a := u-δ
    let b := u+δ
    have hδ : 0 < δ := by change 0 < ε/2; linarith
    have hb : u < b := lt_add_of_pos_right u hδ
    have ha : a ≤ u := tsub_le_self
    have hsub : Icc a b ⊆ (closure R)ᶜ :=
      (centeredClosedIntervalSubsetBall u δ ε (by change ε/2 < ε; linarith)).trans hBall
    have hEq : f b = f a := by
      apply le_antisymm _ (f.mono (ha.trans hb.le))
      by_contra! hh
      obtain ⟨x,hx,hR⟩ := hGrow a b (ha.trans hb.le) hh
      exact hsub hx (subset_closure hR)
    by_cases hp : 0 < u
    · have hau : a < u := tsub_lt_self hp hδ
      have hpos := (Measure.mem_support_iff_forall u).mp hu (Ioc a b) (Ioc_mem_nhds hau hb)
      rw [f.measure_Ioc,hEq,sub_self,ENNReal.ofReal_zero] at hpos
      exact (lt_irrefl (0:ENNReal)) hpos
    · have hu0 : u = 0 := le_antisymm (le_of_not_gt hp) ((show (0 : NNReal) ≤ u from bot_le))
      have ha0 : a = 0 := le_antisymm (ha.trans_eq hu0) ((show (0 : NNReal) ≤ a from bot_le))
      have hpos := (Measure.mem_support_iff_forall u).mp hu (Iic b) (Iic_mem_nhds hb)
      have hset : Iic b = {0} ∪ Ioc a b := by
        ext x
        rw [ha0, mem_union,mem_singleton_iff,mem_Ioc,mem_Iic]
        constructor
        · intro hx
          rcases ((show (0 : NNReal) ≤ x from bot_le)).eq_or_lt with he | ht
          · exact Or.inl he.symm
          · exact Or.inr ⟨ht,hx⟩
        · rintro (rfl | hx)
          · exact (show (0 : NNReal) ≤ b from bot_le)
          · exact hx.2
      rw [hset] at hpos
      have he := measure_union_le ({0}:Set NNReal) (Ioc a b) (μ := f.measure)
      rw [hZero,f.measure_Ioc,hEq,sub_self,ENNReal.ofReal_zero,add_zero] at he
      exact (not_lt_of_ge he) hpos
  · apply closure_minimal _ Measure.isClosed_support
    intro u hu
    obtain ⟨l,hl,hu⟩ := hu
    apply (Measure.mem_support_iff_forall u).mpr
    intro U hU
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
    let δ : NNReal := ⟨ε/2, by positivity⟩
    let a := u-δ
    let b := u+δ
    have hδ : 0 < δ := by change 0 < ε/2; linarith
    have hb : u < b := lt_add_of_pos_right u hδ
    have hLa : f a ≤ l := by
      by_cases hp : 0 < u
      · exact hBefore l hl a (hu.symm ▸ WithTop.coe_lt_coe.mpr (tsub_lt_self hp hδ))
      · have ha0 : a = 0 := le_antisymm (tsub_le_self.trans (le_of_not_gt hp)) ((show (0 : NNReal) ≤ a from bot_le))
        simpa [ha0,h0] using hl
    have hLb : l < f b := hAfter l hl b (hu.symm ▸ WithTop.coe_lt_coe.mpr hb)
    have hpos : 0 < f.measure (Ioc a b) := by
      rw [f.measure_Ioc,ENNReal.ofReal_pos]
      exact sub_pos.mpr (hLa.trans_lt hLb)
    refine hpos.trans_le (measure_mono ?_)
    exact (fun x hx => hBall (centeredClosedIntervalSubsetBall u δ ε
      (by change ε/2 < ε; linarith) ⟨hx.1.le,hx.2⟩))

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (h0 : L 0 w = 0) (hL : Monotone (fun t => L t w))
    (hSupp : HasLocalTimeSupportAtMaximum X L w) :
    closure {u : NNReal | ∃ l : NNReal, inverseLocalTime L l w = (u : WithTop NNReal)} =
      closure (MaximumContactTimes X w) := by
  obtain ⟨f,hf,hSupp⟩ := hSupp
  have hf0 : f 0 = 0 := by simp [hf,h0]
  simp only [h0,NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero] at hSupp
  let T (l : ℝ) := inverseLocalTime L l.toNNReal w
  have hUf (l : ℝ) (hl : 0 ≤ l) (u : NNReal) (h : l < f u) : T l ≤ (u : WithTop NNReal) := by
    have hH : l.toNNReal < L u w := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hl, ← hf]
      exact h
    change inverseLocalTime L l.toNNReal w ≤ (u : WithTop NNReal)
    unfold inverseLocalTime
    exact sInf_le ⟨u,hH,rfl⟩
  have hB (l : ℝ) (hl : 0 ≤ l) (u : NNReal) (h : (u : WithTop NNReal) < T l) : f u ≤ l := by
    exact le_of_not_gt (fun hc => (not_le_of_gt h) (hUf l hl u hc))
  have hA (l : ℝ) (hl : 0 ≤ l) (u : NNReal) (h : T l < (u : WithTop NNReal)) : l < f u := by
    change inverseLocalTime L l.toNNReal w < (u : WithTop NNReal) at h
    change sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | l.toNNReal < L v w}) <
      (u : WithTop NNReal) at h
    obtain ⟨y,hy,hvu⟩ := sInf_lt_iff.mp h
    obtain ⟨v,hv,he⟩ := hy
    rw [← he] at hvu
    have hV : v ≤ u := (WithTop.coe_lt_coe.mp hvu).le
    rw [hf, ← Real.coe_toNNReal l hl, NNReal.coe_lt_coe]
    exact hv.trans_le (hL hV)
  have hRange := stieltjesSupportEqualsClosedFiniteInverseRangeV1 f T hf0 hB hA hUf
  rw [← hSupp, hRange]
  congr 1
  ext u
  constructor
  · rintro ⟨l,he⟩
    refine ⟨(l:ℝ),l.2,?_⟩
    simpa [T] using he
  · rintro ⟨l,_,he⟩
    exact ⟨l.toNNReal,he⟩
