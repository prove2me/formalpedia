-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.post_contact_workload_unique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:16:53.455933+00:00
-- url     : https://prove2.me/submissions/d401b731-6a2a-4dcb-ac50-9b5191311c14

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology

private theorem regulatorStieltjes_eq_stieltjes {Ω : Type} (R : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hm : Monotone (fun t => R t ω))
    (hr : ∀ t, ContinuousWithinAt (fun s => R s ω) (Ici t) t) :
    ∃ f : StieltjesFunction ℝ, (⇑f = fun t => R t.toNNReal ω) ∧
      Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes R ω = f.measure := by
  let r : ℝ → ℝ := fun t => R t.toNNReal ω
  have hm' : Monotone r := fun _ _ hab => hm (Real.toNNReal_mono hab)
  refine ⟨hm'.stieltjesFunction, ?_, ?_⟩
  · funext t
    rw [hm'.stieltjesFunction_eq]
    have ht : ContinuousWithinAt r (Ici t) t :=
      (hr t.toNNReal).comp continuous_real_toNNReal.continuousWithinAt
        (fun _ hs => Real.toNNReal_mono hs)
    rw [← hm'.continuousWithinAt_Ioi_iff_rightLim_eq, continuousWithinAt_Ioi_iff_Ici]
    exact ht
  · unfold Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes
    rw [dif_pos hm']

private theorem monotonePostComparison (A B : ℝ → ℝ) (hA : Monotone A) (hB : Monotone B)
    (h0 : A 0 ≤ B 0)
    (hinterval : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (∀ u ∈ Ioc s t, B u < A u) → A t = A s)
    (hatom : ∀ t : ℝ, 0 ≤ t → B t < A t → leftLim A t = A t) :
    ∀ t : ℝ, 0 ≤ t → A t ≤ B t := by
  intro t ht
  by_contra! h
  let K : Set ℝ := {u | 0 ≤ u ∧ u ≤ t ∧ A u ≤ B u}
  have hmem : 0 ∈ K := ⟨le_rfl, ht, h0⟩
  have hne : K.Nonempty := ⟨0, hmem⟩
  have hb : BddAbove K := ⟨t, fun _ h => h.2.1⟩
  let p := sSup K
  have hp0 : 0 ≤ p := le_csSup hb hmem
  have hpt : p ≤ t := csSup_le hne fun _ h => h.2.1
  have hpos : ∀ u ∈ Ioc p t, B u < A u := by
    intro u hu
    by_contra! hAB
    have hmem' : u ∈ K := ⟨hp0.trans hu.1.le, hu.2, hAB⟩
    exact hu.1.not_ge (le_csSup hb hmem')
  have hAt : A t = A p := hinterval p t hp0 hpt hpos
  have hbad : B p < A p := (hB hpt).trans_lt (hAt ▸ h)
  have hpnot : p ∉ K := fun h => hbad.not_ge h.2.2
  have hlim : leftLim A p ≤ leftLim B p := by
    rw [hA.leftLim_eq_sSup]
    refine csSup_le ((nonempty_Iio (a := p)).image A) ?_
    rintro _ ⟨v, (hv : v < p), rfl⟩
    obtain ⟨r, hr, hvr⟩ := exists_lt_of_lt_csSup hne hv
    have hrp : r < p := (le_csSup hb hr).lt_of_ne fun e => hpnot (by change sSup K ∈ K; rw [← e]; exact hr)
    exact (hA hvr.le).trans (hr.2.2.trans (hB.le_leftLim hrp))
  exact hbad.not_ge ((hatom p hp0 hbad ▸ hlim).trans (hB.leftLim_le le_rfl))

private theorem postStieltjes_noIncrease {Ω : Type} (R : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hm : Monotone (fun t => R t ω))
    (hr : ∀ t, ContinuousWithinAt (fun s => R s ω) (Ici t) t)
    (E : Set ℝ) (hE : Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes R ω E = 0) :
    (∀ s t : ℝ, s ≤ t → Ioc s t ⊆ E → R t.toNNReal ω = R s.toNNReal ω) ∧
    (∀ t ∈ E, leftLim (fun s : ℝ => R s.toNNReal ω) t = R t.toNNReal ω) := by
  obtain ⟨f, hf, hμ⟩ := regulatorStieltjes_eq_stieltjes R ω hm hr
  constructor
  · intro s t hst hsub
    have hh := measure_mono
      (μ := Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes R ω) hsub
    rw [hE, hμ, f.measure_Ioc] at hh
    have hle := sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hh))
    exact congrFun hf t ▸ congrFun hf s ▸ le_antisymm hle (f.mono hst)
  · intro t ht
    have hh := measure_mono
      (μ := Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes R ω)
      (singleton_subset_iff.mpr ht)
    rw [hE, hμ, f.measure_singleton] at hh
    have hle := sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hh))
    have he := le_antisymm (f.mono.leftLim_le le_rfl) hle
    simpa only [hf] using he

private theorem leftLim_add_monotone (a b : ℝ → ℝ) (ha : Monotone a) (hb : Monotone b)
    (t : ℝ) : leftLim (fun s => a s + b s) t = leftLim a t + leftLim b t :=
  leftLim_eq_of_tendsto ((ha.tendsto_leftLim t).add (hb.tendsto_leftLim t))

open Kyprianou.Ch08.StorageV2

private theorem storage_workload_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {input : ℝ≥0 → Ω → ℝ} {initial capacity : ℝ}
    (S T : Kyprianou.Ch08.StorageV2.MinimalCappedStorage P input initial capacity)
    (ω : Ω) (hS : ω ∈ S.good) (hT : ω ∈ T.good) (t : ℝ≥0) :
    S.workload t ω ≤ T.workload t ω := by
  let SL : ℝ → ℝ := fun t => S.lowerRegulator t.toNNReal ω
  let SU : ℝ → ℝ := fun t => S.upperRegulator t.toNNReal ω
  let TL : ℝ → ℝ := fun t => T.lowerRegulator t.toNNReal ω
  let TU : ℝ → ℝ := fun t => T.upperRegulator t.toNNReal ω
  have hSL := S.lowerMonotone ω hS
  have hSU := S.upperMonotone ω hS
  have hTL := T.lowerMonotone ω hT
  have hTU := T.upperMonotone ω hT
  have hmSL : Monotone SL := fun _ _ h => hSL _ _ (Real.toNNReal_mono h)
  have hmSU : Monotone SU := fun _ _ h => hSU _ _ (Real.toNNReal_mono h)
  have hmTL : Monotone TL := fun _ _ h => hTL _ _ (Real.toNNReal_mono h)
  have hmTU : Monotone TU := fun _ _ h => hTU _ _ (Real.toNNReal_mono h)
  let A : ℝ → ℝ := fun t => SL t + TU t
  let B : ℝ → ℝ := fun t => TL t + SU t
  have h0 : A 0 ≤ B 0 := by
    simp [A, B, SL, SU, TL, TU, S.lowerInitiallyZero ω hS, S.upperInitiallyZero ω hS,
      T.lowerInitiallyZero ω hT, T.upperInitiallyZero ω hT]
  have hbal (u : ℝ) :
      S.workload u.toNNReal ω - T.workload u.toNNReal ω = A u - B u := by
    rw [S.balance _ ω hS, T.balance _ ω hT]
    dsimp [A, B, SL, SU, TL, TU]
    linarith
  have hof (u : ℝ) (hu : 0 ≤ u) (h : B u < A u) :
      (u ∈ {s : ℝ | 0 ≤ s ∧ 0 < S.workload s.toNNReal ω}) ∧
        (u ∈ {s : ℝ | 0 ≤ s ∧ T.workload s.toNNReal ω < capacity}) := by
    have hs := (T.range u.toNNReal ω hT).1
    have htc := (S.range u.toNNReal ω hS).2
    have hv := hbal u
    exact ⟨⟨hu, by linarith⟩, ⟨hu, by linarith⟩⟩
  obtain ⟨hSint, hSatom⟩ := postStieltjes_noIncrease S.lowerRegulator ω hSL
    (fun s => ((S.regulatorWorkloadCadlag ω hS).2.1 s).1) _
    (S.lowerPostContact ω hS)
  obtain ⟨hTint, hTatom⟩ := postStieltjes_noIncrease T.upperRegulator ω hTU
    (fun s => ((T.regulatorWorkloadCadlag ω hT).2.2 s).1) _
    (T.upperPostContact ω hT)
  have hinterval (s u : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u)
      (hpos : ∀ v ∈ Ioc s u, B v < A v) : A u = A s := by
    have h1 : SL u = SL s := hSint s u hsu
      (fun _ hv => (hof _ (hs.trans hv.1.le) (hpos _ hv)).1)
    have h2 : TU u = TU s := hTint s u hsu
      (fun _ hv => (hof _ (hs.trans hv.1.le) (hpos _ hv)).2)
    exact congrArg₂ (· + ·) h1 h2
  have hatom (u : ℝ) (hu : 0 ≤ u) (hpos : B u < A u) : leftLim A u = A u := by
    obtain ⟨hS', hT'⟩ := hof u hu hpos
    rw [leftLim_add_monotone SL TU hmSL hmTU, hSatom u hS', hTatom u hT']
  have hcomp := monotonePostComparison A B (hmSL.add hmTU) (hmTL.add hmSU)
    h0 hinterval hatom (t : ℝ) t.coe_nonneg
  have hh := hbal (t : ℝ)
  rw [Real.toNNReal_coe] at hh
  linarith

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (input : ℝ≥0 → Ω → ℝ) (initial capacity : ℝ)
    (S T : Kyprianou.Ch08.StorageV2.MinimalCappedStorage P input initial capacity)
    (ω : Ω) (hS : ω ∈ S.good) (hT : ω ∈ T.good) (t : ℝ≥0) :
    S.workload t ω = T.workload t ω := by
  exact le_antisymm (storage_workload_le S T ω hS hT t) (storage_workload_le T S ω hT hS t)
