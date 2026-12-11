-- Prove2me | solution 1 for Mata2024.Bridges.bVZeroDrawdownWindowIff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:50:39.444233+00:00
-- url     : https://prove2.me/submissions/47550628-44c6-4842-98d1-07bd146418c2

import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0=0)
    (b : ℝ) (hb : 0 ≤ b) (T : ℝ≥0)
    (hSum : ∀ t : ℝ≥0,Summable (fun s : Ioc (0:ℝ≥0) t => |X s-leftLim X s|))
    (hSplit : ∀ t : ℝ≥0, X t = b*(t:ℝ)+∑' s : Ioc (0:ℝ≥0) t,(X s-leftLim X s)) :
    (∀ t ∈ Ioc (0:ℝ≥0) T, leftLim X t ≤ X t) ↔
      ∀ t ≤ T, LevyExtrema.SBA.runSup X t = X t := by
  have hSum' : ∀ t : ℝ≥0, Summable (fun s : Ioc (0:ℝ≥0) t => (X s-leftLim X s)) :=
    fun t => Summable.of_abs (hSum t)
  -- inclusion map
  obtain ⟨inc, hinc⟩ : ∃ f : ∀ s t : ℝ≥0, s ≤ t → Ioc (0:ℝ≥0) s → Ioc (0:ℝ≥0) t,
      ∀ s t h x, (f s t h x).1 = x.1 :=
    ⟨fun s t hst x => ⟨x.1, x.2.1, x.2.2.trans hst⟩, fun _ _ _ _ => rfl⟩
  have incinj : ∀ s t (h : s ≤ t), Injective (inc s t h) := by
    intro s t h x y hxy
    have hv : (inc s t h x).1 = (inc s t h y).1 := congrArg Subtype.val hxy
    rw [hinc, hinc] at hv
    exact Subtype.ext hv
  constructor
  · intro H t ht
    have hmono : ∀ s u : ℝ≥0, s ≤ u → u ≤ T → X s ≤ X u := by
      intro s u hsu huT
      have hJ : ∑' x : Ioc (0:ℝ≥0) s, (X x - leftLim X x) ≤ ∑' x : Ioc (0:ℝ≥0) u, (X x - leftLim X x) := by
        refine (hSum' s).tsum_le_tsum_of_inj (inc s u hsu) (incinj s u hsu) ?_ ?_ (hSum' u)
        · intro x _
          have := H x.1 ⟨x.2.1, x.2.2.trans huT⟩
          linarith
        · intro x; rw [hinc]
      rw [hSplit s, hSplit u]
      have : (s:ℝ) ≤ u := by exact_mod_cast hsu
      nlinarith
    unfold LevyExtrema.SBA.runSup
    apply IsGreatest.csSup_eq
    refine ⟨⟨t, ⟨zero_le, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨s, ⟨_, hs⟩, rfl⟩
    exact hmono s t hs ht
  · intro H t ht
    have hbdd : ∀ u : ℝ≥0, BddAbove (X '' Icc 0 u) := by
      intro u
      refine ⟨b * u + ∑' x : Ioc (0:ℝ≥0) u, |X x - leftLim X x|, ?_⟩
      rintro _ ⟨s, ⟨_, hs⟩, rfl⟩
      rw [hSplit s]
      have h1 : ∑' x : Ioc (0:ℝ≥0) s, (X x - leftLim X x) ≤ ∑' x : Ioc (0:ℝ≥0) s, |X x - leftLim X x| :=
        (hSum' s).tsum_le_tsum (fun x => le_abs_self _) (hSum s)
      have h2 : ∑' x : Ioc (0:ℝ≥0) s, |X x - leftLim X x| ≤ ∑' x : Ioc (0:ℝ≥0) u, |X x - leftLim X x| := by
        refine (hSum s).tsum_le_tsum_of_inj (inc s u hs) (incinj s u hs) ?_ ?_ (hSum u)
        · intro x _; exact abs_nonneg _
        · intro x; rw [hinc]
      have : (s:ℝ) ≤ u := by exact_mod_cast hs
      nlinarith
    have hle : ∀ s, s ≤ t → X s ≤ X t := by
      intro s hs
      have := H t (ht.2)
      unfold LevyExtrema.SBA.runSup at this
      rw [← this]
      exact le_csSup (hbdd t) ⟨s, ⟨zero_le, hs⟩, rfl⟩
    obtain ⟨l, hl⟩ := (hX t).2
    haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
    have hll : leftLim X t = l := leftLim_eq_of_tendsto hl
    rw [hll]
    refine le_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hle s (le_of_lt hs)
