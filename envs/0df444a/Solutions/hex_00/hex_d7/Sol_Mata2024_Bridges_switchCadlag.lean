-- Prove2me | solution 1 for Mata2024.Bridges.switchCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:36:28.282837+00:00
-- url     : https://prove2.me/submissions/f53babe6-618f-4d27-b190-9a4c700ba1f7

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∀ᵐ ω ∂S.Pmap i, IsCadlag (fun t => S.X t ω) := by
  classical
  filter_upwards [Mata2024.Bridges.switchEpochBracket S hS i,hS.2.2.2.2.2.2.1 i,hS.2.2.2.2.2.2.2.2.1 i]
    with ω hB hFull hDriver
  obtain ⟨hStrict,_,_,_,hIndex⟩ := hB
  let ep (n : ℕ) := epoch S n ω
  let D (n : ℕ) := S.driver (n,S.state n ω) ω
  let B (n : ℕ) : ℝ := ∑ k ∈ Finset.range n,
    (S.driver (k,S.state k ω) ω (S.hold k ω) +
      S.mark (k,S.state k ω,S.state (k+1) ω) ω)
  have he (n : ℕ) (u : ℝ≥0) (h1 : ep n ≤ u) (h2 : u < ep (n+1)) :
      S.X u ω = B n + D n (u-ep n) := by
    rw [(hFull.2.2.2 u).2]
    have hn := (hIndex u n).mpr ⟨h1,h2⟩
    simp [concatenated,hn,B,D,ep]
  have hD (n : ℕ) : IsCadlag (D n) := (hDriver n (S.state n ω)).2
  have hc (n : ℕ) : Continuous (fun u : ℝ≥0 => u-ep n) := by fun_prop
  have hMono (n : ℕ) : Monotone (fun u : ℝ≥0 => u-ep n) := fun _ _ h => tsub_le_tsub_right h _
  have hStrictSub (n : ℕ) (s t : ℝ≥0) (hs : ep n ≤ s) (hst : s < t) : s-ep n < t-ep n := by
    show ((s-ep n:ℝ≥0):ℝ) < ((t-ep n:ℝ≥0):ℝ)
    rw [NNReal.coe_sub hs,NNReal.coe_sub (hs.trans hst.le)]
    exact sub_lt_sub_right (NNReal.coe_lt_coe.mpr hst) _
  have hEll (t : ℝ≥0) (n : ℕ) (h1 : ep n < t) (h2 : t ≤ ep (n+1)) :
      ∃ l : ℝ, Tendsto (fun u => S.X u ω) (𝓝[<] t) (𝓝 l) := by
    obtain ⟨l,hl⟩ := (hD n (t-ep n)).2
    have Hsub : Tendsto (fun u : ℝ≥0 => u-ep n) (𝓝[<] t) (𝓝[<] (t-ep n)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact ((hc n).tendsto t).mono_left nhdsWithin_le_nhds
      · have H : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo (ep n) t := Ioo_mem_nhdsLT h1
        exact H.mono (fun u hu => hStrictSub n u t hu.1.le hu.2)
    refine ⟨B n+l,?_⟩
    have H := (hl.comp Hsub).const_add (B n)
    refine H.congr' ?_
    have hf : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo (ep n) t := Ioo_mem_nhdsLT h1
    filter_upwards [hf] with u hu
    exact (he n u hu.1.le (hu.2.trans_le h2)).symm
  intro t
  let n := segmentIndex S t ω
  have hn := (hIndex t n).mp rfl
  change ep n ≤ t ∧ t < ep (n+1) at hn
  constructor
  · have hShift : ContinuousWithinAt (fun u : ℝ≥0 => u-ep n) (Ici t) t := (hc n).continuousWithinAt
    have Hcomp : ContinuousWithinAt (fun u : ℝ≥0 => D n (u-ep n)) (Ici t) t :=
      ContinuousWithinAt.comp (f := fun u : ℝ≥0 => u-ep n) (x := t) (hD n (t-ep n)).1 hShift
        (fun u hu => hMono n hu)
    have H := Hcomp.const_add (B n)
    have hFocus : ∀ᶠ u in 𝓝[≥] t, u < ep (n+1) :=
      nhdsWithin_le_nhds (Iio_mem_nhds hn.2)
    have hT : ∀ᶠ u in 𝓝[≥] t, u ∈ Ici t := self_mem_nhdsWithin
    have hx : S.X t ω = B n + D n (t-ep n) := he n t hn.1 hn.2
    change Tendsto (fun u => S.X u ω) (𝓝[≥] t) (𝓝 (S.X t ω))
    rw [hx]
    refine H.congr' ?_
    filter_upwards [hFocus,hT] with u hu hu'
    exact (he n u (hn.1.trans hu') hu).symm
  · rcases hn.1.eq_or_lt with heq | hp
    · cases hCase : n with
      | zero =>
        have ht : t = 0 := by rw [← heq,hCase]; simp [ep,epoch]
        have hZ : Tendsto (fun u => S.X u ω) (𝓝[<] (0:ℝ≥0)) (𝓝 (0:ℝ)) := by
          have hEmpty : Iio (0:ℝ≥0) = ∅ := by ext u; simp
          simp [hEmpty,nhdsWithin_empty]
        exact ⟨0,by simpa only [ht] using hZ⟩
      | succ k =>
        have h1 : ep k < t := by rw [← heq,hCase]; exact hStrict (Nat.lt_succ_self _)
        have h2 : t ≤ ep (k+1) := by rw [← heq,hCase]
        exact hEll t k h1 h2
    · exact hEll t n hp hn.2.le
