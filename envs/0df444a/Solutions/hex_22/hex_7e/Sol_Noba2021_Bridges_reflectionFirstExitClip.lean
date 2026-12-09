-- Prove2me | solution 1 for Noba2021.Bridges.reflectionFirstExitClip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:56:23.612651+00:00
-- url     : https://prove2.me/submissions/ea6bb33a-4d60-45eb-8848-57be69950a13

import Theorems.hex_74.hex_f5.Thm_Noba2021_Bridges_bandContainedPrefixNoCash
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_6c.hex_c6.Thm_Noba2021_Bridges_stieltjesPostJumpClip
import Mathlib
open MeasureTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (a t : ℝ) (hY : PathHyp Y a)
    (L R : StieltjesFunction ℝ)
    (hL0 : ∀ s < 0, L s = 0) (hR0 : ∀ s < 0, R s = 0)
    (hband : ∀ s, Y s-L s+R s ∈ Icc 0 a)
    (hL : L.measure {s | Y s-L s+R s < a} = 0)
    (hR : R.measure {s | 0 < Y s-L s+R s} = 0)
    (hbefore : ∀ s < t, Y s ∈ Icc 0 a) :
    (∀ s < t, L s = 0 ∧ R s = 0) ∧
    L t = max 0 (Y t-a) ∧ R t = max 0 (-Y t) ∧
      Y t-L t+R t = min a (max 0 (Y t)) := by
  obtain ⟨hl,hr⟩ := Noba2021.Bridges.largerBandCanonicalMatch Y a hY L R hL0 hR0 hband hL hR
  have hh (s : ℝ) (hs : s < t) : L s = 0 ∧ R s = 0 := by
    have H := Noba2021.Bridges.bandContainedPrefixNoCash Y a s
      (fun u hu => hbefore u (hu.trans_lt hs)) s le_rfl
    exact ⟨(congrFun hl s).trans H.1,(congrFun hr s).trans H.2⟩
  have hLpre : leftLim L t = 0 := by
    apply tendsto_nhds_unique (L.mono.tendsto_leftLim t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hh s hs).1.symm
  have hRpre : leftLim R t = 0 := by
    apply tendsto_nhds_unique (R.mono.tendsto_leftLim t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hh s hs).2.symm
  refine ⟨hh,?_⟩
  simpa only [hLpre,hRpre,sub_zero,add_zero] using
    Noba2021.Bridges.stieltjesPostJumpClip Y L R a t hY.pos hband hL hR
