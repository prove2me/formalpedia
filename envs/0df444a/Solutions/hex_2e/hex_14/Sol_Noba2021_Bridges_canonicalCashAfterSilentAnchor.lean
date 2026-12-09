-- Prove2me | solution 1 for Noba2021.Bridges.canonicalCashAfterSilentAnchor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:15:20.433239+00:00
-- url     : https://prove2.me/submissions/b9b3f15d-7bbe-432b-91b4-7f57a94ed644

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_22.hex_7e.Thm_Noba2021_Bridges_reflectionFirstExitClip
import Theorems.hex_8c.hex_74.Thm_Noba2021_Bridges_barrierRestartBeforeCash
import Theorems.hex_f0.hex_ca.Thm_Noba2021_Bridges_discountedStieltjesTranslation
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (Y Z : ℝ → ℝ) (s a q : ℝ) (hy : PathHyp Y a)
    (hz : PathHyp Z a) (hm : Measurable Y)
    (hZ : ∀ t, Z t=if t<0 then 0 else Y (s+t))
    (L R : StieltjesFunction ℝ) (hL0 : ∀ t<0,L t=0) (hR0 : ∀ t<0,R t=0)
    (hb : ∀ t, Y t-L t+R t∈Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t<a}=0)
    (hR : R.measure {t | 0<Y t-L t+R t}=0)
    (hBefore : ∀ t<s, Y t∈Icc 0 a) :
    discountedIntegral q (fun t : ℝ≥0 => L t) =
       ENNReal.ofReal (Real.exp (-q*s))*discountedIntegral q (fun t : ℝ≥0 => Lst Z a t) ∧
    discountedIntegral q (fun t : ℝ≥0 => R t) =
       ENNReal.ofReal (Real.exp (-q*s))*discountedIntegral q (fun t : ℝ≥0 => Rst Z a t) := by
  have H := (Noba2021.Bridges.reflectionFirstExitClip Y a s hy L R hL0 hR0 hb hL hR hBefore).1
  have hK := Noba2021.Bridges.barrierRestartBeforeCash Y s a L R
    (fun t ht => (H t ht).1) (fun t ht => (H t ht).2) hb hL hR hm Z hZ hz
  have hCash (A : StieltjesFunction ℝ) (hA : ∀ t<0,A t=0) :
      discountedIntegral q (fun t : ℝ≥0 => A t)=
        ∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂A.measure := by
    change (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂pathMeasure (fun u : ℝ≥0 => A u))=_
    rw [(Noba2021.Bridges.atomStieltjesBridge A hA).1]
  obtain ⟨A,hA,hLA⟩ := Noba2021.Bridges.discountedStieltjesTranslation L s q
  obtain ⟨B,hB,hRB⟩ := Noba2021.Bridges.discountedStieltjesTranslation R s q
  have hA0 (t : ℝ) (ht : t<0) : A t=0 := (hA t).trans ((H _ (by linarith)).1)
  have hB0 (t : ℝ) (ht : t<0) : B t=0 := (hB t).trans ((H _ (by linarith)).2)
  have hAt : (fun t : ℝ≥0 => A t) = (fun t : ℝ≥0 => Lst Z a t) :=
    funext (fun t => (hA t).trans (hK t).1)
  have hBt : (fun t : ℝ≥0 => B t) = (fun t : ℝ≥0 => Rst Z a t) :=
    funext (fun t => (hB t).trans (hK t).2)
  constructor
  · rw [← hAt,hCash L hL0,hCash A hA0]
    exact hLA
  · rw [← hBt,hCash R hR0,hCash B hB0]
    exact hRB
