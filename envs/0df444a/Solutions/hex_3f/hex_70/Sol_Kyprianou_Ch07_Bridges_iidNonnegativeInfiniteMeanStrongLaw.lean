-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.iidNonnegativeInfiniteMeanStrongLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:09:31.963617+00:00
-- url     : https://prove2.me/submissions/764e392d-7c53-4243-b2e9-7a4f9725e0e2

import Theorems.hex_38.hex_87.Thm_Kyprianou_Ch01_iidRealMarkStrongLawBridge
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (hm : ∀ n, Measurable (Z n))
    (hi : iIndepFun Z P) (hId : ∀ n, P.map (Z n)=P.map (Z 0))
    (hNon : ∀ n w, 0≤Z n w)
    (hInf : (∫⁻ w,ENNReal.ofReal (Z 0 w) ∂P)=⊤) :
    ∀ᵐ w ∂P,Tendsto (fun n : Nat => (n:Real)⁻¹ * ∑ i ∈ Finset.range n,Z i w) atTop atTop := by
  let Y (k n : Nat) (w : Omega) := min (Z n w) (k:Real)
  have hY (k n : Nat) : Measurable (Y k n) := (hm n).min measurable_const
  have hInt (k : Nat) : Integrable (Y k 0) P := by
    apply (integrable_const (k:Real)).mono' (hY k 0).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hNon 0 w) (Nat.cast_nonneg k))]
      exact min_le_right _ _
  have hI (k : Nat) : iIndepFun (Y k) P :=
    hi.comp (fun _ x => min x (k:Real)) (fun _ => measurable_id.min measurable_const)
  have hL (k n : Nat) : IdentDistrib (Y k n) (Y k 0) P P := by
    have he : IdentDistrib (Z n) (Z 0) P P :=
      ⟨(hm n).aemeasurable,(hm 0).aemeasurable,hId n⟩
    exact he.comp (measurable_id.min measurable_const)
  have hS (k : Nat) := Kyprianou.Ch01.iidRealMarkStrongLawBridge P
    (Y k) (hInt k) (hI k) (hL k)
  have hAll : ∀ᵐ w ∂P,∀ k : Nat,
      Tendsto (fun n : Nat => (n:Real)⁻¹*∑ i ∈ Finset.range n,Y k i w)
        atTop (nhds (∫ v,Y k 0 v ∂P)) := ae_all_iff.2 hS
  let M (k : Nat) := ∫⁻ w,ENNReal.ofReal (Y k 0 w) ∂P
  have hM (k : Nat) : M k < ⊤ := by
    calc
      M k ≤ ∫⁻ _ : Omega,ENNReal.ofReal (k:Real) ∂P :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal (k:Real) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hTop : (⨆ k : Nat,M k)=⊤ := by
    rw [← lintegral_iSup (fun k => (hY k 0).ennreal_ofReal)]
    · have he (w : Omega) : (⨆ k : Nat,ENNReal.ofReal (Y k 0 w))=ENNReal.ofReal (Z 0 w) := by
        apply le_antisymm (iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _))
        obtain ⟨k,hk⟩ := exists_nat_ge (Z 0 w)
        have hh : Y k 0 w=Z 0 w := min_eq_left hk
        calc
          ENNReal.ofReal (Z 0 w)=ENNReal.ofReal (Y k 0 w) := congrArg ENNReal.ofReal hh.symm
          _ ≤ _ := le_iSup (fun j : Nat => ENNReal.ofReal (Y j 0 w)) k
      simp_rw [he]
      exact hInf
    · intro k l hkl w
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hkl))
  filter_upwards [hAll] with w hw
  apply tendsto_atTop.2
  intro b
  have hb : ENNReal.ofReal (max b 0+1)<(⨆ k : Nat,M k) := by
    rw [hTop]
    exact ENNReal.ofReal_lt_top
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp hb
  have hMean : b < ∫ v,Y k 0 v ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun v => le_min (hNon 0 v) (Nat.cast_nonneg k))
      (hY k 0).aestronglyMeasurable]
    change b < (M k).toReal
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hM k).ne).2 hk
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    linarith [le_max_left b 0]
  filter_upwards [(tendsto_order.1 (hw k)).1 b hMean] with n hn
  apply hn.le.trans
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => min_le_left _ _)
  positivity
