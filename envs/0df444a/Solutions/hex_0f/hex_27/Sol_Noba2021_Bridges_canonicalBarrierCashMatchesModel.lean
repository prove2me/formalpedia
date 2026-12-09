-- Prove2me | solution 1 for Noba2021.Bridges.canonicalBarrierCashMatchesModel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:15:29.27328+00:00
-- url     : https://prove2.me/submissions/cbc11ec5-01a7-441a-824c-04978d5fa2c7

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_97.Thm_Noba2021_Bridges_canonicalBarrierCashMeasurable
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    ∃ L R : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable L ∧ Measurable R ∧
      (∀ x : ℝ, ∀ p : ℝ≥0 → ℝ, IsCadlag p →
        let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
        L (x,p)=discountedIntegral q (fun t => Lst Y a t) ∧
        R (x,p)=discountedIntegral q (fun t => Rst Y a t)) ∧
      (∀ x : ℝ,
        (∫⁻ ω, L (x,fun t => M.X t ω) ∂P)=dividendNPV P q (barrier M a x) ∧
        (∫⁻ ω, R (x,fun t => M.X t ω) ∂P)=injectionNPV P q (barrier M a x)) := by
  obtain ⟨L,R,hL,hR,hF⟩ := Noba2021.Bridges.canonicalBarrierCashMeasurable a q ha hq
  refine ⟨L,R,hL,hR,hF,fun x => ?_⟩
  let π := barrier M a x
  have hh := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  have H : ∀ᵐ ω ∂P,
      L (x,fun t => M.X t ω)=discountedIntegral q (fun t => π.L t ω) ∧
      R (x,fun t => M.X t ω)=discountedIntegral q (fun t => π.R t ω) := by
    filter_upwards [hh.1.2.2,hh.2,M.levy.cadlag_ae] with ω ho hb hp
    let p (t : ℝ≥0) := M.X t ω
    let Q (t : ℝ≥0) := x+p t
    let Y (t : ℝ) := if t<0 then 0 else Q t.toNNReal
    have hY : PathHyp Y a := Noba2021.Bridges.initialAtomPathHyp p hp x a ha
    obtain ⟨A,B,hA0,hB0,hAB,hC,hAm,hBm,_⟩ :=
      Noba2021.Bridges.policyBarrierPathBundle Q _ _ a ha.le ho.1 ho.2.1 ho.2.2.1
        ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    obtain ⟨hAe,hBe⟩ := Noba2021.Bridges.largerBandCanonicalMatch Y a hY A B hA0 hB0 hC hAm hBm
    have hel : (fun t : ℝ≥0 => Lst Y a t) = fun t : ℝ≥0 => π.L t ω :=
      funext (fun t => (congrFun hAe (t:ℝ)).symm.trans (hAB t).1)
    have her : (fun t : ℝ≥0 => Rst Y a t) = fun t : ℝ≥0 => π.R t ω :=
      funext (fun t => (congrFun hBe (t:ℝ)).symm.trans (hAB t).2)
    obtain ⟨h₁,h₂⟩ := hF x p hp
    change L (x,p)=discountedIntegral q (fun t => Lst Y a t) at h₁
    change R (x,p)=discountedIntegral q (fun t => Rst Y a t) at h₂
    exact ⟨hel ▸ h₁,her ▸ h₂⟩
  exact ⟨lintegral_congr_ae (H.mono fun _ h => h.1),
    lintegral_congr_ae (H.mono fun _ h => h.2)⟩
