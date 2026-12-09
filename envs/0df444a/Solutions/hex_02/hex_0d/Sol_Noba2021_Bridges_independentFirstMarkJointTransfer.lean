-- Prove2me | solution 1 for Noba2021.Bridges.independentFirstMarkJointTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:05.007312+00:00
-- url     : https://prove2.me/submissions/cc946d33-ff7a-42cf-bd29-a8a9cd2072ab

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (T J : Ξ → ℝ) (hT : AEMeasurable T R) (hJ : AEMeasurable J R)
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hLaw : R.map (fun ω => (T ω,J ω))=ρ.prod μ)
    (g : Ω×(ℝ×ℝ) → ℝ) (hg : Measurable g) :
    (∫ p : Ω×Ξ,g (p.1,(T p.2,J p.2)) ∂P.prod R)=
      (∫ z : Ω×(ℝ×ℝ),g z ∂P.prod (ρ.prod μ)) := by
  let W (ω : Ξ) := (T ω,J ω)
  have hW : AEMeasurable W R := hT.prodMk hJ
  let Q (p : Ω×Ξ) := (p.1,W p.2)
  have hQ : AEMeasurable Q (P.prod R) :=
    measurable_fst.aemeasurable.prodMk (hW.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  let W' := hW.mk W
  let Q' (p : Ω×Ξ) := (p.1,W' p.2)
  have he : Q =ᵐ[P.prod R] Q' :=
    (Measure.quasiMeasurePreserving_snd.ae_eq hW.ae_eq_mk).mono
      (fun p hp => congrArg (Prod.mk p.1) hp)
  have H := Measure.map_prod_map P R measurable_id hW.measurable_mk
  change (P.map id).prod (R.map W')=(P.prod R).map Q' at H
  rw [Measure.map_id,← Measure.map_congr hW.ae_eq_mk,hLaw,← Measure.map_congr he] at H
  change (∫ p,g (Q p) ∂P.prod R)=_
  rw [← integral_map hQ hg.aestronglyMeasurable,← H]
