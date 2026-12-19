-- Prove2me | solution 1 for CVQKD.Gaussian.radialOmittedIntegral_eq_radialTail
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:29.951618+00:00
-- url     : https://prove2.me/submissions/3268aae7-004a-463b-b766-8eb9a60a2adb

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope

noncomputable section

section
/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/

open MeasureTheory Set Filter
open scoped BigOperators
namespace CVQKD.Gaussian

private theorem manuscript_omitted_ae_eq (η : ℝ) :
    ((Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) \ (Icc 0 η ×ˢ Icc 0 η)) =ᵐ[volume.prod volume]
      omittedRegion η := by
  have hsq := Measure.set_prod_ae_eq
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ioo_ae_eq_Ico (a := (0:ℝ)) (b := 1)) (Ioo_ae_eq_Ico (a := (0:ℝ)) (b := 1))
  filter_upwards [hsq] with z hz
  apply propext
  change (z ∈ (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) ∧ z ∉ Icc 0 η ×ˢ Icc 0 η) ↔
    (z ∈ unitSquare ∧ (η < z.1 ∨ η < z.2))
  constructor
  · rintro ⟨hco, hout⟩
    have hop : z ∈ unitSquare := (show z ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 from hz.mpr hco)
    refine ⟨hop, ?_⟩
    by_contra h
    push Not at h
    exact hout ⟨⟨hco.1.1,h.1⟩,⟨hco.2.1,h.2⟩⟩
  · rintro ⟨hop,hout⟩
    refine ⟨hz.mp hop, ?_⟩
    intro hin
    rcases hout with h | h
    · exact (not_lt_of_ge hin.1.2) h
    · exact (not_lt_of_ge hin.2.2) h
end CVQKD.Gaussian
end

/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/
open MeasureTheory Set Filter
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem solution (n k : ℕ) (η : ℝ) :
    radialOmittedIntegral n k η = radialTail n k η :=
  setIntegral_congr_set (manuscript_omitted_ae_eq η)
