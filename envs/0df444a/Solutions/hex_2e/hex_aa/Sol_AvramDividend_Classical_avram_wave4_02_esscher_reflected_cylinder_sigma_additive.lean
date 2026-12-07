-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave4_02_esscher_reflected_cylinder_sigma_additive
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T14:03:56.695643+00:00
-- url     : https://prove2.me/submissions/0dbf70d8-ef48-4a85-9751-c16e33429f9f

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Theorems.hex_23.hex_e1.Thm_AvramDividend_Classical_avram_wave4_02_esscher_reflected_cylinder_content
import Theorems.hex_03.hex_18.Thm_AvramDividend_Classical_avram_wave4_02_esscher_reflected_projective_family   -- extra, Proved
import Theorems.hex_ca.hex_f2.Thm_MeasureTheory_isSigmaSubadditive_projectiveFamilyContent                    -- extra, Proved
open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (φ : ℝ) (hφ : 0 < φ) (hroot : X.ψ φ = q) :
    ∃ C : AddContent ℝ≥0∞
        (measurableCylinders (fun _ : ℝ≥0 => ℝ × ℝ)),
      C Set.univ = 1 ∧ C.IsSigmaSubadditive ∧
        ∀ (I : Finset ℝ≥0) (A : Set (I → ℝ × ℝ)),
          MeasurableSet A →
            C (cylinder I A) =
              (Measure.map
                (fun ω : Ω => fun i : I =>
                  (runningSup X (i : ℝ≥0) ω, reflectedSup X (i : ℝ≥0) ω))
                (P.withDensity (fun ω => ENNReal.ofReal
                  (Real.exp (φ * X.X ((I.sup id) + 1) ω -
                    ((((I.sup id) + 1 : ℝ≥0) : ℝ)) * X.ψ φ))))) A := by
  obtain ⟨C, hC1, hCcyl⟩ :=
    AvramDividend.Classical.avram_wave4_02_esscher_reflected_cylinder_content X q hq φ hφ hroot
  have hP :=
    AvramDividend.Classical.avram_wave4_02_esscher_reflected_projective_family X q hq φ hφ hroot
  let Fam : ∀ I : Finset ℝ≥0, Measure (I → ℝ × ℝ) :=
    fun I => Measure.map
      (fun ω : Ω => fun i : I =>
        (runningSup X (i : ℝ≥0) ω, reflectedSup X (i : ℝ≥0) ω))
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (φ * X.X ((I.sup id) + 1) ω -
          ((((I.sup id) + 1 : ℝ≥0) : ℝ)) * X.ψ φ))))
  have hPFam : IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 => ℝ × ℝ) Fam := hP
  -- Each Esscher density has finite integral (`= 1`), so the tilted measures are finite.
  haveI hfin : ∀ t : ℝ≥0, IsFiniteMeasure (P.withDensity (fun ω : Ω => ENNReal.ofReal
      (Real.exp (φ * X.X t ω - (t : ℝ) * X.ψ φ)))) := by
    intro t
    have hint : Integrable (fun ω : Ω => Real.exp (φ * X.X t ω - (t : ℝ) * X.ψ φ)) P := by
      have h1 : Integrable (fun ω : Ω => Real.exp (φ * X.X t ω)) P :=
        (X.laplace t φ hφ.le).1
      have heq : (fun ω : Ω => Real.exp (φ * X.X t ω - (t : ℝ) * X.ψ φ))
          = fun ω => Real.exp (-((t : ℝ) * X.ψ φ)) * Real.exp (φ * X.X t ω) := by
        funext ω
        rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv, mul_comm]
      rw [heq]
      exact h1.const_mul _
    exact isFiniteMeasure_withDensity_ofReal hint.2
  haveI hFamfin : ∀ I : Finset ℝ≥0, IsFiniteMeasure (Fam I) :=
    fun I => Measure.isFiniteMeasure_map
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (φ * X.X ((I.sup id) + 1) ω -
          ((((I.sup id) + 1 : ℝ≥0) : ℝ)) * X.ψ φ))))
      (fun ω : Ω => fun i : I =>
        (runningSup X (i : ℝ≥0) ω, reflectedSup X (i : ℝ≥0) ω))
  have hsub : (projectiveFamilyContent hPFam).IsSigmaSubadditive :=
    MeasureTheory.isSigmaSubadditive_projectiveFamilyContent hPFam
  refine ⟨C, hC1, ?_, hCcyl⟩
  have h_eq : ∀ s ∈ measurableCylinders (fun _ : ℝ≥0 => ℝ × ℝ),
      C s = projectiveFamilyContent hPFam s := by
    intro s hs
    obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders s).mp hs
    rw [hCcyl I A hA, projectiveFamilyContent_cylinder hPFam hA]
  intro f hf hfU
  have h2 : (∑' i, C (f i)) = ∑' i, projectiveFamilyContent hPFam (f i) :=
    tsum_congr fun i => h_eq (f i) (hf i)
  rw [h_eq (⋃ i, f i) hfU, h2]
  exact hsub (f := f) hf hfU
