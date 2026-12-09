-- Prove2me | solution 1 for HKOT23.FiniteSampler.normalized_haar_reference
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:56:48.709313+00:00
-- url     : https://prove2.me/submissions/4462a022-c432-4e33-b801-4e5942a7ca27

import Mathlib
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference

set_option autoImplicit false
set_option linter.all false

open MeasureTheory QAlgorithms.Schur HKOT23

private theorem transport_left {G : Type*} [Mul G] [TopologicalSpace G]
    {m₁ m₂ : MeasurableSpace G} [@BorelSpace G _ m₁] [@BorelSpace G _ m₂]
    (μ : @Measure G m₁) [@Measure.IsMulLeftInvariant G m₁ _ μ] :
    @Measure.IsMulLeftInvariant G m₂ _ (transportBorelMeasure μ) := by
  have E : m₁=m₂ := (@BorelSpace.measurable_eq G _ m₁ _).trans
    (@BorelSpace.measurable_eq G _ m₂ _).symm
  subst m₂
  simpa only [transportBorelMeasure,Measure.map_id] using
    (inferInstance : @Measure.IsMulLeftInvariant G m₁ _ μ)

private theorem transport_twice {G : Type*} [TopologicalSpace G]
    (m₁ m₂ : MeasurableSpace G) [@BorelSpace G _ m₁] [@BorelSpace G _ m₂]
    (μ : @Measure G m₁) :
    @transportBorelMeasure G _ m₂ m₁ _ _
      (@transportBorelMeasure G _ m₁ m₂ _ _ μ) = μ := by
  have E : m₁=m₂ := (@BorelSpace.measurable_eq G _ m₁ _).trans
    (@BorelSpace.measurable_eq G _ m₂ _).symm
  subst m₂
  simp only [transportBorelMeasure,Measure.map_id]

theorem solution (d : ℕ) :
    ∃ H : IncoherentPurity.Adaptive.HaarBasis d,
      haarReferenceLaw H = unitaryHaar d ∧
      IsProbabilityMeasure (haarReferenceLaw H) ∧
      Measure.IsMulLeftInvariant (haarReferenceLaw H) := by
  let μ := unitaryHaar d
  have hp : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  letI : Measure.IsMulLeftInvariant μ := by
    dsimp [μ,unitaryHaar]
    infer_instance
  letI : IsProbabilityMeasure μ := hp
  let G := IncoherentPurity.Adaptive.Unitary d
  let mS : MeasurableSpace G := unitaryMeasurable d
  let mA : MeasurableSpace G := Subtype.instMeasurableSpace
  letI : @BorelSpace G _ mS := unitaryBorel d
  letI : @BorelSpace G _ mA := by dsimp [mA,G,IncoherentPurity.Adaptive.Unitary]; infer_instance
  let μA : @Measure G mA := transportBorelMeasure (m₁ := mS) (m₂ := mA) μ
  have hpA : @IsProbabilityMeasure G mA μA :=
    transportBorelMeasure_probability (m₁ := mS) (m₂ := mA) μ
  have hA : @Measure.IsMulLeftInvariant G mA _ μA :=
    transport_left (m₁ := mS) (m₂ := mA) μ
  let H : IncoherentPurity.Adaptive.HaarBasis d := ⟨μA,hpA,hA.map_mul_left_eq_self⟩
  have hE : haarReferenceLaw H = μ :=
    transport_twice mS mA μ
  exact ⟨H,hE,hE.symm ▸ hp,hE.symm ▸ inferInstance⟩
