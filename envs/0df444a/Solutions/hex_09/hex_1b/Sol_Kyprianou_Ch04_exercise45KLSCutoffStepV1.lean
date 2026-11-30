-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45KLSCutoffStepV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:53:56.0997+00:00
-- url     : https://prove2.me/submissions/815f7d0b-4c58-4b42-ba6e-65ef9d4f6145

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Theorems.hex_48.hex_65.Thm_Kyprianou_Ch04_finiteDiracMarkIntegrableV1
import Theorems.hex_aa.hex_ea.Thm_Kyprianou_Ch04_exercise45AtomicWindowStepV1
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Combine the large and closed small bands into one finite marked step process. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : PoissonRandomMeasure.{0,0,0} P ν) (w : Ω) (b a : ℝ)
    (_ha : 0 < a) (ha1 : a < 1) (H : NNReal)
    (F : Finset (ℝ × ℝ))
    (hF : (N.N w).restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | a ≤ |x|}) =
      ∑ p ∈ F, Measure.dirac p)
    (_hmem : ∀ p ∈ F, p ∈ Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | a ≤ |x|}) :
    ∀ s : NNReal, s ≤ H →
      b * (s:ℝ) + Kyprianou.largeJumpProcess P ν N s w +
        Kyprianou.compensatedSmallJumpBand P ν N a s w =
      (b - ∫ x in {x : ℝ | a ≤ |x| ∧ |x| < 1}, x ∂ν) * (s:ℝ) +
        ∑ p ∈ F, if p.1 ≤ (s:ℝ) then p.2 else 0:= by
  let C : Set ℝ := {x | a ≤ |x|}
  let B₁ : Set ℝ := {x | 1 ≤ |x|}
  let B₂ : Set ℝ := {x | a ≤ |x| ∧ |x| < 1}
  let R := Ioc (0:ℝ) (H:ℝ) ×ˢ C
  have hi : IntegrableOn Prod.snd R (N.N w) := by
    unfold IntegrableOn
    rw [show (N.N w).restrict R = ∑ p ∈ F, Measure.dirac p from hF]
    exact Kyprianou.Ch04.finiteDiracMarkIntegrableV1 F Prod.snd
  intro s hs
  let Q := Ioc (0:ℝ) (s:ℝ) ×ˢ C
  let Q₁ := Ioc (0:ℝ) (s:ℝ) ×ˢ B₁
  let Q₂ := Ioc (0:ℝ) (s:ℝ) ×ˢ B₂
  have hm₂ : MeasurableSet Q₂ := measurableSet_Ioc.prod
    ((measurableSet_le measurable_const measurable_id.abs).inter
      (measurableSet_lt measurable_id.abs measurable_const))
  have hsub : Q ⊆ R := Set.prod_mono (Ioc_subset_Ioc_right
    (by exact_mod_cast hs)) subset_rfl
  have h₁ : Q₁ ⊆ Q := fun p hp => ⟨hp.1,ha1.le.trans hp.2⟩
  have h₂ : Q₂ ⊆ Q := fun p hp => ⟨hp.1,hp.2.1⟩
  have hd : Disjoint Q₁ Q₂ := Set.disjoint_left.mpr fun p hp hq =>
    (not_lt_of_ge hp.2) hq.2.2
  have hu : Q₁ ∪ Q₂ = Q := by
    apply le_antisymm (union_subset h₁ h₂)
    intro p hp
    by_cases h : 1 ≤ |p.2|
    · exact Or.inl ⟨hp.1,h⟩
    · exact Or.inr ⟨hp.1,hp.2,lt_of_not_ge h⟩
  have hsplit : (∫ p in Q, p.2 ∂(N.N w)) =
      (∫ p in Q₁, p.2 ∂(N.N w)) + ∫ p in Q₂, p.2 ∂(N.N w) := by
    rw [← hu]
    exact setIntegral_union hd hm₂ (hi.mono_set (h₁.trans hsub))
      (hi.mono_set (h₂.trans hsub))
  have hstep := Kyprianou.Ch04.exercise45AtomicWindowStepV1 (N.N w) F C H hF s hs
  change (∫ p in Q, p.2 ∂(N.N w)) = _ at hstep
  dsimp [Kyprianou.largeJumpProcess,Kyprianou.compensatedSmallJumpBand]
  change b * (s:ℝ) + (∫ p in Q₁,p.2 ∂(N.N w)) +
    ((∫ p in Q₂,p.2 ∂(N.N w)) - (s:ℝ) * ∫ x in B₂,x ∂ν) =
    (b - ∫ x in B₂,x ∂ν) * (s:ℝ) + _
  rw [← hstep,hsplit]
  ring
