-- Prove2me | solution 1 for GlobalTheory.LevelFinite.finite_of_isAlgebraic
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T04:16:51.729483+00:00
-- url     : https://prove2.me/submissions/c12d049e-06d5-48b0-9b31-53a1a6ce6db2

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomAlgebraicClosureApplyEqPowStatement
import Definitions.hex_22.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetOfRingHomCompEqOfFiniteStatement
import Definitions.hex_8a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFieldEmbeddingStalkOfFiniteStalkMapStatement
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFractionFieldOfFinitelyManyProportionalIma
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) (K0 : Subfield Ω), R.FG → (∀ z : Ω, ∃ a ∈ R, ∃ c ∈ R, z = a / c) → (∀ a : o, algebraMap o Ω a ∈ K0) → Algebra.IsAlgebraic K0 Ω → Module.Finite K0 Ω := by
  intro o Ω _ _ _ R K0 hfg hfr ho halg
  obtain ⟨s, hs⟩ := hfg
  set A : Subalgebra K0 Ω := Algebra.adjoin K0 (s : Set Ω) with hA
  have hfinA : Module.Finite K0 A :=
    Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet
      (fun x _ => (halg.isAlgebraic x).isIntegral)
  have hRA : ∀ y ∈ R, y ∈ A := by
    intro y hy
    rw [← hs] at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r =>
      exact A.algebraMap_mem (⟨algebraMap o Ω r, ho r⟩ : K0)
    | add x y _ _ hx hy => exact A.add_mem hx hy
    | mul x y _ _ hx hy => exact A.mul_mem hx hy
  have hAtop : A = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, ha, c, hc, rfl⟩ := hfr z
    rw [div_eq_mul_inv]
    refine A.mul_mem (hRA a ha) ?_
    have hcA := hRA c hc
    exact Subalgebra.inv_mem_of_algebraic A (x := ⟨c, hcA⟩) (halg.isAlgebraic c)
  have : Module.Finite K0 (⊤ : Subalgebra K0 Ω) := hAtop ▸ hfinA
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := K0) (A := Ω)).toLinearEquiv
