-- Prove2me | solution 1 for GlobalTheory.Points.exists_isClosedEmbedding_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:14:42.34116+00:00
-- url     : https://prove2.me/submissions/9baf012f-b492-4807-902a-16bc091c1bd4

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_1e.hex_39.Thm_GlobalTheory_Points_isClosedEmbedding_coord
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {C : Type} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
  {X S : Scheme.{0}}
namespace GlobalTheory.Points
theorem _root_.solution [T1Space C] {A : CommRingCat.{0}} (q : Spec A ⟶ Sp C)
    [LocallyOfFiniteType q] : ∃ (n : ℕ) (c : Pts q → (Fin n → C)), IsClosedEmbedding c := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective q
  have hφ : φ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 inferInstance
  letI := φ.hom.toAlgebra
  have : Algebra.FiniteType C A := hφ
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  refine ⟨n, _, isClosedEmbedding_coord (A := A) (id_eq_spMap_algebraMap C) (fun i => f (MvPolynomial.X i)) ?_⟩
  exact (congrArg (fun g : MvPolynomial (Fin n) C →ₐ[C] A => Function.Surjective g)
    (MvPolynomial.aeval_unique f)).mp hf
end GlobalTheory.Points
