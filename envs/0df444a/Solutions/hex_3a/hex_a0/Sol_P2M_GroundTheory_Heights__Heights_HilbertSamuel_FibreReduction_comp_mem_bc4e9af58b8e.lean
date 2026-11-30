-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_comp_mem_bc4e9af58b8e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:37:11.390074+00:00
-- url     : https://prove2.me/submissions/500e34ba-1c90-43ea-bed5-a0cebf7e469d

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_97.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_isMultiHomog_iff_996ad94a68cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {R : Type} [CommRing R]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution {P : Ideal (MRingOver R ι)} (hP : IsMultiHomogIdeal P) {q : MRingOver R ι} (hq : q ∈ P)
    (D : K → ℕ) : weightedHomogeneousComponent blockWt D q ∈ P := by
  classical
  let _ := weightedGradedAlgebra R (blockWt (ι := ι))
  obtain ⟨S, hS, rfl⟩ := hP
  refine weightedHomogeneousComponent_mem_of_mem R blockWt (Ideal.homogeneous_span _ S fun x hx => ?_) hq D
  obtain ⟨a, ha⟩ := hS x hx
  exact ⟨a, (mem_weightedHomogeneousSubmodule R blockWt a x).mpr ((isMultiHomog_iff x a).mp ha)⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
