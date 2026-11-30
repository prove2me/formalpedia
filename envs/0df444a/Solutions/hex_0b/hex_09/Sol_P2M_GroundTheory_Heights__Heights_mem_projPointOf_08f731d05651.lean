-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_mem_projPointOf_08f731d05651
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:08:01.769034+00:00
-- url     : https://prove2.me/submissions/8d515463-829f-4599-8a76-a13e499c0cc4

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
variable {A : Type*} [CommRing A]
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (ρ : A →+* ℂ) {w : Fin (N + 1) → ℂ} (hw : w ≠ 0)
    {f : MvPolynomial (Fin (N + 1)) A} {d : ℕ} (hf : f ∈ ProjSpace.grading A N d) :
    f ∈ (projPointOf ρ w hw).asHomogeneousIdeal ↔ evalAt ρ w f = 0 := by
  rw [← mem_vanishingAt]
  constructor
  · exact fun h => Ideal.toIdeal_homogeneousCore_le _ _ h
  · exact fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, hf⟩ h
end GroundTheory.Heights₂.Heights
