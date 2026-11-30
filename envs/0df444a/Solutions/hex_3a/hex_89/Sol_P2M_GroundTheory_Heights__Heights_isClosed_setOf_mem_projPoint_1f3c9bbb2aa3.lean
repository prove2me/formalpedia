-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_isClosed_setOf_mem_projPoint_1f3c9bbb2aa3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:27.587431+00:00
-- url     : https://prove2.me/submissions/40b543cf-fff7-4cde-b0d9-ab972aef3d02

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Theorems.hex_af.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_continuous_evalAt_b14c8e6562b3
import Theorems.hex_4c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_mem_projPoint_c1b647c5ed52
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_1f.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_isClosed_iff_9c48d9206d96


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
theorem _root_.solution (ρ : A →+* ℂ) {f : MvPolynomial (Fin (N + 1)) A} {d : ℕ}
    (hf : f ∈ ProjSpace.grading A N d) :
    IsClosed {v : CP N | f ∈ (projPoint ρ v).asHomogeneousIdeal} := by
  rw [ProjTopology.isClosed_iff]
  have : (Projectivization.mk' ℂ) ⁻¹' {v : CP N | f ∈ (projPoint ρ v).asHomogeneousIdeal} =
      {w : {w : Fin (N + 1) → ℂ // w ≠ 0} | evalAt ρ w.1 f = 0} := by
    ext w
    exact mem_projPoint ρ w.1 w.2 hf
  rw [this]
  exact isClosed_eq ((continuous_evalAt ρ f).comp continuous_subtype_val) continuous_const
end GroundTheory.Heights₂.Heights
