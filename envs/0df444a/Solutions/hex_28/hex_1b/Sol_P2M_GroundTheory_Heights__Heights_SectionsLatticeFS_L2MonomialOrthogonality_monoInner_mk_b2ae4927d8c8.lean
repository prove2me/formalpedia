-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_monoInner_mk_b2ae4927d8c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:39:24.012155+00:00
-- url     : https://prove2.me/submissions/8bb4bc73-eeca-4d37-a1b7-c4921ad4e0b2

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Theorems.hex_a0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_monoInner_smul_8d51d3d24eb0
import Theorems.hex_a8.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_H_smul_def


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField GroundTheory.Arith.SchemeCoh
  MeasureTheory MvPolynomial TensorProduct
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
open GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
theorem _root_.solution {n : ℕ} {a b : Fin (N + 1) →₀ ℕ} (ha : a.degree = n) (hb : b.degree = n)
    (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
    monoInner n a b (Projectivization.mk ℂ v hv).rep = monoInner n a b v := by
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ht, Units.smul_def]
  exact monoInner_smul ha hb t t.ne_zero v
end GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
