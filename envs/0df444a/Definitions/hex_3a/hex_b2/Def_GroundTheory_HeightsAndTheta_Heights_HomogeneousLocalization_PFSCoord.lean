-- Prove2me | Definitions.hex_3a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSCoord
-- name    : GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSCoord
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T02:33:09.901357+00:00
-- url     : https://prove2.me/theorems/3ab237bb-341d-51c5-b66a-fa650f9c516e
-- title:
--   PFSCoord
-- statement:
--   Definitions and structural lemmas for PFSCoord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSCoord.lean

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace SectionsLatticeFS
open ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
lemma X_pow_mem_grading (j : Fin (N + 1)) (n : ℕ) :
    (MvPolynomial.X j ^ n : MvPolynomial (Fin (N + 1)) A) ∈ ProjSpace.grading A N n := by
  simpa using SetLike.pow_mem_graded n (ProjSpace.X_mem (A := A) (n := N) j)
def fracOn {n : ℕ} {P : MvPolynomial (Fin (N + 1)) A} (hP : P ∈ ProjSpace.grading A N n)
    (j : Fin (N + 1)) : ringOn (self A N).X (ProjSpace.stdOpen A N j) :=
  (Proj.awayToSection (ProjSpace.grading A N) (MvPolynomial.X j)).hom
    (HomogeneousLocalization.mk ⟨n, ⟨P, hP⟩, ⟨MvPolynomial.X j ^ n, X_pow_mem_grading j n⟩, ⟨n, rfl⟩⟩)
end SectionsLatticeFS
end
end GroundTheory.Heights₂.Heights


