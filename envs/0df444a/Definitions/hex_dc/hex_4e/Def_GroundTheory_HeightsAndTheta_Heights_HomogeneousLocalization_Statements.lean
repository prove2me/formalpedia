-- Prove2me | Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
-- name    : GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T02:28:31.365731+00:00
-- url     : https://prove2.me/theorems/dc4e8252-a050-59ac-8ef1-e69235676e01
-- title:
--   Statements
-- statement:
--   Definitions and structural lemmas for Statements, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/Statements.lean

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Theorems.hex_a8.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_H_smul_def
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace SectionsLatticeFS
open ProjScheme
def FSCoord.Statement : Prop :=
  ∀ (A : Type u) [CommRing A] (N n : ℕ) (ρ : A →+* ℂ) (P : MvPolynomial (Fin (N + 1)) A)
    (hP : P ∈ ProjSpace.grading A N n) (x : (self A N).complexPoints ρ) (j : Fin (N + 1))
    (hj : x.1.rep j ≠ 0),
      fibreEquivComplex ((self A N).evalAtPoint x) (point_mem_stdOpen x hj)
          (isBasisOn_frame (A := A) j n) ((self A N).evalGlobalSection (twistN A N n) x (polySection hP)) *
        x.1.rep j ^ n = evalAt ρ x.1.rep P
def FSIndex.Statement : Prop :=
  ∀ (A : Type u) [CommRing A] (N n : ℕ) (ρ : A →+* ℂ) (x : (self A N).complexPoints ρ)
    (j : Fin (N + 1)) (hj : x.1.rep j ≠ 0) (s : (self A N).Fibre (twistN A N n) x),
      fsFibreNorm n ρ x s =
        ‖fibreEquivComplex ((self A N).evalAtPoint x) (point_mem_stdOpen x hj)
            (isBasisOn_frame (A := A) j n) s‖ * ‖x.1.rep j‖ ^ n / norm2 x.1.rep ^ n
lemma pointQ_rep_ne_zero : pointQ.1.rep 0 ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)
    (by simp [funext_iff, Pi.single_apply])
  change (basePoint 1).rep 0 ≠ 0
  rw [basePoint, ← ha]
  simp [Units.smul_def]
example : (self (𝓞 ℚ) 1).H0 (twistN (𝓞 ℚ) 1 1) := polySection (ProjSpace.X_mem (A := 𝓞 ℚ) 0)
example : ℂ :=
  fibreEquivComplex ((self (𝓞 ℚ) 1).evalAtPoint pointQ) (point_mem_stdOpen pointQ pointQ_rep_ne_zero)
    (isBasisOn_frame (A := 𝓞 ℚ) 0 1)
    ((self (𝓞 ℚ) 1).evalGlobalSection (twistN (𝓞 ℚ) 1 1) pointQ (polySection (ProjSpace.X_mem (A := 𝓞 ℚ) 0)))
end SectionsLatticeFS
end
end GroundTheory.Heights₂.Heights


