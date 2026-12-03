-- Prove2me | Definitions.hex_a9.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSIndex
-- name    : GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSIndex
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T02:39:59.713386+00:00
-- url     : https://prove2.me/theorems/a93e1052-9a73-5945-9d1e-6406a72aa3f2
-- title:
--   PFSIndex
-- statement:
--   Definitions and structural lemmas for PFSIndex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSIndex.lean

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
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
universe u
noncomputable section
namespace SectionsLatticeFS
open ProjScheme
theorem FSIndex.proof (h : FSCoord.Statement.{u}) : FSIndex.Statement.{u} := by
  intro A _ N n ρ x j hj s
  set k := CP.chartIndex x.1
  have hk : x.1.rep k ≠ 0 := rep_chartIndex_ne_zero x.1
  have hP : (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) A) ^ n ∈ ProjSpace.grading A N n :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X_pow k n)
  set w := (self A N).evalGlobalSection (twistN A N n) x (polySection hP)
  set ek := fsFrameCoord n ρ x
  set ej := fibreEquivComplex ((self A N).evalAtPoint x) (point_mem_stdOpen x hj)
    (isBasisOn_frame (A := A) j n)
  have hev : evalAt ρ x.1.rep ((MvPolynomial.X k : MvPolynomial (Fin (N + 1)) A) ^ n) =
      x.1.rep k ^ n := by simp [evalAt]
  have hwk : ek w = 1 := by
    have h1 := h A N n ρ _ hP x k hk
    rw [hev] at h1
    exact mul_right_cancel₀ (pow_ne_zero n hk) (h1.trans (one_mul _).symm)
  have hwj : ej w * x.1.rep j ^ n = x.1.rep k ^ n := by
    have h1 := h A N n ρ _ hP x j hj
    rwa [hev] at h1

  have hs : s = ek s • w := by
    apply ek.injective
    rw [LinearEquiv.map_smul, hwk, smul_eq_mul, mul_one]
  have hnj : ‖ej w‖ * ‖x.1.rep j‖ ^ n = ‖x.1.rep k‖ ^ n := by
    rw [← norm_pow, ← norm_pow, ← norm_mul, hwj]
  have hfs : fsFibreNorm n ρ x s = ‖ek s‖ * ‖x.1.rep k‖ ^ n / norm2 x.1.rep ^ n := rfl
  rw [hfs]
  conv_rhs => rw [hs, LinearEquiv.map_smul, smul_eq_mul, norm_mul, mul_assoc, hnj]
example (h : FSCoord.Statement.{0}) (s : (self (𝓞 ℚ) 1).Fibre (twistN (𝓞 ℚ) 1 1) pointQ) :
    fsFibreNorm 1 _ pointQ s =
      ‖fibreEquivComplex ((self (𝓞 ℚ) 1).evalAtPoint pointQ) (point_mem_stdOpen pointQ pointQ_rep_ne_zero)
          (isBasisOn_frame (A := 𝓞 ℚ) 0 1) s‖ * ‖pointQ.1.rep 0‖ ^ 1 / norm2 pointQ.1.rep ^ 1 :=
  FSIndex.proof h _ _ _ _ _ _ pointQ_rep_ne_zero _
end SectionsLatticeFS
end
end GroundTheory.Heights₂.Heights


