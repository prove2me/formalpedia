-- Prove2me | Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:19.296262+00:00
-- url     : https://prove2.me/theorems/a53180fd-fcb0-465e-873f-ec269cb65f10
-- title:
--   Finite Card Torsion Level Fraction Ring Quot
-- statement:
--   Definitions and structural lemmas for Finite Card Torsion Level Fraction Ring Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteCardTorsionLevelFractionRingQuot.lean

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply


set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
namespace GlobalTheory.ShapeNeg
def levCongr {O : Type} [CommRing O] {M N : Type} [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] (e : M ≃ₗ[O] N) (c : O) : Lev M c ≃ Lev N c where
  toFun x := Lev.mk (e x.val) (by rw [← map_smul, Lev.smul_val, map_zero])
  invFun y := Lev.mk (e.symm y.val) (by rw [← map_smul, Lev.smul_val, map_zero])
  left_inv x := Lev.ext (by simp [Lev.val_mk])
  right_inv y := Lev.ext (by simp [Lev.val_mk])
section DVR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def divPowQ (ϖ : O) (n : ℕ) : O →ₗ[O] Formalism.NG.KO O :=
  (1 : Submodule O (FractionRing O)).mkQ ∘ₗ
    LinearMap.mulLeft O ((algebraMap O (FractionRing O) ϖ ^ n)⁻¹) ∘ₗ
      Algebra.linearMap O (FractionRing O)
end DVR
end GlobalTheory.ShapeNeg


