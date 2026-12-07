-- Prove2me | Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingRotBlock
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingRotBlock
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T18:55:58.359027+00:00
-- url     : https://prove2.me/theorems/65ba76a9-f85d-52d8-9f57-78b0d92481c8
-- title:
--   Measure Preserving Rot Block
-- statement:
--   Definitions and structural lemmas for Measure Preserving Rot Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousProd
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_12.hex_c6.Thm_ReciprocityTheory_MultiplicativeHeights_norm_circPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights MeasureTheory GlobalTheory.ChowHt
namespace GlobalTheory.FormHtLower
def rotAlong {n : ℕ} {u : EuclideanSpace ℂ (Fin n)} {t : ℂ} (hu : ‖u‖ = 1) (ht : ‖t‖ = 1) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (((t • rotCL u t⁻¹ : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).restrictScalars ℝ)
      norm_map' := fun x => by
        change ‖t • rotCL u t⁻¹ x‖ = ‖x‖
        rw [norm_smul, ht, one_mul, norm_rotCL hu (by rw [norm_inv, ht, inv_one])] } rfl
def rotBlock {B n : ℕ} (b : Fin B) {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) (θ : ℝ) (z : BlockSphere B n) :
    BlockSphere B n :=
  fun i => (if i = b then sphereMap (rotAlong hu (norm_circPt θ)) else id) (z i)
section Alg
variable {R : Type} [CommRing R] {ι : Type}
def shift (d : ι → R) (f : MvPolynomial ι R) : MvPolynomial (Option ι) R :=
  aeval (fun p => X (some p) + C (d p) * X none) f
def along (d : ι → R) (f : MvPolynomial ι R) : Polynomial (MvPolynomial ι R) := optionEquivLeft R ι (shift d f)
variable {B N n : ℕ}
def inBlock (b : Fin B) (u : Fin N → R) : Fin B × Fin N → R := fun q => if q.1 = b then u q.2 else 0
end Alg
end GlobalTheory.FormHtLower


