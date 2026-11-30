-- Prove2me | Definitions.hex_74.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_MatOne
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_MatOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:34.135857+00:00
-- url     : https://prove2.me/theorems/74d9b1c0-af9a-509e-81a4-c3700e374e9e
-- title:
--   Mat One
-- statement:
--   Definitions and structural lemmas for Mat One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SmoothCompositionIdentity/MatOne.lean

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_ContDiffAtComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL Topology Filter
open scoped ContDiff
namespace PositivityTheory.KB.TwAG
open BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
def bf (a b Y : HS L N) : HS L N :=
  mkHS (fun w => (2 : ℝ)⁻¹ • (mat a w * mat Y w * mat b w + mat b w * mat Y w * mat a w)) fun w => by
    simp only [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_mul, (mat_herm a w).eq, (mat_herm b w).eq,
      (mat_herm Y w).eq, star_trivial, mul_assoc, add_comm]
theorem mat_bf (a b Y : HS L N) (w : InfinitePlace L) :
    mat (bf a b Y) w = (2 : ℝ)⁻¹ • (mat a w * mat Y w * mat b w + mat b w * mat Y w * mat a w) := rfl
def bl (a b : HS L N) : HS L N →ₗ[ℝ] HS L N where
  toFun := bf a b
  map_add' Y Z := HS_ext fun w => by simp only [mat_bf, mat_add, Matrix.mul_add, Matrix.add_mul]; module
  map_smul' c Y := HS_ext fun w => by
    simp only [mat_bf, mat_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]; module
theorem mat_bl (a b Y : HS L N) (w : InfinitePlace L) :
    mat (bl a b Y) w = (2 : ℝ)⁻¹ • (mat a w * mat Y w * mat b w + mat b w * mat Y w * mat a w) := rfl
def b3 : HS L N →ₗ[ℝ] HS L N →ₗ[ℝ] HS L N →ₗ[ℝ] HS L N :=
  LinearMap.mk₂ ℝ bl
    (fun a a' b => LinearMap.ext fun Y => HS_ext fun w => by
      simp only [LinearMap.add_apply, mat_bl, mat_add, Matrix.mul_add, Matrix.add_mul]; module)
    (fun c a b => LinearMap.ext fun Y => HS_ext fun w => by
      simp only [LinearMap.smul_apply, mat_bl, mat_smul, Matrix.mul_smul, Matrix.smul_mul]; module)
    (fun a b b' => LinearMap.ext fun Y => HS_ext fun w => by
      simp only [LinearMap.add_apply, mat_bl, mat_add, Matrix.mul_add, Matrix.add_mul]; module)
    (fun c a b => LinearMap.ext fun Y => HS_ext fun w => by
      simp only [LinearMap.smul_apply, mat_bl, mat_smul, Matrix.mul_smul, Matrix.smul_mul]; module)
end PositivityTheory.KB.TwAG
end


