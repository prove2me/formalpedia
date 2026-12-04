-- Prove2me | Definitions.hex_9e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_LocSec
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_LocSec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:09:53.065583+00:00
-- url     : https://prove2.me/theorems/9ee097e1-4e4a-5eef-bf6d-9a22beddfe87
-- title:
--   Loc Sec
-- statement:
--   Definitions and structural lemmas for Loc Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/LocSec.lean

import Definitions.hex_24.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SecondFromFirstStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af Filter Topology
open scoped ContDiff
namespace UpperTheory.V.Lit.Dr
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
def jor (X Y : HV E a) : HV E a :=
  ⟨toL (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1), by
    have hX : star (Matrix.of X.1) = Matrix.of X.1 := X.2
    have hY : star (Matrix.of Y.1) = Matrix.of Y.1 := Y.2
    change star (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1) =
      Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1
    rw [star_add, star_mul, star_mul, hX, hY, add_comm]⟩
def jorL : HV E a →ₗ[ℝ] HV E a →ₗ[ℝ] HV E a :=
  LinearMap.mk₂ ℝ jor
    (fun X X' Y => Subtype.ext (by
      change (Matrix.of X.1 + Matrix.of X'.1) * Matrix.of Y.1 + Matrix.of Y.1 * (Matrix.of X.1 + Matrix.of X'.1) =
        (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1) +
          (Matrix.of X'.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X'.1)
      rw [add_mul, mul_add]; abel))
    (fun c X Y => Subtype.ext (by
      change (c • Matrix.of X.1) * Matrix.of Y.1 + Matrix.of Y.1 * (c • Matrix.of X.1) =
        c • (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1)
      rw [smul_mul_assoc, mul_smul_comm, smul_add]))
    (fun X Y Y' => Subtype.ext (by
      change Matrix.of X.1 * (Matrix.of Y.1 + Matrix.of Y'.1) + (Matrix.of Y.1 + Matrix.of Y'.1) * Matrix.of X.1 =
        (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1) +
          (Matrix.of X.1 * Matrix.of Y'.1 + Matrix.of Y'.1 * Matrix.of X.1)
      rw [add_mul, mul_add]; abel))
    (fun c X Y => Subtype.ext (by
      change Matrix.of X.1 * (c • Matrix.of Y.1) + (c • Matrix.of Y.1) * Matrix.of X.1 =
        c • (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1)
      rw [smul_mul_assoc, mul_smul_comm, smul_add]))
def jorC : HV E a →L[ℝ] HV E a →L[ℝ] HV E a :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := HV E a) (F' := HV E a)).toLinearMap ∘ₗ jorL)
def sq2 (X : HV E a) : HV E a := (1 / 2 : ℝ) • jorC X X
def dbl : HV E a ≃L[ℝ] HV E a :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := HV E a) (Units.mk0 (2 : ℝ) two_ne_zero)
def lmul (g : Matrix (Fin a) (Fin a) (Cinf E)) : HV E a →L[ℝ] Lie E a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => toL (g * Matrix.of X.1)
      map_add' := fun X Y => by
        change g * (Matrix.of X.1 + Matrix.of Y.1) = g * Matrix.of X.1 + g * Matrix.of Y.1
        rw [mul_add]
      map_smul' := fun c X => by
        change g * (c • Matrix.of X.1) = c • (g * Matrix.of X.1)
        rw [mul_smul_comm] }
end UpperTheory.V.Lit.Dr


