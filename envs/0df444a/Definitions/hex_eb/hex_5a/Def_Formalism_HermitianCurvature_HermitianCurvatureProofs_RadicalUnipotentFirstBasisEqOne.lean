-- Prove2me | Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T06:49:44.603712+00:00
-- url     : https://prove2.me/theorems/eb5ae326-112b-5f4f-a377-afc3377d0d4a
-- title:
--   Radical Unipotent First Basis Eq One
-- statement:
--   Definitions and structural lemmas for Radical Unipotent First Basis Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_b6.hex_c7.Thm_Formalism_FourierDecayAlt_P_Ux4_hpk_conjTranspose
import Theorems.hex_cf.hex_90.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_apply
import Theorems.hex_72.hex_e5.Thm_Formalism_FourierDecayAlt_P_Ux6_hpk_conjTranspose
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_49.hex_88.Thm_PI_StabPairsW_hpk_conjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
def ct (x : U.RC k j (1 + ρ)) : Fin j → ℂ := fun a => x.1 (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) a
def cm (x : U.RC k j (1 + ρ)) : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ :=
  fun v a => x.1 (U.eB k 1 ρ (Sum.inl (Sum.inr v))) a
def cb (x : U.RC k j (1 + ρ)) : Fin j → ℂ := fun a => x.1 (U.eB k 1 ρ (Sum.inr 0)) a
def cy (y : U.RC k 1 ρ) : Fin (2 * ρ + k + 1) → ℂ := fun v => y.1 v 0
def dy (y : U.RC k 1 ρ) : ℝ := y.2.2 0
def r0 (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) : Fin j → ℂ :=
  ct x - (1 / 2 : ℂ) • Matrix.vecMul (star (cy y)) (Hpk k ρ * cm x) + (Complex.I * (dy y : ℂ)) • cb x
def dlt (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) : Matrix (Fin j) (Fin j) ℂ :=
  (1 / 2 : ℂ) • (Matrix.vecMulVec (star (cb x)) (ct x) - Matrix.vecMulVec (star (ct x)) (cb x)) +
    (1 / 2 : ℂ) • (Matrix.vecMulVec (((cm x)ᴴ * Hpk k ρ) *ᵥ cy y) (cb x) -
      (Matrix.vecMulVec (((cm x)ᴴ * Hpk k ρ) *ᵥ cy y) (cb x))ᴴ) +
    (Complex.I * (dy y : ℂ)) • Matrix.vecMulVec (star (cb x)) (cb x)
def SX (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ :=
  fun a b => Fin.cases (motive := fun _ => ℂ)
    (Fin.cases (motive := fun _ => ℂ) (Complex.I * (dy y : ℂ)) (fun b' => r0 x y b') b)
    (fun a' => Fin.cases (motive := fun _ => ℂ) (-star (r0 x y a')) (fun b' => U.skewOf x.2 a' b' + dlt x y a' b') b) a
def CX (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) : Matrix (Fin (2 * ρ + k + 1)) (Fin (j + 1)) ℂ :=
  fun v b => Fin.cases (motive := fun _ => ℂ) (cy y v) (fun b' => cm x v b' + cy y v * cb x b') b
def XC (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) : U.RC k (j + 1) ρ :=
  (fun v b => CX x y v b, (fun p => SX x y p.1.1 p.1.2, fun a => (SX x y a a).im))
def aC (x : U.RC k j (1 + ρ)) : Fin 1 → Fin j → ℂ := fun _ b => -cb x b.rev
def qL (x : U.RC k j (1 + ρ)) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ := U.blk2 1 (Matrix.of (aC x))ᴴ 0 1
theorem hs (k j ρ : ℕ) : 2 * ((j + 1) + ρ) + k + 1 = 2 * (j + (1 + ρ)) + k + 1 := by omega
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
def nn (y : U.RC k 1 ρ) : ℂ := Matrix.vecMul (star (cy y)) (Hpk k ρ) ⬝ᵥ cy y
def uu (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) : Fin j → ℂ := Matrix.vecMul (Matrix.vecMul (star (cy y)) (Hpk k ρ)) (cm x)
def uu' (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) : Fin j → ℂ := ((cm x)ᴴ * Hpk k ρ) *ᵥ cy y
theorem hH (k ρ : ℕ) : (Hpk k ρ)ᴴ = Hpk k ρ := Ux4.hpk_conjTranspose k ρ
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
section M1
open Dx2.Split
end M1
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
section M1b
open Dx2.Split
theorem hs' (k j ρ : ℕ) : j + (1 + ρ) = (j + 1) + ρ := by omega

end M1b
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
section M2
open Dx2.Split

def Z1 (c : ℂ) : G.Mat 1 := fun _ _ => c
end M2
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
section GXs
open Dx2.Split
def bC (x : U.RC k j (1 + ρ)) : Fin j → Fin 1 → ℂ := (Matrix.of (aC x))ᴴ
end GXs
end Formalism.FourierDecayAlt.P.PBH


