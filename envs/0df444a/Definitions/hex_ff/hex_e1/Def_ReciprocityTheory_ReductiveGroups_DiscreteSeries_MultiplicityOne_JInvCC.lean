-- Prove2me | Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:43:52.800221+00:00
-- url     : https://prove2.me/theorems/ffe13e55-52d6-42dd-96e5-0502f6eb5da1
-- title:
--   JInv CC
-- statement:
--   Definitions and structural lemmas for JInv CC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Theorems.hex_d2.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_gbar_add
import Theorems.hex_09.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_gbar_rsmul
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section th
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det)
include hE
end th
def gbarL (k r : ℕ) (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Mat k r →ₗ[ℝ] Mat k r where
  toFun := gbar k r γ
  map_add' := gbar_add
  map_smul' := by
    intro c A
    have e1 : c • A = (c : ℂ) • A := (Complex.coe_smul c A).symm
    rw [RingHom.id_apply, e1, gbar_rsmul, Complex.coe_smul]
def TL (k r : ℕ) (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Mat k r →ₗ[ℝ] Mat k r where
  toFun A := Hpk k r * (gbar k r γ A)ᴴ * Hpk k r
  map_add' := by
    intro A B
    show Hpk k r * (gbar k r γ (A + B))ᴴ * Hpk k r =
      Hpk k r * (gbar k r γ A)ᴴ * Hpk k r + Hpk k r * (gbar k r γ B)ᴴ * Hpk k r
    rw [gbar_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' := by
    intro c A
    show Hpk k r * (gbar k r γ (c • A))ᴴ * Hpk k r = c • (Hpk k r * (gbar k r γ A)ᴴ * Hpk k r)
    have e1 : c • A = (c : ℂ) • A := (Complex.coe_smul c A).symm
    rw [e1, gbar_rsmul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul,
      Matrix.smul_mul, Complex.coe_smul]
section main
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det) (hEG : embWb k r γ ∈ GV k r)
include hE hEG
end main
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
end ReciprocityTheory.ChartRestriction.DS.Mult1


