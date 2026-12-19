-- Prove2me | Definitions.hex_a2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualCocycleCoboundaryOnStableLineOfOrthogonal
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualCocycleCoboundaryOnStableLineOfOrthogonal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T15:04:05.040505+00:00
-- url     : https://prove2.me/theorems/a293b214-4ce6-5bd1-9d11-78f00f96b0c0
-- title:
--   Dual Cocycle Coboundary On Stable Line Of Orthogonal
-- statement:
--   Definitions and structural lemmas for Dual Cocycle Coboundary On Stable Line Of Orthogonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualCocycleCoboundaryOnStableLineOfOrthogonal.lean

import Mathlib
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_98.hex_3e.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_matQ_one
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_50.hex_a7.Thm_Formalism_MainNotions_Pf14_matQ_mul
import Theorems.hex_12.hex_32.Thm_Formalism_MainNotions_Pf14_matQ_one
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
namespace GlobalTheory.Ord2.OrdCob
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
theorem matQ_one_zero (c : Coef l) (n : ℕ) (W : R2 Ω l) (hint : ∀ s i j, mat W s i j ∈ c.O)
    (B : ValuationSubring Ω) (hB : ∀ s ∈ Dec (F := ℚ) B, mat W s 1 0 = 0) (s : Dec (F := ℚ) B) :
    matQ c n W hint s 1 0 = 0 := by
  have h : (⟨mat W s 1 0, hint s 1 0⟩ : c.O) = 0 := Subtype.ext (hB s s.2)
  rw [matQ_apply, h, map_zero]
def rhoL (c : Coef l) (n : ℕ) (W : R2 Ω l) (hint : ∀ s i j, mat W s i j ∈ c.O)
    (B : ValuationSubring Ω) (hB : ∀ s ∈ Dec (F := ℚ) B, mat W s 1 0 = 0) :
    Representation (ZMod (l ^ n)) (Dec (F := ℚ) B) (Qn c n) where
  toFun s := (AddMonoidHom.mulLeft (matQ c n W hint s 0 0)).toZModLinearMap (l ^ n)
  map_one' := by
    apply LinearMap.ext
    intro x
    show matQ c n W hint 1 0 0 * x = x
    rw [matQ_one, Matrix.one_apply_eq, one_mul]
  map_mul' s t := by
    apply LinearMap.ext
    intro x
    show matQ c n W hint ((s : G ℚ Ω) * (t : G ℚ Ω)) 0 0 * x =
      matQ c n W hint s 0 0 * (matQ c n W hint t 0 0 * x)
    rw [matQ_mul, Matrix.mul_apply, Fin.sum_univ_two, matQ_one_zero c n W hint B hB t, mul_zero, add_zero,
      mul_assoc]
end GlobalTheory.Ord2.OrdCob


