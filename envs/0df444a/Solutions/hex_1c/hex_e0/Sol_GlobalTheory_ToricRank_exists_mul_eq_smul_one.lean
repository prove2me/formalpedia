-- Prove2me | solution 1 for GlobalTheory.ToricRank.exists_mul_eq_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:51:55.863183+00:00
-- url     : https://prove2.me/submissions/b660a147-f73d-4581-a7c2-bc440533e2b9

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Theorems.hex_9a.hex_1b.Thm_GlobalTheory_ToricRank_exists_mul_mul_eq_smul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ToricRank
open Matrix
namespace GlobalTheory.ToricRank
theorem _root_.solution {V : Type} (F : Type) [CommRing V] [IsDomain V] [Field F] [Algebra V F]
    [IsFractionRing V F] {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (B : Matrix m n V)
    (hB : ∀ u, u ᵥ* B = 0 → u = 0) : ∃ (c : V) (P : Matrix n m V), c ≠ 0 ∧ B * P = c • 1 := by
  obtain ⟨c, P, hc, h⟩ := exists_mul_mul_eq_smul F B
  refine ⟨c, P, hc, sub_eq_zero.1 (Matrix.ext fun i => congrFun (hB _ ?_))⟩
  have : (B * P - c • (1 : Matrix m m V)) * B = 0 := by rw [Matrix.sub_mul, h, Matrix.smul_mul, Matrix.one_mul, sub_self]
  exact congrFun this i
end GlobalTheory.ToricRank
