-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.patCoord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:41:21.273028+00:00
-- url     : https://prove2.me/submissions/734488e0-85eb-4830-8c51-0db0008bb582

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_20.hex_38.Thm_GroundTheory_Automorphic_Parabolic_coe_patUnip
import Theorems.hex_43.hex_a7.Thm_GroundTheory_Automorphic_Parabolic_patUnip_patCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable (γ : Fin n → ℕ) (T : Fin n → Fin n → Prop) [DecidableRel T]
variable {γ T}
variable (hT : ∀ i j, T i j → γ i < γ j)
include hT
variable {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hU
variable (hTt : ∀ i j k, T i j → T j k → T i k)
include hTt
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {k u : GL (Fin n) F} (hu : u ∈ U) :
    patCoord T (k * u) = patCoord T k + patLeft T k (patCoord T u) := by
  funext p
  have hu' := patUnip_patCoord hT hU hu
  show ((k * u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 =
    (k : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 +
      ((k : Matrix (Fin n) (Fin n) F) * patMat F T (patCoord T u)) p.1.1 p.1.2
  conv_lhs => rw [← hu', Units.val_mul, coe_patUnip, Matrix.mul_add, Matrix.mul_one]
  rw [Matrix.add_apply]
end GroundTheory.Automorphic.Parabolic
