-- Prove2me | solution 1 for GlobalTheory.UnitaryEmbeddingGroup.map_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:48:53.344337+00:00
-- url     : https://prove2.me/submissions/a5223715-0dee-4816-acc5-8c5c0e66c038

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
import Theorems.hex_a3.hex_8b.Thm_GlobalTheory_UnitaryEmbeddingGroup_matA_eq
import Theorems.hex_0d.hex_04.Thm_GlobalTheory_RealType_Emb_map_eq_one
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_61.hex_30.Thm_GlobalTheory_UnitaryEmbeddingProperties_qM_mul_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnitaryEmbeddingGroup
variable {D : D7}
local infixl:70 " ⋆ₘ " => HMul.hMul
variable {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε)
namespace GlobalTheory.UnitaryEmbeddingGroup
theorem _root_.solution {R : Type} [CommRing R] (π : AE D →+* R) (h : GA D A) :
    (matHom A h).1.map π = 1 ↔ (matHom B (stabilizerEmbedding d h)).1.map π = 1 := by
  refine ⟨GlobalTheory.RealType.Emb_map_eq_one d π, fun e => ?_⟩
  rw [matA_eq d h, Matrix.map_mul, Matrix.map_mul, e, Matrix.mul_one, ← Matrix.map_mul,
    GlobalTheory.UnitaryEmbeddingProperties.qM_mul_map, Matrix.map_one _ (map_zero π) (map_one π)]
end GlobalTheory.UnitaryEmbeddingGroup
