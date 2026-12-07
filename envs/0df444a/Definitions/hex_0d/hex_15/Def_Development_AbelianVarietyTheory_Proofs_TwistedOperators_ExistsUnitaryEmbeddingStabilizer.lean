-- Prove2me | Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T20:59:41.553849+00:00
-- url     : https://prove2.me/theorems/0d157d4b-6aa6-583a-917e-c9d4107e71b7
-- title:
--   Exists Unitary Embedding Stabilizer
-- statement:
--   Definitions and structural lemmas for Exists Unitary Embedding Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryEmbeddingStabilizer.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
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
namespace GlobalTheory.UnitaryEmbeddingGroup
variable {D : D7}
section Dec
variable {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε)
def rM : Matrix (Fin c) (Fin B.rank) D.host.E :=
  (antiDiagonalSignGramMatrix c ε)⁻¹ * (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) d.a * B.gram)
end Dec
end GlobalTheory.UnitaryEmbeddingGroup
namespace GlobalTheory.UnitaryEmbeddingGroup
variable {D : D7}
local infixl:70 " ⋆ₘ " => HMul.hMul
section Ad
variable {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε)
variable (hε : ε ≠ 0)
include hε
end Ad
end GlobalTheory.UnitaryEmbeddingGroup
namespace GlobalTheory.UnitaryEmbeddingGroup
end GlobalTheory.UnitaryEmbeddingGroup


