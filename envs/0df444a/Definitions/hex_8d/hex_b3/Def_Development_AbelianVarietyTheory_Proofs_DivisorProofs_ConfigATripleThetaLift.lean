-- Prove2me | Definitions.hex_8d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleThetaLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleThetaLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:45:15.740306+00:00
-- url     : https://prove2.me/theorems/8db34f47-d9c8-53ec-b6a2-64e1c309f685
-- title:
--   Config ATriple Theta Lift
-- statement:
--   Definitions and structural lemmas for Config ATriple Theta Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleThetaLift.lean

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_4e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceAdelicMatrixGivenComponents
import Definitions.hex_9a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGlobalSum
import Definitions.hex_4a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorLatticePointOfIntegralSplitPlaceCoor
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.EvZeroCoords
section Skip
variable (b a' : ℕ)
theorem skip_lt (j : Fin (b + a')) : skip 0 (b + 1) j < b + 2 + a' := by
  have := j.2; unfold skip; split_ifs <;> omega
variable {K : Type} [Field K]
end Skip
section Forms
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Forms
end GlobalTheory.EvZeroCoords
namespace GlobalTheory.EvZeroCoords
section Glob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Glob
section Field
variable {F E K : Type} [Field F] [Field E] [Algebra F E] [Field K] [Algebra F K]
end Field
end GlobalTheory.EvZeroCoords
namespace GlobalTheory.EvZeroCoords
end GlobalTheory.EvZeroCoords


