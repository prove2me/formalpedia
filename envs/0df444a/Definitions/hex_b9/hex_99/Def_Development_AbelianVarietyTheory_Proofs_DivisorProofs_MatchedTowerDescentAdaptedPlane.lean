-- Prove2me | Definitions.hex_b9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTowerDescentAdaptedPlane
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTowerDescentAdaptedPlane
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T04:58:13.475368+00:00
-- url     : https://prove2.me/theorems/b999effd-eeae-55ca-9d64-204174604a7e
-- title:
--   Matched Tower Descent Adapted Plane
-- statement:
--   Definitions and structural lemmas for Matched Tower Descent Adapted Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTowerDescentAdaptedPlane.lean

import Mathlib
import Definitions.hex_f3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlReindex
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnity
import Definitions.hex_2f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalRealPlaceScalingStatement
import Definitions.hex_70.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidueStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.TowerInt
open GlobalTheory.ThK.LiftConst GlobalTheory.ThK.SplitInv GlobalTheory.ThK.CoinvFin GlobalTheory.SplitUnitLift
namespace GlobalTheory.ThK.LiftAdm
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.LiftAdm
end


