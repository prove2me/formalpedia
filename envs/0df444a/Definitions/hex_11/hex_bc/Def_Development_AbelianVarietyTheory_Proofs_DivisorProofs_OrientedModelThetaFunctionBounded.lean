-- Prove2me | Definitions.hex_11.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedModelThetaFunctionBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedModelThetaFunctionBounded
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:46:15.557977+00:00
-- url     : https://prove2.me/theorems/11bc4d3d-b706-51a6-87d5-c658cee2b78b
-- title:
--   Oriented Model Theta Function Bounded
-- statement:
--   Definitions and structural lemmas for Oriented Model Theta Function Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedModelThetaFunctionBounded.lean

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_de.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainRationalMatricesTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
namespace GlobalTheory.TowerFD
end GlobalTheory.TowerFD


