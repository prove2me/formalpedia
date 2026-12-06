-- Prove2me | Definitions.hex_e8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalModelCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalModelCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T23:06:23.878487+00:00
-- url     : https://prove2.me/theorems/e8450034-20ce-5595-94b4-654230ee5912
-- title:
--   Rational Model Coordinates
-- statement:
--   Definitions and structural lemmas for Rational Model Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalModelCoordinates.lean

import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixedLagr
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.MixedLagr
end GlobalTheory.MixedLagr


