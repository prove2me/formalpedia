-- Prove2me | Definitions.hex_ca.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPlaneDerivativeVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPlaneDerivativeVanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:15:47.348499+00:00
-- url     : https://prove2.me/theorems/cafe7d0b-96f7-5688-8ad0-e41f0809b0e8
-- title:
--   Eq Zero Of Plane Derivative Vanishing
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Plane Derivative Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfPlaneDerivativeVanishing.lean

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
namespace GlobalTheory.ThK.PlaneEv
open scoped Classical
end GlobalTheory.ThK.PlaneEv


