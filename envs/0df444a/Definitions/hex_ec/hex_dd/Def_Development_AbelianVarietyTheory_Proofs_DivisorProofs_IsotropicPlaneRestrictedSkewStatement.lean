-- Prove2me | Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkewStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkewStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:46:51.452153+00:00
-- url     : https://prove2.me/theorems/ecddf910-e824-5c3a-9186-6f36a1128078
-- title:
--   Isotropic Plane Restricted Skew Statement
-- statement:
--   Definitions and structural lemmas for Isotropic Plane Restricted Skew Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneRestrictedSkewStatement.lean

import Mathlib
import Definitions.hex_5e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkew
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)


