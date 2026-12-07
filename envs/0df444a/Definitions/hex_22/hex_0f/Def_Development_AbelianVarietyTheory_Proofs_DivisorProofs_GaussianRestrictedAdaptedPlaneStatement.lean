-- Prove2me | Definitions.hex_22.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianRestrictedAdaptedPlaneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianRestrictedAdaptedPlaneStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:10:16.946826+00:00
-- url     : https://prove2.me/theorems/220f44ff-bed8-56ca-a11b-9012c51e0030
-- title:
--   Gaussian Restricted Adapted Plane Statement
-- statement:
--   Definitions and structural lemmas for Gaussian Restricted Adapted Plane Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianRestrictedAdaptedPlaneStatement.lean

import Mathlib
import Definitions.hex_85.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianRestrictedAdaptedPlane
import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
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


