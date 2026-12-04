-- Prove2me | Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:26:32.996485+00:00
-- url     : https://prove2.me/theorems/87f303dd-767d-515a-ba06-287e44d10dd2
-- title:
--   Exists Finset Of Mem Nhds
-- statement:
--   Definitions and structural lemmas for Exists Finset Of Mem Nhds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFinsetOfMemNhds.lean

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open Filter Topology
open scoped TensorProduct
namespace GlobalTheory.ThetaVacuumAE
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ThetaVacuumAE
end


