-- Prove2me | Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:03:16.448146+00:00
-- url     : https://prove2.me/theorems/8d5bdc4b-ccc1-595e-9453-8cb88d0fca57
-- title:
--   Mem Lat At Iff Hat
-- statement:
--   Definitions and structural lemmas for Mem Lat At Iff Hat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemLatAtIffHat.lean

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LatAtHLat
end GlobalTheory.LatAtHLat


