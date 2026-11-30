-- Prove2me | Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolumeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolumeStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:32:36.863558+00:00
-- url     : https://prove2.me/theorems/846a5d47-0dd9-5dc8-a59b-ef0caf00725c
-- title:
--   Volumes Agree Adelic Of True Volume Statement
-- statement:
--   Definitions and structural lemmas for Volumes Agree Adelic Of True Volume Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VolumesAgreeAdelicOfTrueVolumeStatement.lean

import Mathlib
import Definitions.hex_69.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolume
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct


