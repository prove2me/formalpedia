-- Prove2me | Definitions.hex_86.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationL2Isometry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationL2Isometry
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:53:26.953797+00:00
-- url     : https://prove2.me/theorems/86860e68-2aae-5cb0-8401-ec3fa8bde05d
-- title:
--   Weil Representation L2 Isometry
-- statement:
--   Definitions and structural lemmas for Weil Representation L2 Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationL2Isometry.lean

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.WeilL2Isometry
open MeasureTheory GlobalTheory.WeilAdm.HaarSplit
open scoped ENNReal Classical
end GlobalTheory.WeilL2Isometry


