-- Prove2me | Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealization
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:19.701229+00:00
-- url     : https://prove2.me/theorems/cf911074-6564-5c78-8b9d-378d95c0b0a8
-- title:
--   Special Unitary Adelic Realization
-- statement:
--   Definitions and structural lemmas for Special Unitary Adelic Realization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryAdelicRealization.lean

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplittingStatement
import Definitions.hex_1c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanCmTypeHomeomorphStatement
import Definitions.hex_20.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSpecialUnitaryIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
namespace GlobalTheory.TamUnf
end GlobalTheory.TamUnf


