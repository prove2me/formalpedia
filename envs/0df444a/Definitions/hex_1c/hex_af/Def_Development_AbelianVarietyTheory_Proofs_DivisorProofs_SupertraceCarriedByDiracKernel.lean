-- Prove2me | Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupertraceCarriedByDiracKernel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupertraceCarriedByDiracKernel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:12.066058+00:00
-- url     : https://prove2.me/theorems/1caf33ba-db64-5ee4-87e6-b7002b3a6dbf
-- title:
--   Supertrace Carried By Dirac Kernel
-- statement:
--   Definitions and structural lemmas for Supertrace Carried By Dirac Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupertraceCarriedByDiracKernel.lean

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory.PsCo.Pc1 (Mat)
namespace GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
end GlobalTheory.PsCo.PcEF


