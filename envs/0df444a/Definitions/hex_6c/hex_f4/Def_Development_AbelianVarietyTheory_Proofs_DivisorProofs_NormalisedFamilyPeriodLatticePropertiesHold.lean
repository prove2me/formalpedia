-- Prove2me | Definitions.hex_6c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyPeriodLatticePropertiesHold
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyPeriodLatticePropertiesHold
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:20:38.740737+00:00
-- url     : https://prove2.me/theorems/6cf428b8-78bb-54d1-9032-4b281739e46f
-- title:
--   Normalised Family Period Lattice Properties Hold
-- statement:
--   Definitions and structural lemmas for Normalised Family Period Lattice Properties Hold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyPeriodLatticePropertiesHold.lean

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColNorms
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
end GlobalTheory.ColNorms


