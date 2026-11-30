-- Prove2me | Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:26:02.502036+00:00
-- url     : https://prove2.me/theorems/327ec9cf-1072-51f9-bd3f-80885c45a2ee
-- title:
--   Symplectic Inv
-- statement:
--   Definitions and structural lemmas for Symplectic Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticInv.lean

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_69.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransformStatement
import Definitions.hex_36.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimageStatement
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEqStatement
import Definitions.hex_81.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariantStatement
import Definitions.hex_b2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
namespace GlobalTheory.TorsionForm
end GlobalTheory.TorsionForm


