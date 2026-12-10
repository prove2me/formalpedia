-- Prove2me | Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCoverBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCoverBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T13:12:34.385387+00:00
-- url     : https://prove2.me/theorems/163c1f6a-6d45-5d19-a5b4-a26ec90fe3d1
-- title:
--   Rational Cover Bound
-- statement:
--   Definitions and structural lemmas for Rational Cover Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalCoverBound.lean

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFormsEqSpanIntegralRationalFormsStatement
import Definitions.hex_74.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowCharacterTimesInverseUnitaryStatement
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace GlobalTheory.CovTop
open GlobalTheory.BigTop Formalism.IndefR.FWT
variable {D : Formalism.BasicNotions.D7} {L : Formalism.BasicNotions.SizeData₂ D} {hT : Formalism.BasicNotions.GatTies D} {Gi : Formalism.MainNotions.G.Inst D L}
  {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y0 : Formalism.BasicNotions.DivX D} {cX : Formalism.BasicNotions.ExtraC}
  {ex : Formalism.BasicNotions.Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ}
end GlobalTheory.CovTop


