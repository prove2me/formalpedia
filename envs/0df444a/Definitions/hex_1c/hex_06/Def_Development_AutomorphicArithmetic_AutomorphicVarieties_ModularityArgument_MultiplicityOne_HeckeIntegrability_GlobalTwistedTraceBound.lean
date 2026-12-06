-- Prove2me | Definitions.hex_1c.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_GlobalTwistedTraceBound
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_GlobalTwistedTraceBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:25:17.092323+00:00
-- url     : https://prove2.me/theorems/1c063648-93a6-5ca9-a795-4a54f13bb6bc
-- title:
--   Global Twisted Trace Bound
-- statement:
--   Definitions and structural lemmas for Global Twisted Trace Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/GlobalTwistedTraceBound.lean

import Definitions.hex_75.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_LiftFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Finset
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB (thetaA)
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
namespace UpperTheory.V.Z.GSp4Splitting
section Conc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Conc
end UpperTheory.V.Z.GSp4Splitting


