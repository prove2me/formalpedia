-- Prove2me | Definitions.hex_fc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_ThetaFixedGlobalCharacter
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_ThetaFixedGlobalCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:01.726568+00:00
-- url     : https://prove2.me/theorems/fc5e34dd-b0b2-519d-9eb9-76c9a6e497b7
-- title:
--   Theta Fixed Global Character
-- statement:
--   Definitions and structural lemmas for Theta Fixed Global Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/ThetaFixedGlobalCharacter.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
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


