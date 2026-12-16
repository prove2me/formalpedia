-- Prove2me | Definitions.hex_e0.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_RlTheta
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_RlTheta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:51:40.867232+00:00
-- url     : https://prove2.me/theorems/e06e2a20-c083-564b-b218-702461a17fb3
-- title:
--   Rl Theta
-- statement:
--   Definitions and structural lemmas for Rl Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/RlTheta.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_dd.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
noncomputable section
open NumberField GlobalTheory.CuspRep PositivityTheory.Rg.BcB GlobalTheory.CompanionTheory.TwY GlobalTheory.CompanionTheory.TwY.ThInv
open scoped InnerProductSpace ComplexConjugate
namespace UpperTheory.V.Z.GSp4Splitting
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end
end UpperTheory.V.Z.GSp4Splitting


