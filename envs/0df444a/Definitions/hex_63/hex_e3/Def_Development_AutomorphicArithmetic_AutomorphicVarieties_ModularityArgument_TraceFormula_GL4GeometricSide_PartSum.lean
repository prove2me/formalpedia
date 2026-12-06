-- Prove2me | Definitions.hex_63.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_PartSum
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_PartSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:20.017484+00:00
-- url     : https://prove2.me/theorems/63e3a405-bc9b-53ab-b347-703dd930a6c0
-- title:
--   Part Sum
-- statement:
--   Definitions and structural lemmas for Part Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/PartSum.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_6e.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DiracW
import Definitions.hex_29.hex_db.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_LefData
import Definitions.hex_51.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_HomSurj
import Definitions.hex_66.hex_df.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_HarmDom
import Definitions.hex_df.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_EntriesZero
import Definitions.hex_bf.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBoundStatement
import Definitions.hex_95.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeStable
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
namespace UpperTheory.V.Z.GSp4Splitting.LowRankIsomorphism
open Finset UpperTheory.RealTr GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
variable {n : ℕ}
end UpperTheory.V.Z.GSp4Splitting.LowRankIsomorphism


