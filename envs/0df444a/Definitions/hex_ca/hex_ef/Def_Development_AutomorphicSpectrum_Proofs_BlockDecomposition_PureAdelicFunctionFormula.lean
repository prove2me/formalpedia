-- Prove2me | Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:45.530539+00:00
-- url     : https://prove2.me/theorems/caef0c15-abbe-5292-b330-6b13661a1845
-- title:
--   Pure Adelic Function Formula
-- statement:
--   Definitions and structural lemmas for Pure Adelic Function Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureAdelicFunctionFormula.lean

import Mathlib
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
namespace GlobalTheory.CompanionTheory.BasePsi
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.CompanionTheory.BasePsi
end


