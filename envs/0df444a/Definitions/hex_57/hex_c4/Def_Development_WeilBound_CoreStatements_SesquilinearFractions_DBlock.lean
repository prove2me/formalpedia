-- Prove2me | Definitions.hex_57.hex_c4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DBlock
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_DBlock
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:43:42.359907+00:00
-- url     : https://prove2.me/theorems/57c4f5a6-11f8-5314-818f-ee20653117ac
-- title:
--   DBlock
-- statement:
--   Definitions and structural lemmas for DBlock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DBlock.lean

import Definitions.hex_47.hex_97.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SesqSesquilinearSkewHermitian
import Definitions.hex_e5.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDeterminantLogDifferentStatement
import Definitions.hex_ba.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDetNeZeroLocalBasisCofiniteStatement
import Definitions.hex_24.hex_95.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormLeStatement
import Definitions.hex_cd.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIntegralIffDenominatorStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CompanionTheory.Ar.Fl
namespace PositivityTheory.Xgf
end PositivityTheory.Xgf


