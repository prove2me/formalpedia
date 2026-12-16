-- Prove2me | Definitions.hex_62.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexPointDerivationSeparatingParamsChar
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexPointDerivationSeparatingParamsChar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:29:28.217202+00:00
-- url     : https://prove2.me/theorems/62f39181-6ffa-58e0-b8e1-87444d1f3886
-- title:
--   Exists Complex Point Derivation Separating Params Char
-- statement:
--   Definitions and structural lemmas for Exists Complex Point Derivation Separating Params Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsComplexPointDerivationSeparatingParamsChar.lean

import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PtDerivSep
open IsLocalRing
end GlobalTheory.PtDerivSep
namespace GlobalTheory.PtDerivSep
open IsLocalRing
end GlobalTheory.PtDerivSep


