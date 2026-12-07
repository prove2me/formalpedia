-- Prove2me | Definitions.hex_16.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotFilTotSymKer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotFilTotSymKer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:54:54.985677+00:00
-- url     : https://prove2.me/theorems/1668e985-aeeb-5736-b60c-583703a48cf1
-- title:
--   Tot Fil Tot Sym Ker
-- statement:
--   Definitions and structural lemmas for Tot Fil Tot Sym Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotFilTotSymKer.lean

import Mathlib
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_50.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilVSymVKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
namespace GlobalTheory.HSShort
end GlobalTheory.HSShort


