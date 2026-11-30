-- Prove2me | Definitions.hex_72.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetDUnique
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetDUnique
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:19.085624+00:00
-- url     : https://prove2.me/theorems/72a7bccf-9fd2-5e0f-91fb-fa238395d47e
-- title:
--   Jet DUnique
-- statement:
--   Definitions and structural lemmas for Jet DUnique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/JetDUnique.lean

import Mathlib
import Definitions.hex_f8.hex_b5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_OrdStatement
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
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
namespace GlobalTheory.OrderGerm
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix3
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.OrderGerm


