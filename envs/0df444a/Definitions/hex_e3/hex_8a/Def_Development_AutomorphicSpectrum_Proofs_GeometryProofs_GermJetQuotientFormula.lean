-- Prove2me | Definitions.hex_e3.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetQuotientFormula
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetQuotientFormula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:07:40.368355+00:00
-- url     : https://prove2.me/theorems/e38a12df-b6ee-5a4f-a405-0fb187935a87
-- title:
--   Germ Jet Quotient Formula
-- statement:
--   Definitions and structural lemmas for Germ Jet Quotient Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermJetQuotientFormula.lean

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Coc
section Pow1
variable {k : Type} [Field k] {d : ℕ}
end Pow1
end GlobalTheory.CompanionTheory.Ar.Coc


