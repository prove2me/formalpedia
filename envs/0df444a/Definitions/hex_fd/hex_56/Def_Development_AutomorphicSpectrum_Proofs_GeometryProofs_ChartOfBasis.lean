-- Prove2me | Definitions.hex_fd.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartOfBasis
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartOfBasis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:30:18.403557+00:00
-- url     : https://prove2.me/theorems/fd56289e-8e37-5938-90a3-f64b2e3f0576
-- title:
--   Chart Of Basis
-- statement:
--   Definitions and structural lemmas for Chart Of Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartOfBasis.lean

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_cf.hex_de.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_WitnessIsFormalParam
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Conj.GermInh
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}
section One
variable {X Y Z : Scheme.{0}} (L : LB X) {K K' : Type} [Fintype K] [Fintype K']
end One
end GlobalTheory.CompanionTheory.Ar.Conj.GermInh


