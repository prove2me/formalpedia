-- Prove2me | Definitions.hex_56.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSum
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:55:35.772726+00:00
-- url     : https://prove2.me/theorems/56ab1cc6-a794-44b5-96bb-b531feafa3ad
-- title:
--   Cover Fourier Coeff Eq Finite Fourier Sum
-- statement:
--   Definitions and structural lemmas for Cover Fourier Coeff Eq Finite Fourier Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CoverFourierCoeffEqFiniteFourierSum.lean

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatchStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict.CoverFourier
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ}
variable {X : Data E r}
noncomputable def ex (q : ℚ) : ℂ := cexp (-(2 * Real.pi * I * (q : ℂ)))
variable {H : Host E} {Dw : Datum H}
variable {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.Dict.CoverFourier


