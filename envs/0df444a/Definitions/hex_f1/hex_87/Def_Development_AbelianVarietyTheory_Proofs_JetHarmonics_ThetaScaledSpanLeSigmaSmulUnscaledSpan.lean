-- Prove2me | Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaScaledSpanLeSigmaSmulUnscaledSpan
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaScaledSpanLeSigmaSmulUnscaledSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:18:10.009302+00:00
-- url     : https://prove2.me/theorems/f187afa4-b5ee-560f-9afe-dceb492bf266
-- title:
--   Theta Scaled Span Le Sigma Smul Unscaled Span
-- statement:
--   Definitions and structural lemmas for Theta Scaled Span Le Sigma Smul Unscaled Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaScaledSpanLeSigmaSmulUnscaledSpan.lean

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies
open scoped TensorProduct
namespace GlobalTheory.ScaledSpan
section General
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
def sc (s : R) (N : Submodule R A) : Submodule R A := N.map (s • LinearMap.id)
end General
variable {D : D7} {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ}
end GlobalTheory.ScaledSpan


