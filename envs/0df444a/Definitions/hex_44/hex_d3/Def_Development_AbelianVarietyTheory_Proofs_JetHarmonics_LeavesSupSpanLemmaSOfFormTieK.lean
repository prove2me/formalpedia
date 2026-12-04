-- Prove2me | Definitions.hex_44.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeavesSupSpanLemmaSOfFormTieK
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeavesSupSpanLemmaSOfFormTieK
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T03:17:40.290923+00:00
-- url     : https://prove2.me/theorems/44d3e9fd-6c25-5b5b-bb4c-26a2b34a3a29
-- title:
--   Leaves Sup Span Lemma SOf Form Tie K
-- statement:
--   Definitions and structural lemmas for Leaves Sup Span Lemma SOf Form Tie K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LeavesSupSpanLemmaSOfFormTieK.lean

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_57.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupLatticeIsLatInStable
import Definitions.hex_7f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaSpansIsLatIn
import Definitions.hex_18.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ScaledSpanClauses
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevActMemMlat
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunWeightsSum
import Definitions.hex_e1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaStableOfAlgHom
import Definitions.hex_cf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProductsShortRec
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
namespace GlobalTheory.FormTies
end GlobalTheory.FormTies


