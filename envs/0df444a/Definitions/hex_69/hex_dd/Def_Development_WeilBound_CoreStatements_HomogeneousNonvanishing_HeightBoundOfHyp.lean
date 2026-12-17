-- Prove2me | Definitions.hex_69.hex_dd.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HeightBoundOfHyp
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HeightBoundOfHyp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:13:45.267572+00:00
-- url     : https://prove2.me/theorems/69dd6a4d-4666-5cf8-b914-32888a6b5c6b
-- title:
--   Height Bound Of Hyp
-- statement:
--   Definitions and structural lemmas for Height Bound Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/HeightBoundOfHyp.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_30.hex_87.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzHeightRVolUpModelMat
import Definitions.hex_79.hex_4b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfOf
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
import Definitions.hex_0a.hex_c2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_MulEqOneOfComb
import Definitions.hex_4c.hex_93.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFFromSpecStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open PositivityTheory.UnitarySelfGeneration.UnitProductCombination


