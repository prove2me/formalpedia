-- Prove2me | Definitions.hex_8c.hex_d8.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_HermitianSectionsHeightBound
-- name    : Development_WeilBound_CoreStatements_MinimalPrimeDimensions_HermitianSectionsHeightBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:12:45.443497+00:00
-- url     : https://prove2.me/theorems/8cd84244-d90e-5689-9e05-4a02a35f1835
-- title:
--   Hermitian Sections Height Bound
-- statement:
--   Definitions and structural lemmas for Hermitian Sections Height Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/HermitianSectionsHeightBound.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_6f.hex_25.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowFormHeightOfArch
import Definitions.hex_e6.hex_41.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralOfLintegral
import Definitions.hex_69.hex_dd.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HeightBoundOfHyp
import Definitions.hex_71.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHoldsStatement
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


