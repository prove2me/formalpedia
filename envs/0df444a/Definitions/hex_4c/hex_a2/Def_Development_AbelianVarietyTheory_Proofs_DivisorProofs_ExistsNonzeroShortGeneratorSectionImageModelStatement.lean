-- Prove2me | Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroShortGeneratorSectionImageModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroShortGeneratorSectionImageModelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:59:09.568798+00:00
-- url     : https://prove2.me/theorems/4ca2d6c1-e7ec-577c-9e47-8ce149e71d6c
-- title:
--   Exists Nonzero Short Generator Section Image Model Statement
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Short Generator Section Image Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroShortGeneratorSectionImageModelStatement.lean

import Mathlib
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroShortGeneratorSectionImageModel
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_0c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNonnegCurveDegree
import Definitions.hex_aa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageModelSectionsLinearRingOfIntegersStatement
import Definitions.hex_8d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSqSemilinearLeLatticeFrameNormSqStatement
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
open CategoryTheory AlgebraicGeometry


