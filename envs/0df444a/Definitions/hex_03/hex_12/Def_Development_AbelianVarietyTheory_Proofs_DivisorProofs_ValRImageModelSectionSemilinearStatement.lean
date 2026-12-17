-- Prove2me | Definitions.hex_03.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRImageModelSectionSemilinearStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRImageModelSectionSemilinearStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:56:02.997403+00:00
-- url     : https://prove2.me/theorems/0312c9bb-c4d1-5b96-bcca-d7e09f5f5521
-- title:
--   Val RImage Model Section Semilinear Statement
-- statement:
--   Definitions and structural lemmas for Val RImage Model Section Semilinear Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValRImageModelSectionSemilinearStatement.lean

import Mathlib
import Definitions.hex_bb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRImageModelSectionSemilinear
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


