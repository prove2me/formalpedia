-- Prove2me | Definitions.hex_4f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortGeneratorSectionsSmallShiftedFubiniStudyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortGeneratorSectionsSmallShiftedFubiniStudyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:07:46.700833+00:00
-- url     : https://prove2.me/theorems/4f0815f8-9c94-51c3-958f-b0eecff4d399
-- title:
--   Short Generator Sections Small Shifted Fubini Study Statement
-- statement:
--   Definitions and structural lemmas for Short Generator Sections Small Shifted Fubini Study Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortGeneratorSectionsSmallShiftedFubiniStudyStatement.lean

import Mathlib
import Definitions.hex_f4.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortGeneratorSectionsSmallShiftedFubiniStudy
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_0c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNonnegCurveDegree
import Definitions.hex_aa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageModelSectionsLinearRingOfIntegersStatement
import Definitions.hex_8d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSqSemilinearLeLatticeFrameNormSqStatement
import Definitions.hex_03.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRImageModelSectionSemilinearStatement
import Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroShortGeneratorSectionImageModelStatement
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


