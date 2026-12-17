-- Prove2me | Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNefModelImage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNefModelImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:36:44.264251+00:00
-- url     : https://prove2.me/theorems/90e558cf-46bc-5929-9b0a-67f0bd7e1226
-- title:
--   Exists Nef Model Image
-- statement:
--   Definitions and structural lemmas for Exists Nef Model Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNefModelImage.lean

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_b6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageDegreePositiveStatement
import Definitions.hex_af.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefShiftedFubiniStudyOfShortGeneratorsStatement
import Definitions.hex_ca.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsHeightLowerBoundStatement
import Definitions.hex_96.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSectionsHeightBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
namespace GlobalTheory.CovHt
end GlobalTheory.CovHt


