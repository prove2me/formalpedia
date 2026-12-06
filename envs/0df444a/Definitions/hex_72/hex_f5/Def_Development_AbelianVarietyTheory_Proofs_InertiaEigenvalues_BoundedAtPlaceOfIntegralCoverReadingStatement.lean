-- Prove2me | Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAtPlaceOfIntegralCoverReadingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAtPlaceOfIntegralCoverReadingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:28:23.946484+00:00
-- url     : https://prove2.me/theorems/72f5465b-66de-5127-be41-1b000ba5a2c5
-- title:
--   Bounded At Place Of Integral Cover Reading Statement
-- statement:
--   Definitions and structural lemmas for Bounded At Place Of Integral Cover Reading Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BoundedAtPlaceOfIntegralCoverReadingStatement.lean

import Mathlib
import Definitions.hex_9a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAtPlaceOfIntegralCoverReading
import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar


