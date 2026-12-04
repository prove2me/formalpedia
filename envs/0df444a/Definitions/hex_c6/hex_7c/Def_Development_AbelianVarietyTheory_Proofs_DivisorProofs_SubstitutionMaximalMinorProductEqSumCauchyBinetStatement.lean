-- Prove2me | Definitions.hex_c6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstitutionMaximalMinorProductEqSumCauchyBinetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstitutionMaximalMinorProductEqSumCauchyBinetStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T17:03:01.079669+00:00
-- url     : https://prove2.me/theorems/c67c7819-9b30-57da-b65f-41dcd8cd2b23
-- title:
--   Substitution Maximal Minor Product Eq Sum Cauchy Binet Statement
-- statement:
--   Definitions and structural lemmas for Substitution Maximal Minor Product Eq Sum Cauchy Binet Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstitutionMaximalMinorProductEqSumCauchyBinetStatement.lean

import Mathlib
import Definitions.hex_e1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstitutionMaximalMinorProductEqSumCauchyBinet
import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar


