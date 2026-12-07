-- Prove2me | Definitions.hex_cd.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveRegularStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveRegularStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:34:28.778384+00:00
-- url     : https://prove2.me/theorems/cdc936a0-14d0-5676-af98-a2a479257ebc
-- title:
--   Weil Eigen Bijective Regular Statement
-- statement:
--   Definitions and structural lemmas for Weil Eigen Bijective Regular Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenBijectiveRegularStatement.lean

import Mathlib
import Definitions.hex_a9.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveRegular
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal


