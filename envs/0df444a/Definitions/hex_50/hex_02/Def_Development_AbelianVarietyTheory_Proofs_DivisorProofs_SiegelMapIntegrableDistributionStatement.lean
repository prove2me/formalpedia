-- Prove2me | Definitions.hex_50.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelMapIntegrableDistributionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelMapIntegrableDistributionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:53:53.09921+00:00
-- url     : https://prove2.me/theorems/50029bb5-b395-553e-b836-7dcf1389a0f8
-- title:
--   Siegel Map Integrable Distribution Statement
-- statement:
--   Definitions and structural lemmas for Siegel Map Integrable Distribution Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelMapIntegrableDistributionStatement.lean

import Mathlib
import Definitions.hex_9d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelMapIntegrableDistribution
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical


