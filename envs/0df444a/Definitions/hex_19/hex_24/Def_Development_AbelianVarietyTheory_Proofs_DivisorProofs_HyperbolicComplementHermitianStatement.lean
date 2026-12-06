-- Prove2me | Definitions.hex_19.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementHermitianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementHermitianStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:20:01.723836+00:00
-- url     : https://prove2.me/theorems/1924cf07-dc1e-5608-860f-9d8a93a778a0
-- title:
--   Hyperbolic Complement Hermitian Statement
-- statement:
--   Definitions and structural lemmas for Hyperbolic Complement Hermitian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementHermitianStatement.lean

import Mathlib
import Definitions.hex_ce.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementHermitian
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


