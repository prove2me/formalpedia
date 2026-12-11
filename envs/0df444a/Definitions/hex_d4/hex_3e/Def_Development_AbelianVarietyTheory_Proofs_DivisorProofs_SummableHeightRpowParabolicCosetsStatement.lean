-- Prove2me | Definitions.hex_d4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableHeightRpowParabolicCosetsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableHeightRpowParabolicCosetsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:50:34.475487+00:00
-- url     : https://prove2.me/theorems/d43e0288-f82e-5f3b-825f-43f9fd2a58b4
-- title:
--   Summable Height Rpow Parabolic Cosets Statement
-- statement:
--   Definitions and structural lemmas for Summable Height Rpow Parabolic Cosets Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableHeightRpowParabolicCosetsStatement.lean

import Mathlib
import Definitions.hex_7b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableHeightRpowParabolicCosets
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)


