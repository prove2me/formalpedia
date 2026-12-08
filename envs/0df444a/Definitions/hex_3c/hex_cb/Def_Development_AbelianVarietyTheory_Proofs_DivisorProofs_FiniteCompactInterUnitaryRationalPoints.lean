-- Prove2me | Definitions.hex_3c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCompactInterUnitaryRationalPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCompactInterUnitaryRationalPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T04:19:33.746214+00:00
-- url     : https://prove2.me/theorems/3ccb66f7-c3e6-5220-85a8-ca8091a02c70
-- title:
--   Finite Compact Inter Unitary Rational Points
-- statement:
--   Definitions and structural lemmas for Finite Compact Inter Unitary Rational Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCompactInterUnitaryRationalPoints.lean

import Mathlib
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
namespace GlobalTheory.SphEis
end GlobalTheory.SphEis


