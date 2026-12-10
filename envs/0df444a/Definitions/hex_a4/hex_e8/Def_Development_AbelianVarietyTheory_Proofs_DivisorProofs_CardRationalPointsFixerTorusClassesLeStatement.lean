-- Prove2me | Definitions.hex_a4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardRationalPointsFixerTorusClassesLeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardRationalPointsFixerTorusClassesLeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T09:57:36.597053+00:00
-- url     : https://prove2.me/theorems/a4e8559b-346e-5e02-a544-2a7eb70f33ce
-- title:
--   Card Rational Points Fixer Torus Classes Le Statement
-- statement:
--   Definitions and structural lemmas for Card Rational Points Fixer Torus Classes Le Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardRationalPointsFixerTorusClassesLeStatement.lean

import Mathlib
import Definitions.hex_4d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardRationalPointsFixerTorusClassesLe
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


