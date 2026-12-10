-- Prove2me | Definitions.hex_78.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsDetRationalPointsGodement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsDetRationalPointsGodement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T11:45:36.055898+00:00
-- url     : https://prove2.me/theorems/78416c72-0c3a-5372-b20d-c2082efeb442
-- title:
--   Summable Abs Det Rational Points Godement
-- statement:
--   Definitions and structural lemmas for Summable Abs Det Rational Points Godement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableAbsDetRationalPointsGodement.lean

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_55.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionLeviGLIsotropicFrameStatement
import Definitions.hex_83.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerBoundDiagonalExponentsRationalPointStatement
import Definitions.hex_a4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardRationalPointsFixerTorusClassesLeStatement
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SummableOfCount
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
open scoped Pointwise
noncomputable section
namespace GlobalTheory.SphEis.Summ
end GlobalTheory.SphEis.Summ
end


