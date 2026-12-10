-- Prove2me | Definitions.hex_7b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableHeightRpowParabolicCosets
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableHeightRpowParabolicCosets
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T15:26:52.087742+00:00
-- url     : https://prove2.me/theorems/7be56b7d-6c8b-56d1-acd8-c398dc9bfcb0
-- title:
--   Summable Height Rpow Parabolic Cosets
-- statement:
--   Definitions and structural lemmas for Summable Height Rpow Parabolic Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableHeightRpowParabolicCosets.lean

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviSectionIsotropicFrameStatement
import Definitions.hex_e3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsDetRationalPointsGodementStatement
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


