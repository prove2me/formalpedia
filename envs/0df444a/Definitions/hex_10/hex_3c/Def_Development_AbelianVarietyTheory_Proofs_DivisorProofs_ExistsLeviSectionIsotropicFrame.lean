-- Prove2me | Definitions.hex_10.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviSectionIsotropicFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviSectionIsotropicFrame
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T05:53:25.936376+00:00
-- url     : https://prove2.me/theorems/103c83ec-3bf9-59fc-bf1f-1f661cc6a534
-- title:
--   Exists Levi Section Isotropic Frame
-- statement:
--   Definitions and structural lemmas for Exists Levi Section Isotropic Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviSectionIsotropicFrame.lean

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousLvMat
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


