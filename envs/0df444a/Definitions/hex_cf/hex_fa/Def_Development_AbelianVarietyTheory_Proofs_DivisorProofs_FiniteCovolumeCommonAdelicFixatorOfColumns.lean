-- Prove2me | Definitions.hex_cf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumns
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumns
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T18:58:06.293325+00:00
-- url     : https://prove2.me/theorems/cffaa0f9-a329-5dd0-93d5-9e855bcddb6c
-- title:
--   Finite Covolume Common Adelic Fixator Of Columns
-- statement:
--   Definitions and structural lemmas for Finite Covolume Common Adelic Fixator Of Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeCommonAdelicFixatorOfColumns.lean

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_1d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotientStatement
import Definitions.hex_3f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomeomorphColumnFixatorCoreUnitaryGroupStatement
import Definitions.hex_0e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroupStatement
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


