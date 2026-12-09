-- Prove2me | Definitions.hex_52.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeMulOfUnipotentCoverDiscreteSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeMulOfUnipotentCoverDiscreteSubgroup
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T17:47:23.572767+00:00
-- url     : https://prove2.me/theorems/527ddf94-f578-53bd-8d70-c34dc8c82360
-- title:
--   Card Le Mul Of Unipotent Cover Discrete Subgroup
-- statement:
--   Definitions and structural lemmas for Card Le Mul Of Unipotent Cover Discrete Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLeMulOfUnipotentCoverDiscreteSubgroup.lean

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundDomainLeCardMulOfTranslateCoverStatement
import Definitions.hex_f7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjNormalizerEqConstMulHaarStatement
import Definitions.hex_42.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingCountInequivalentDiscreteSubgroupStatement
import Definitions.hex_02.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureTranslateShellLeDivModulusStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Pointwise
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
namespace GlobalTheory.SphEis
end GlobalTheory.SphEis


