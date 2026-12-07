-- Prove2me | Definitions.hex_97.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorLocalVanishStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorLocalVanishStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:01:15.451454+00:00
-- url     : https://prove2.me/theorems/97059f97-6f44-5af6-82b1-b45fbe1af880
-- title:
--   Hermitian Tensor Local Vanish Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Tensor Local Vanish Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianTensorLocalVanishStatement.lean

import Mathlib
import Definitions.hex_0c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorLocalVanish
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_53.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianSplitSymplecticPairStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


