-- Prove2me | Definitions.hex_9f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomainAltBis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomainAltBis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:13:23.847803+00:00
-- url     : https://prove2.me/theorems/9fcbe800-9d95-5a63-9922-f280e67cc1a2
-- title:
--   Exists Unipotent Fundamental Domain Alt Bis
-- statement:
--   Definitions and structural lemmas for Exists Unipotent Fundamental Domain Alt Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentFundamentalDomainAltBis.lean

import Mathlib
import Definitions.hex_92.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundDomUnipAdapted
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


