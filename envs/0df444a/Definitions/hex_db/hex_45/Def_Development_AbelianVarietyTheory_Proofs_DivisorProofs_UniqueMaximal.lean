-- Prove2me | Definitions.hex_db.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueMaximal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueMaximal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:49:16.332299+00:00
-- url     : https://prove2.me/theorems/db454ac4-f4c1-5d94-98d7-d9e1d343ba1d
-- title:
--   Unique Maximal
-- statement:
--   Definitions and structural lemmas for Unique Maximal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniqueMaximal.lean

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSB
import Definitions.hex_bb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSup
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_bc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsExistsBis
import Definitions.hex_ed.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityForLocOps
import Definitions.hex_37.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoatomOfFiniteLength
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.Published
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.HoweNonsplit
open GlobalTheory.HoweAdelic
end GlobalTheory.HoweNonsplit
end


