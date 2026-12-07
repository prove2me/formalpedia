-- Prove2me | Definitions.hex_1d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierInversionUpToConstant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierInversionUpToConstant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:55:33.774552+00:00
-- url     : https://prove2.me/theorems/1d55aefc-0f43-5b35-8491-d673355b4822
-- title:
--   Local Fourier Inversion Up To Constant
-- statement:
--   Definitions and structural lemmas for Local Fourier Inversion Up To Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFourierInversionUpToConstant.lean

import Mathlib
import Definitions.hex_e4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementHasRationalWeilOperatorAdelicFourier
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Definitions.hex_bb.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierBijOnSchwartzBruhatFinitePlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.FourierLocInv
section General
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end General
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end GlobalTheory.FourierLocInv


