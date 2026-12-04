-- Prove2me | Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:33:15.899165+00:00
-- url     : https://prove2.me/theorems/f61abb82-ca5e-5f7c-9b17-aef5403221fd
-- title:
--   Mem Tensor Congruence Of Supported At Infinity
-- statement:
--   Definitions and structural lemmas for Mem Tensor Congruence Of Supported At Infinity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTensorCongruenceOfSupportedAtInfinity.lean

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
namespace GlobalTheory.HeckeExtend.AtInf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def uInf (F : Type) [Field F] [NumberField F] : AF F := ((1 : InfiniteAdeleRing F), (0 : FiniteAdeleRing (𝓞 F) F))
def uFin (F : Type) [Field F] [NumberField F] : AF F := ((0 : InfiniteAdeleRing F), (1 : FiniteAdeleRing (𝓞 F) F))
end GlobalTheory.HeckeExtend.AtInf


