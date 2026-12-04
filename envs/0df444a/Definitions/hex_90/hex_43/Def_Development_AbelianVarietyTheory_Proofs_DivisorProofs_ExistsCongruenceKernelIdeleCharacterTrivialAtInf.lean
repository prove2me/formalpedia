-- Prove2me | Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:29:43.208138+00:00
-- url     : https://prove2.me/theorems/9043e418-2a45-59f4-9089-95c996dafa51
-- title:
--   Exists Congruence Kernel Idele Character Trivial At Inf
-- statement:
--   Definitions and structural lemmas for Exists Congruence Kernel Idele Character Trivial At Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCongruenceKernelIdeleCharacterTrivialAtInf.lean

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
namespace GlobalTheory.HeckeExtend
variable (F : Type) [Field F] [NumberField F]
def finU : (Af F)ˣ →* (AF F)ˣ := Units.map (MonoidHom.inr (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
def sndU : (AF F)ˣ →* (Af F)ˣ := Units.map (MonoidHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
end GlobalTheory.HeckeExtend
end


