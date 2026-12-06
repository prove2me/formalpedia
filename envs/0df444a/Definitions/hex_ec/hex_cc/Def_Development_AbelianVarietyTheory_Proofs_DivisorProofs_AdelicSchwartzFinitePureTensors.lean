-- Prove2me | Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:34:10.765791+00:00
-- url     : https://prove2.me/theorems/eccc5acc-1191-5ce1-abbc-d254da938934
-- title:
--   Adelic Schwartz Finite Pure Tensors
-- statement:
--   Definitions and structural lemmas for Adelic Schwartz Finite Pure Tensors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFinitePureTensors.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_6e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqFinsetSumPureTensorCosetIndicator
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Classical
noncomputable section
namespace GlobalTheory.SchADecomp
open Topology Filter
variable {F : Type} [Field F] [NumberField F]
variable (F) in

def intA : AddSubgroup (FiniteAdeleRing (𝓞 F) F) where
  carrier := {a | ∀ v : Pl F, a v ∈ v.adicCompletionIntegers F}
  zero_mem' := fun v => zero_mem (v.adicCompletionIntegers F)
  add_mem' := fun ha hb v => add_mem (ha v) (hb v)
  neg_mem' := fun ha v => neg_mem (ha v)
variable (F) in

def intP (κ : Type) : AddSubgroup (κ → FiniteAdeleRing (𝓞 F) F) := AddSubgroup.pi Set.univ fun _ => intA F
end GlobalTheory.SchADecomp
namespace GlobalTheory.SchADecomp
open Topology Filter
variable {F : Type} [Field F] [NumberField F]
def locInd {κ : Type} (c : FiniteAdeleRing (𝓞 F) F) (r : κ → FiniteAdeleRing (𝓞 F) F) (v : Pl F) :
    (κ → Fv F v) → ℂ :=
  Set.indicator {x | ∀ i, c v * (x i - r i v) ∈ v.adicCompletionIntegers F} 1
end GlobalTheory.SchADecomp


