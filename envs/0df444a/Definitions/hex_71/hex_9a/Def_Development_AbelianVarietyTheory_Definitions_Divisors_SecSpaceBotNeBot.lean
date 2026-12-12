-- Prove2me | Definitions.hex_71.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecSpaceBotNeBot
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_SecSpaceBotNeBot
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:22:07.472499+00:00
-- url     : https://prove2.me/theorems/719a37f8-2b1d-50ee-b4bf-900ef9a05794
-- title:
--   Sec Space Bot Ne Bot
-- statement:
--   Definitions and structural lemmas for Sec Space Bot Ne Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecSpaceBotNeBot.lean

import Mathlib
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsComplSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
namespace GlobalTheory.SWInt.Model
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
open Classical in

def ind (w g : UA σ J₂) (𝓓 : Set (unipN σ J₂)) (y : UA σ J₂) : ℂ := if ∃ x ∈ 𝓓, y = w * (x : UA σ J₂) * g then 1 else 0
end GlobalTheory.SWInt.Model
end


