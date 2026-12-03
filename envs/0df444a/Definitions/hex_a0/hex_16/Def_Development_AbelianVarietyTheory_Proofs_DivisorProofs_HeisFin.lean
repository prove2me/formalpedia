-- Prove2me | Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T08:27:09.318152+00:00
-- url     : https://prove2.me/theorems/a01633d4-ea8f-567a-8a6a-fdcaec19f483
-- title:
--   Heis Fin
-- statement:
--   Definitions and structural lemmas for Heis Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisFin.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM
namespace GlobalTheory.FinHeis
variable (F : Type) [Field F] [NumberField F] {κ : Type}
def finA (z : Af F) : AF F := LinearMap.inr F (Ainf F) (Af F) z
def heisA [Fintype κ] (ψ : AddChar (AF F) ℂ) (a b : κ → Af F) (Φ : (κ → AF F) → ℂ) : (κ → AF F) → ℂ :=
  fun x => ψ (x ⬝ᵥ fun i => finA F (b i)) * Φ (x + fun i => finA F (a i))
def heisFin [Fintype κ] (ψ : AddChar (AF F) ℂ) (a b : κ → Af F) (g : (κ → Af F) → ℂ) : (κ → Af F) → ℂ :=
  fun z => ψ (finA F (z ⬝ᵥ b)) * g (z + a)
def pt (y : κ → mixedEmbedding.mixedSpace F) (z : κ → Af F) : κ → AF F :=
  fun i => ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (y i), z i)
end GlobalTheory.FinHeis
end


