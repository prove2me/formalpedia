-- Prove2me | Definitions.hex_f3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwine
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:08.955181+00:00
-- url     : https://prove2.me/theorems/f380dd0a-f9aa-5f7a-83e2-15998590ddf2
-- title:
--   Split Local Schwartz Intertwine
-- statement:
--   Definitions and structural lemmas for Split Local Schwartz Intertwine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLocalSchwartzIntertwine.lean

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.EvZeroStd
section General
variable {X : Type} [TopologicalSpace X]
variable {L : (X → ℂ) → ℂ}
end General
section Columns
variable {k : Type} [Field k] {b a' : ℕ}
def skipCol (b a' : ℕ) (j : Fin (b + a')) : Fin (b + 2 + a') :=
  ⟨skip 0 (b + 1) j, by have := j.2; unfold skip; split_ifs <;> omega⟩
end Columns
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Classical in

def colInd {m n : ℕ} (s : kˣ) (j₀ : Fin n) (Z : Matrix (Fin m) (Fin n) k) : ℂ :=
  if (∀ i j, Z i j ∈ 𝒪[k]) ∧ ∀ i, Z i j₀ ∈ GlobalTheory.SplitWeil.cball s then 1 else 0
end Local
end GlobalTheory.EvZeroStd


