-- Prove2me | Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:59:59.333278+00:00
-- url     : https://prove2.me/theorems/b532179b-c3ab-5334-aa6b-41360e0c1928
-- title:
--   Exists Fields Ok Eleven
-- statement:
--   Definitions and structural lemmas for Exists Fields Ok Eleven, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFieldsOkEleven.lean

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
namespace GlobalTheory.GO.EighthRoots
section Quartic
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (σ : E ≃ₐ[ℚ] E)
@[reducible] def quarticFields : Fields where
  F := maximalRealSubfield E
  E := E
  K := E
  starE := IsCMField.starRing E
  starK := IsCMField.starRing E
  Tau := Bool
  emb := fun b => if b then (σ : E →+* E) else RingHom.id E
def conj : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
end Quartic
end GlobalTheory.GO.EighthRoots


