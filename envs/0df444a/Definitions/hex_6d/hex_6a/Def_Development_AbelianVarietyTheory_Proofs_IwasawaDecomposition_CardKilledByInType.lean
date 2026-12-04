-- Prove2me | Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardKilledByInType
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardKilledByInType
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:43:25.216521+00:00
-- url     : https://prove2.me/theorems/6d6ad16b-4544-56a4-87f3-f1168d0afc5b
-- title:
--   Card Killed By In Type
-- statement:
--   Definitions and structural lemmas for Card Killed By In Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardKilledByInType.lean

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.InertDivUniq
def minSum (s : List ℕ) (k : ℕ) : ℕ := (s.map (fun a => min a k)).sum
variable {E : Type} [Field E] [NumberField E]
def killedBy {M : Type} [AddCommGroup M] [Module (𝓞 E) M] (I : Ideal (𝓞 E)) : Set M := {x | ∀ r ∈ I, r • x = 0}
end GlobalTheory.InertDivUniq


