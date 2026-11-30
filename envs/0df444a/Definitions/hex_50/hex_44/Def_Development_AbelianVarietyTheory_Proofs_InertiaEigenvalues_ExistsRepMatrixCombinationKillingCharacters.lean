-- Prove2me | Definitions.hex_50.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepMatrixCombinationKillingCharacters
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepMatrixCombinationKillingCharacters
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:27:03.432296+00:00
-- url     : https://prove2.me/theorems/50448e25-0acb-5b3b-b0b3-259ac10f4e50
-- title:
--   Exists Rep Matrix Combination Killing Characters
-- statement:
--   Definitions and structural lemmas for Exists Rep Matrix Combination Killing Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepMatrixCombinationKillingCharacters.lean

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
namespace GlobalTheory.MatCorner
variable {Γ A : Type} [Group Γ] [CommRing A] {r : ℕ}
def pairOf (ρ : Γ →* GL (Fin r) A) (χ : ℕ → (Γ →* Aˣ)) (g : Γ) :
    Matrix (Fin r) (Fin r) A × (ℕ → A) :=
  (mat ρ g, fun c => ((χ c g : Aˣ) : A))
end GlobalTheory.MatCorner


