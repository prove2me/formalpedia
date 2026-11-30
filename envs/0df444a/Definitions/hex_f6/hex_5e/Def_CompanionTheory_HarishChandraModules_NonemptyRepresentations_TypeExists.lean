-- Prove2me | Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
-- name    : CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:03:21.965835+00:00
-- url     : https://prove2.me/theorems/f65e17f2-4993-48c0-bf77-df5b7ab5fcd1
-- title:
--   Type Exists
-- statement:
--   Definitions and structural lemmas for Type Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace CompanionTheory.D.Inhab.TypeExists
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P CompanionTheory.D.Inhab
variable {k r : ℕ}
def fm (B : Fin k → Fin (2 * r + k + 1) → ℂ) (g : Mx k r) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b => herm (Hpk k r) (g *ᵥ B b) (B a)
variable {z : Fin (2 * r + k + 1) → ℂ} {B : Fin k → Fin (2 * r + k + 1) → ℂ}
variable {ν : Fin k → ℤ} (R : HWRep k ν)
def πR (B : Fin k → Fin (2 * r + k + 1) → ℂ) (g : Mx k r) : EuclideanSpace ℂ R.I →L[ℂ] EuclideanSpace ℂ R.I :=
  Matrix.toEuclideanCLM (n := R.I) (𝕜 := ℂ) (R.ρ (fm B g))
end CompanionTheory.D.Inhab.TypeExists


