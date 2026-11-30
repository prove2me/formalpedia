-- Prove2me | Definitions.hex_62.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:20:30.091691+00:00
-- url     : https://prove2.me/theorems/62b50cf5-ae54-4093-a919-da9465744f23
-- title:
--   Hecke Comm Of Irreducible Multiplicity Le One
-- statement:
--   Definitions and structural lemmas for Hecke Comm Of Irreducible Multiplicity Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCommOfIrreducibleMultiplicityLeOne.lean

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FinGL.LeviWh
open GlobalTheory.FinGL Formalism.L2.DIV Module
section
variable {H : Type} [Group H] (U : Subgroup H) [Fintype U] (χ : H → ℂ)
def heckeIdem {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ H V) : Module.End ℂ V :=
  ((Fintype.card U : ℂ))⁻¹ • ∑ u : U, χ (u : H)⁻¹ • τ (u : H)
end
end GlobalTheory.FinGL.LeviWh


