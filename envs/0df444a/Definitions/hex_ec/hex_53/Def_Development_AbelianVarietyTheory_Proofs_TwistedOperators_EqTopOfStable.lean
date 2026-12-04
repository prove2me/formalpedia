-- Prove2me | Definitions.hex_ec.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqTopOfStable
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqTopOfStable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:18:18.007779+00:00
-- url     : https://prove2.me/theorems/ec53270d-9be5-5cb9-a635-27cdd1cebb9a
-- title:
--   Eq Top Of Stable
-- statement:
--   Definitions and structural lemmas for Eq Top Of Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqTopOfStable.lean

import Mathlib
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FlathTensorProduct
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnitaryIrreducibleAdmissible
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GroupAverageProjection
open GlobalTheory.PRep
section Mean
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
def mean (τ : Representation ℂ H V) (N : Subgroup H) [Fintype (H ⧸ N)] : V →ₗ[ℂ] V :=
  (Fintype.card (H ⧸ N) : ℂ)⁻¹ • ∑ q : H ⧸ N, τ q.out
def aug (τ : Representation ℂ H V) : Submodule ℂ V := Submodule.span ℂ {w | ∃ k v, w = τ k v - v}
end Mean
section Hecke
variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
end Hecke
end GlobalTheory.GroupAverageProjection
end


