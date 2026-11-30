-- Prove2me | Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:19:09.00469+00:00
-- url     : https://prove2.me/theorems/c2165a56-a853-58b6-b0dc-69a38e35eb10
-- title:
--   Algebra Map Zp Injective
-- statement:
--   Definitions and structural lemmas for Algebra Map Zp Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapZpInjective.lean

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
import Definitions.hex_03.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedIntegersAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.K5 GlobalTheory.Glue
namespace GlobalTheory.GeoFix
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
def InR (ψ : O0 p →+* Ω) (y : Ω) : Prop :=
  ∃ (d : ℕ) (e : Fin d → Ω) (b : Fin d → O0 p), (∀ t, IsInt p (e t) ∧ IsAlgZp p (e t)) ∧
    y = ∑ t, e t * ψ (b t)
variable (p Ω) in

abbrev zpAlg : Algebra ℤ_[p] Ω := ((algebraMap (O0 p) Ω).comp (algebraMap ℤ_[p] (O0 p))).toAlgebra
end GlobalTheory.GeoFix


