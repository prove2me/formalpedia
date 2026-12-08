-- Prove2me | Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T06:48:42.66609+00:00
-- url     : https://prove2.me/theorems/8acb47e8-ec3d-5e24-aced-d5f28c6d16aa
-- title:
--   Good Top Chern Form
-- statement:
--   Definitions and structural lemmas for Good Top Chern Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/GoodTopChernForm.lean

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Published
open AlgebraicGeometry CategoryTheory MvPolynomial GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
def GoodTopChernForm : Prop :=
  ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (m : ℕ) (E : Fr (ratOf X) (fun _ : Unit => m) 0)
    (O : X.X.Opens) (H H₀ : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ),
    IsMetricOn E O H → IsGood E O H → IsMetricOn E ⊤ H₀ →
      ∀ t : ℝ, HasChernIntegral E ⊤ H₀ (MvPolynomial.X ((), X.dim)) t →
        HasChernIntegral E O H (MvPolynomial.X ((), X.dim)) t
end GlobalTheory.Published
end


