-- Prove2me | Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
-- name    : Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T20:33:19.677268+00:00
-- url     : https://prove2.me/theorems/ae6f84e2-ab8b-530f-934e-cdd64607e8d5
-- title:
--   Gam At
-- statement:
--   Definitions and structural lemmas for Gam At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/GamAt.lean

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RunIn
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
def GamAt {D : D7} (T : Core D) : Prop :=
  ∀ j, InR D j → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → ∀ (k : (T.U j σ).Comp) (γ : GL (Fin D.R.r) D.host.E),
    IsUStab ((T.U j σ).X k).Gm ((T.U j σ).X k).Λ γ →
    (∀ x ∈ ((T.U j σ).X k).Λ, ∃ y ∈ ((T.U j σ).X k).Λ,
      Matrix.mulVec (γ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E) x - x = (T.Q.l.M : D.host.E) • y) →
    γ ∈ ((T.U j σ).X k).Γ
def l1At {K : Type} [Field K] {ι : Type} (σ : K →+* ℂ) (P : MvPolynomial ι K) : ℝ :=
  ∑ m ∈ P.support, ‖σ (P.coeff m)‖
end GlobalTheory.RunIn


