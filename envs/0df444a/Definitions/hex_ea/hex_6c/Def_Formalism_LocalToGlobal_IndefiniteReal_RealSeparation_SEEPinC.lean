-- Prove2me | Definitions.hex_ea.hex_6c.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SEEPinC
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SEEPinC
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:14:02.376051+00:00
-- url     : https://prove2.me/theorems/ea6c37e7-1ea2-5d56-abd1-b825de8906d1
-- title:
--   SEEPin C
-- statement:
--   Definitions and structural lemmas for SEEPin C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/SEEPinC.lean

import Definitions.hex_47.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SEEPin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Formalism.L2.Theta Formalism.IndefR.Mult Formalism.L2.SG.RowDict Formalism.IndefR.AutomorphicEvaluation
  Formalism.IndefR.Links
namespace Formalism.IndefR.Mi
variable {D : D7} {S : D.what₂.Tau → SPar}
def SEEPinC {M : DSModel (D.sp.Y 0) S} (HE : HMod (MMap M)) (t : Bool) (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
    (μ : Measure (GA D (D.sp.Y 0))) (𝓕 : Set (GA D (D.sp.Y 0))) (E : Submodule ℂ (MMap M)) (G : GoodOp X)
    (ι : GA D (D.sp.Y 0) ≃* X.B.I.GA) (tS : GA D (D.sp.Y 0)) (c κ : ℝ)
    (J : Set (GA D (D.sp.Y 0))) (χ : GA D (D.sp.Y 0) → ℂ) (KS : Set X.B.I.GA) (χS : X.B.I.GA → ℂ)
    (sEE : Tw t HE.H →ₗ⋆[ℂ] Tw t (Formalism.L2.SG.PoincareInHH.PoincareSetting.HHX X)) : Prop :=
  ConjLevel tS⁻¹ J χ (ι ⁻¹' KS) (fun k => χS (ι k)) ∧ 0 < κ ∧
    ∀ (x : Tw t HE.H) (hx : HE.e (Tw.out x) ∈ E),
      sEE x = Tw.mk t ((κ : ℂ) • sEEofTT M μ 𝓕 E X G ι tS c ⟨HE.e (Tw.out x), hx⟩)
end Formalism.IndefR.Mi


