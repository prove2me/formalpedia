-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep.apply_mem_of_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:34:00.790647+00:00
-- url     : https://prove2.me/submissions/c2743e09-b41c-4682-bcae-1bddaad5de94

import Mathlib
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_f6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStep
import Theorems.hex_a5.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_apply_mem_idealV
import Theorems.hex_83.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_idealV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K A V : Type} [Field K] [CommRing A] [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
theorem _root_.solution (τ : A →+* Module.End K V) {U J₁ : Ideal A} {t : A}
    (h : ∀ a ∈ U, a * t ∈ J₁) {μ : V} (hμ : μ ∈ idealV τ U) : τ t μ ∈ idealV τ J₁ := by
  have : idealV τ U ≤ (idealV τ J₁).comap (τ t) := idealV_le τ fun a ha v => by
    rw [Submodule.mem_comap]
    show τ t (τ a v) ∈ _
    rw [← Module.End.mul_apply, ← map_mul, mul_comm]
    exact apply_mem_idealV τ (h a ha) v
  exact this hμ
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
