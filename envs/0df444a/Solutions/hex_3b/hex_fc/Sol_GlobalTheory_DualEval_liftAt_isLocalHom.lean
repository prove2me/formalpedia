-- Prove2me | solution 1 for GlobalTheory.DualEval.liftAt_isLocalHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:47:45.239156+00:00
-- url     : https://prove2.me/submissions/696e4493-97c4-4610-8e95-1896c5d8781f

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
import Theorems.hex_cd.hex_45.Thm_P2M_GlobalTheory_DualEval_liftAt_mk__mul_3cd3d6d4e09e
import Theorems.hex_fd.hex_f5.Thm_GlobalTheory_DualEval_psi_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.DualEval
attribute [local instance] RingHom.ker_isPrime
variable {S K : Type} [CommRing S] [Field K] (ψ : S →+* K)
namespace GlobalTheory.DualEval
theorem _root_.solution (φ : S →+* DualNumber K) (hφ : ∀ s, (φ s).fst = ψ s) :
    IsLocalHom ((TrivSqZeroExt.fstHom K K K).toRingHom.comp (liftAt ψ φ hφ)) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker ψ).primeCompl x
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hs
  have e1 : (liftAt ψ φ hφ (IsLocalization.mk' (Localization.AtPrime (RingHom.ker ψ)) s t)).fst *
      ψ t = ψ s := by
    rw [← hφ, ← hφ, ← liftAt_mk'_mul ψ φ hφ s t]
    rfl
  have hs0 : ψ s = 0 := by simpa [RingHom.mem_ker] using hs
  rw [hs0] at e1
  have hne : (liftAt ψ φ hφ (IsLocalization.mk' (Localization.AtPrime (RingHom.ker ψ)) s t)).fst
      ≠ 0 := hx.ne_zero
  exact hne ((mul_eq_zero.1 e1).resolve_right (psi_ne_zero ψ t))
end GlobalTheory.DualEval
