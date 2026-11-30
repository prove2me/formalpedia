-- Prove2me | Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:54:51.210919+00:00
-- url     : https://prove2.me/theorems/1ec65c7f-d1d5-4a27-9aa1-201f666ffbd0
-- title:
--   Eval Ring Point Dual Number Snd Linear Derivation
-- statement:
--   Definitions and structural lemmas for Eval Ring Point Dual Number Snd Linear Derivation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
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
namespace GlobalTheory.DualEval
end GlobalTheory.DualEval
namespace GlobalTheory.DualEval
attribute [local instance] RingHom.ker_isPrime
section Lift
variable {S K : Type} [CommRing S] [Field K] (ψ : S →+* K)
theorem isUnit_of_lifts (φ : S →+* DualNumber K) (hφ : ∀ s, (φ s).fst = ψ s)
    (y : (RingHom.ker ψ).primeCompl) : IsUnit (φ y) := by
  refine TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ?_
  rw [hφ]
  exact Ne.isUnit fun h0 => y.2 (by simpa [RingHom.mem_ker] using h0)
def liftAt (φ : S →+* DualNumber K) (hφ : ∀ s, (φ s).fst = ψ s) :
    Localization.AtPrime (RingHom.ker ψ) →+* DualNumber K :=
  IsLocalization.lift (M := (RingHom.ker ψ).primeCompl) (isUnit_of_lifts ψ φ hφ)
end Lift
end GlobalTheory.DualEval


