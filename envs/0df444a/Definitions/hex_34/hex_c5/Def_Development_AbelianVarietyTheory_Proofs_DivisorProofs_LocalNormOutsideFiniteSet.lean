-- Prove2me | Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:00.315742+00:00
-- url     : https://prove2.me/theorems/34c5ec6e-921b-520a-8416-e46d96336590
-- title:
--   Local Norm Outside Finite Set
-- statement:
--   Definitions and structural lemmas for Local Norm Outside Finite Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FixedNormCls
def ord {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (x : L) : ℤ :=
  -WithZero.log (w.valuation L x)
def primeUnit {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
def conjEquiv {L : Type} [Field L] [Algebra ℚ L] (c : L →ₐ[ℚ] L) (hc : ∀ x, c (c x) = x) : L ≃ₐ[ℚ] L :=
  AlgEquiv.ofAlgHom c c (AlgHom.ext hc) (AlgHom.ext hc)
end GlobalTheory.FixedNormCls


