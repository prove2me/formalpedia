-- Prove2me | Definitions.hex_9f.hex_dc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthFrac
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthFrac
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:27:18.888195+00:00
-- url     : https://prove2.me/theorems/9fdce983-a9e1-4d67-8156-8e8364c145ca
-- title:
--   Length Frac
-- statement:
--   Definitions and structural lemmas for Length Frac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthFrac.lean

import Definitions.hex_10.hex_c3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Selmer
open Matrix Module
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {n : Type*} [Fintype n] [DecidableEq n]
  {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
noncomputable def fracInv (K : Type*) [Field K] [Algebra O K] (Φ : Matrix n n O) :
    (n → O) →ₗ[O] (n → FracMod O K) :=
  LinearMap.pi fun i => (1 : Submodule O K).mkQ ∘ₗ
    LinearMap.toSpanSingleton O K (algebraMap O K Φ.det)⁻¹ ∘ₗ LinearMap.proj i ∘ₗ
      Φ.adjugate.mulVecLin
end KStar.Selmer


