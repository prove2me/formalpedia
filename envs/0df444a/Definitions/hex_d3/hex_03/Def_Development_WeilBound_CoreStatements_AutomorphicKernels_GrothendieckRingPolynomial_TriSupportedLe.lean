-- Prove2me | Definitions.hex_d3.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriSupportedLe
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriSupportedLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T06:13:11.121952+00:00
-- url     : https://prove2.me/theorems/d3037dc9-0291-5c69-8e20-9f7daee19768
-- title:
--   Tri Supported Le
-- statement:
--   Definitions and structural lemmas for Tri Supported Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/TriSupportedLe.lean

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
namespace PositivityTheory.Groth.ChartWirtingerDerivatives
def toZAlg {σ : Type*} (ψ : MvPolynomial σ ℤ →+* MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial σ ℤ :=
  AlgHom.mk ψ (by
    intro r
    show ψ (algebraMap ℤ (MvPolynomial σ ℤ) r) = algebraMap ℤ (MvPolynomial σ ℤ) r
    rw [algebraMap_eq, eq_intCast C r]
    exact map_intCast ψ r)
end PositivityTheory.Groth.ChartWirtingerDerivatives
namespace PositivityTheory.Groth
end PositivityTheory.Groth


