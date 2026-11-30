-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.coords_of_common_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:24.463054+00:00
-- url     : https://prove2.me/submissions/769d0619-8fb4-47b5-88bd-8b329056b2c6

import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
import Definitions.hex_32.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CoordsOfCommonEigenvector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix TensorProduct
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution {k k' M M' I J : Type*} [Field k] [Field k'] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k' M']
    [Fintype I] [DecidableEq I] (φ : k →+* k') (β : M →ₛₗ[φ] M') (c : Module.Basis I k M) (c' : Module.Basis I k' M')
    (hc : ∀ i, c' i = β (c i)) (T : J → Module.End k M) (S : J → Module.End k' M') (h : ∀ j x, β (T j x) = S j (β x))
    (θ : J → k') (x : M') (hx0 : x ≠ 0) (hx : ∀ j, S j x = θ j • x) :
    ∃ y : I → k', y ≠ 0 ∧ ∀ j, (LinearMap.toMatrix c c (T j)).map φ *ᵥ y = θ j • y := by
  have hm : ∀ j, (LinearMap.toMatrix c c (T j)).map φ = LinearMap.toMatrix c' c' (S j) := fun j => by
    ext p q
    rw [map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hc, ← h]
    conv_rhs => rw [← c.sum_repr (T j (c q)), map_sum]
    simp [LinearMap.map_smulₛₗ, ← hc, Finsupp.single_apply]
  refine ⟨c'.repr x, fun h0 => hx0 (c'.repr.injective (by ext p; simpa using congrFun h0 p)), fun j => ?_⟩
  rw [hm, LinearMap.toMatrix_mulVec_repr, hx, map_smul]
  rfl
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
