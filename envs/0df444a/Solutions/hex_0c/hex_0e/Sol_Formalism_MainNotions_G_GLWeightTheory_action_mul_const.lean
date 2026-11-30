-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.action_mul_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:57.452855+00:00
-- url     : https://prove2.me/submissions/287748e6-1c60-49db-9f9d-f8a77d48a641

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n K V} {a : Fin n} {g : ℤ → ℤ} (hg : ActsByIntegralPolynomial E a g) (c : ℤ) :
    ActsByIntegralPolynomial E a (fun z => g z * c) := by
  obtain ⟨u, hu, hux⟩ := hg
  refine ⟨u * ((c : Module.End K V)), Subring.mul_mem _ hu (intCast_mem (binomialDiagonalSubring E) c), fun ν x hx => ?_⟩
  rw [Module.End.mul_apply, Module.End.intCast_apply, map_zsmul, hux ν x hx,
    ← Int.cast_smul_eq_zsmul K, smul_smul]
  congr 1
  push_cast
  ring
end Formalism.MainNotions.G.GLWeightTheory
