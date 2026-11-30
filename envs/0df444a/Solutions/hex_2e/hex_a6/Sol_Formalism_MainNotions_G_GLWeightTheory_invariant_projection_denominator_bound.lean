-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.invariant_projection_denominator_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:27:24.273769+00:00
-- url     : https://prove2.me/submissions/92033495-467a-4521-9712-b015bea9a36c

import Definitions.hex_e9.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionKillsNonzeroWeight
import Definitions.hex_16.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionDenominatorBound
import Theorems.hex_9c.hex_31.Thm_Formalism_MainNotions_G_GLWeightTheory_denominator_chain_bound
import Theorems.hex_3b.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_subring_preserves_lattice
import Theorems.hex_ff.hex_cd.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_through_zero_weight
import Theorems.hex_9b.hex_b4.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_projection_mem_weightSpace
import Theorems.hex_10.hex_b6.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_projections_integral_findim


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
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (p : ℕ) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero (KK O)] (n : ℕ) (V : Type) [AddCommGroup V]
    [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V] [FiniteDimensional (KK O) V]
    (E : GLOps n (KK O) V) (hE : IsGLRep E) (M : Submodule O V) (hM : UZStable (O := O) E M)
    (Inv : Module.End (KK O) V) (hInv : IsInvProj E Inv) (L de : ℕ) (hA : ExtremalProjectorProperties E L)
    (hB : ∀ (c : Fin n) (y : V), y ∈ M → ((p : O) ^ (c.val * de)) • extremalProjector E c L y ∈ M)
    (x : V) (hx : x ∈ M) : ((p : O) ^ (N0 n * de)) • Inv x ∈ M := by
  obtain ⟨Θ, hΘ1, hΘ2⟩ := weight_projections_integral_findim E
  obtain ⟨y, hy0, hyk, hyI, hyM⟩ := denominator_chain_bound D h2 p O n V E hE M Inv hInv L de hA hB (Θ 0 x)
    (weight_projection_mem_weightSpace E hE Θ hΘ2 0 x) (binomial_subring_preserves_lattice hM _ (hΘ1 0) x hx) n le_rfl
  have hInvy : Inv y = y := by
    by_cases hy : y = 0
    · rw [hy, map_zero]
    · apply hInv.1
      exact Submodule.subset_span ⟨1, one_mem _, y, ⟨hy, hy0, fun a b _ => hyk a b a.2 b.2⟩, rfl⟩
  rw [invariant_projection_through_zero_weight D h2 E hE Inv hInv Θ hΘ2 x, ← hyI, hInvy]
  rwa [Finset.sum_range_id] at hyM
end Formalism.MainNotions.G.GLWeightTheory
