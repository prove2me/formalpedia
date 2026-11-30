-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.invariant_projection_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:36:10.076188+00:00
-- url     : https://prove2.me/submissions/167ee8ff-7cfb-482e-8a59-85523fecbb92

import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
import Definitions.hex_15.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialPreservesDiagonalStable
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
import Definitions.hex_e1.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorLatticeScaledMem
import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Theorems.hex_7c.hex_86.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_extremal_formula
import Theorems.hex_3b.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_subring_preserves_lattice
import Theorems.hex_0b.hex_15.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_charZero_prime
import Theorems.hex_5a.hex_a4.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_normalOrder
import Theorems.hex_d5.hex_b4.Thm_Formalism_MainNotions_G_GLWeightTheory_extremal_projector_lattice_scaled_mem
import Theorems.hex_5e.hex_6a.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_rep_shifts_weights
import Theorems.hex_89.hex_72.Thm_Formalism_MainNotions_G_GLWeightTheory_normal_order_length_eq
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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h5 : adm5 D) (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (n : ℕ) (V : Type) [AddCommGroup V]
    [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V] [FiniteDimensional (KK O) V]
    (E : GLOps n (KK O) V) (hE : IsGLRep E) (M : Submodule O V) (hM : UZLattice E M)
    (Inv : Module.End (KK O) V) (hInv : IsInvProj E Inv) (L : ℕ)
    (hL : ∀ (k : ℕ) (a b : Fin n), a ≠ b → weightSp E 0 ≠ ⊥ → weightSp E ((k : ℤ) • rootW a b) ≠ ⊥ → k ≤ L)
    (x : V) (hx : x ∈ M) : ((p : O) ^ (N0 n * deF p n L)) • Inv x ∈ M := by
  have hcz := dvr_fraction_field_charZero_prime S hG.prime
  obtain ⟨Θ, hΘ1, hΘ2⟩ := weight_projections_integral_findim E
  obtain ⟨ord, hord⟩ := exists_normalOrder n
  have hπ : IsWtProj E 0 (Θ 0) := by
    constructor
    · intro y hy
      rw [hΘ2 0 0 y hy, if_pos rfl]
    · intro nu hnu y hy
      rw [hΘ2 0 nu y hy, if_neg hnu]
  rw [invariant_projection_extremal_formula D h2 h5 E hE Inv hInv (Θ 0) hπ ord hord _ le_rfl, Module.End.mul_apply, ← normal_order_length_eq hord]
  exact (extremal_projector_lattice_scaled_mem S hG.prime (gl_rep_shifts_weights hE) hM.1 L hL ord hord.2.1 _ _
    (binomial_subring_preserves_lattice hM.1 _ (hΘ1 0) x hx) (weight_projection_mem_weightSpace E hE Θ hΘ2 0 x)).1
end Formalism.MainNotions.G.GLWeightTheory
