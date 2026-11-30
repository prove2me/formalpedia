-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.isotypicProjectorTheoremField_of_linfty_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:15:56.595656+00:00
-- url     : https://prove2.me/submissions/ffbc666f-20bd-4a20-a7c2-6ee5b6cd4f54

import Definitions.hex_46.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightMemWeightsOfNeZero
import Definitions.hex_01.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LatticeTheoremSingleRepLinf
import Theorems.hex_bb.hex_fe.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_theorem_single_rep_linf
import Theorems.hex_1f.hex_11.Thm_Formalism_MainNotions_G_GLWeightTheory_hom_lattice_dividedPower_stable
import Theorems.hex_d6.hex_92.Thm_Formalism_MainNotions_G_GLWeightTheory_hom_space_is_representation
import Theorems.hex_5f.hex_a2.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_exists
import Theorems.hex_aa.hex_06.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projector_trace_formula
import Theorems.hex_11.hex_28.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_submodules_span_top
import Theorems.hex_ce.hex_c0.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_adapted_basis_exists
import Theorems.hex_e3.hex_cf.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_is_representation
import Theorems.hex_76.hex_60.Thm_P2M_Formalism_MainNotions_G_GLWeightTheory_pow_smul_mem_of_le__626d74331851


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h : InvariantDenominatorLinftyBound) : IsotypicProjectorTheoremField D := by
  intro p n' O _ _ _ S hG n _ V _ _ _ _ _ E hE M hM hMQ Sw hSw e he x hx
  rw [Finset.smul_sum]
  refine M.sum_mem fun lam hlam => ?_
  have h1 := lattice_theorem_single_rep_linf h (isotypic_submodules_span_top D h2) restriction_is_representation hom_space_is_representation (invariant_projection_exists D h2) (isotypic_projector_trace_formula D h2)
    lattice_adapted_basis_exists hom_lattice_dividedPower_stable p n' O S hG n V E hE M hM hMQ lam (hSw lam hlam) (e lam) (he lam hlam) x hx
  refine pow_smul_mem_of_le' M _ ?_ h1
  exact Finset.le_sup (f := fun lam => N0 n * deF p n (ellOf E (MQ M) + ellWt lam)) hlam
end Formalism.MainNotions.G.GLWeightTheory
