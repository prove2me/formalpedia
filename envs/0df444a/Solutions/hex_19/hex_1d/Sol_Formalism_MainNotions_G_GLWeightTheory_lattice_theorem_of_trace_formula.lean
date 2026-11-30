-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.lattice_theorem_of_trace_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:49.934814+00:00
-- url     : https://prove2.me/submissions/6f3dcaef-cb46-4db5-96ae-dce56e1cefac

import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Definitions.hex_64.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LatticeTheoremOfTraceFormula
import Theorems.hex_84.hex_5c.Thm_Formalism_MainNotions_G_GLWeightTheory_homRep_ell_bounded_by_target
import Theorems.hex_1f.hex_11.Thm_Formalism_MainNotions_G_GLWeightTheory_hom_lattice_dividedPower_stable
import Theorems.hex_d6.hex_92.Thm_Formalism_MainNotions_G_GLWeightTheory_hom_space_is_representation
import Theorems.hex_5f.hex_a2.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_exists
import Theorems.hex_11.hex_28.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_submodules_span_top
import Theorems.hex_ce.hex_c0.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_adapted_basis_exists
import Theorems.hex_84.hex_d3.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_theorem_of_interfaces
import Theorems.hex_e3.hex_cf.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_is_representation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h : InvariantDenominatorEllPBound) (hTh : IsotypicProjectorTraceFormula) : IsotypicProjectorTheoremField D :=
  lattice_theorem_of_interfaces D h (isotypic_submodules_span_top D h2) restriction_is_representation hom_space_is_representation (invariant_projection_exists D h2) hTh lattice_adapted_basis_exists hom_lattice_dividedPower_stable homRep_ell_bounded_by_target
end Formalism.MainNotions.G.GLWeightTheory
