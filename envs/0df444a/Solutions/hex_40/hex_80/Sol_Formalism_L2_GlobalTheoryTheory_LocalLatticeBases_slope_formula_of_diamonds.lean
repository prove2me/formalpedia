-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.slope_formula_of_diamonds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:34:19.109428+00:00
-- url     : https://prove2.me/submissions/fbfcb987-2b68-4d44-aab1-37ef847ddf47

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Theorems.hex_e3.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lattice_level_zero_ne_bot
import Theorems.hex_6a.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slice_map_bijective
import Theorems.hex_82.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slice_mem_lattice_iff
import Theorems.hex_b0.hex_c7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slope_formula_of_compatible_slice
import Theorems.hex_09.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slice_summands_orthogonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable (D : D7) (u : D.what₂.Word)
open Classical Formalism.L2.Forms
variable {D u}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hS : Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u) (Tf : FormsTied D u) (hA : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (hE : DiamondElementsExist Tf)
    (hO : MetricOrthogonalClasses D u) (hI : DiamondIsometry D u) : RamifiedSlopeFormula D u :=
  slope_formula_of_compatible_slice D u hS Tf hE (t2sW Tf hE) (slice_map_bijective Tf hE hA) (slice_summands_orthogonal hA hO hI Tf hE) (slice_mem_lattice_iff Tf hE hA)
    (lattice_level_zero_ne_bot Tf hA)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
