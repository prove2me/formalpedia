-- Prove2me | Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
-- name    : GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:08:44.346282+00:00
-- url     : https://prove2.me/theorems/e738245a-821d-4154-84e6-8659853ef635
-- title:
--   PCutoffs
-- statement:
--   Definitions and structural lemmas for PCutoffs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PCutoffs.lean

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Theorems.hex_e6.hex_73.Thm_ReciprocityTheory_AnForm_M_PLAux_chartPush_eq_zero
import Theorems.hex_0e.hex_69.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiffOn_compat
import Theorems.hex_6f.hex_83.Thm_ReciprocityTheory_AnForm_M_PLAux_isCompact_symm_image
import Theorems.hex_36.hex_a8.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_chartPush

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Regular
open Metric Set Filter Topology
open scoped ContDiff Manifold
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open ReciprocityTheory.AnForm.M.PLAux (chartPush chartPush_eq_zero isCompact_symm_image smooth_chartPush
  contDiffOn_compat)
noncomputable section
end
end GroundTheory.Heights₂.Heights.Regular


