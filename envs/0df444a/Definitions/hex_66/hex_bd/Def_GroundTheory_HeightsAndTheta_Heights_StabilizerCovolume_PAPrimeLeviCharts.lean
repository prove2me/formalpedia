-- Prove2me | Definitions.hex_66.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PAPrimeLeviCharts
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PAPrimeLeviCharts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:56:54.799201+00:00
-- url     : https://prove2.me/theorems/66bdc583-2652-5a82-a9d1-625af4e7b161
-- title:
--   PAPrime Levi Charts
-- statement:
--   Definitions and structural lemmas for PAPrime Levi Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PAPrimeLeviCharts.lean

import Mathlib
import Definitions.hex_4d.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeLeviCharts
import Definitions.hex_cf.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StProjHoloLocal
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_add_smul levi_re_analytic continuousOn_levi)
namespace APrimeLeviCharts
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
section Charts
variable {P : Ideal (MRing ι)} {d : ℕ}
end Charts
end APrimeLeviCharts
end GroundTheory.Heights₂.Heights.NineStatements


