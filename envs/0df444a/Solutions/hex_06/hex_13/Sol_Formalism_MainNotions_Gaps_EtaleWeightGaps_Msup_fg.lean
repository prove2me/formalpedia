-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Msup_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:48:38.674409+00:00
-- url     : https://prove2.me/submissions/df0dac88-d083-4dc7-af1b-467d9253664b

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (ka : WeightFamilies.Wt D j)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hM : Submodule.IsLattice B.KO (B.Mlat j ka)) : (X.Msup ka).FG := by
  unfold Formalism.MainNotions.WeightAlgebra.PJ.Msup Formalism.MainNotions.WeightAlgebra.PJ.emb
  exact hM.fg.map _
end Formalism.MainNotions.Gaps.EtaleWeightGaps
