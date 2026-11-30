-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.fraction_smul_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:14:20.263133+00:00
-- url     : https://prove2.me/submissions/589de6b3-f51a-4dcb-904a-39ece326eabb

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_b6.hex_43.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoK_apply
import Theorems.hex_f5.hex_17.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_fraction_smul_toLocalized

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (u : WeightFamilies.Wt D j) (a k T : ℕ) (g : ↥(Vw X la N (addL (wt0 D j) wL k)))
    (f : ↥(Vw X la N (addL u wL T))) : fr0 X la w k g • rhoK X la w u a T f =
      rhoK X la w u a (k + T) ⟨g * f, mul_mem_Vw_addL X la g.2 f.2⟩ := by
  rw [rhoK_apply, rhoK_apply, ← map_smul, fraction_smul_toLocalized]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
