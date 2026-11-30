-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.hasse_bcV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:09.480218+00:00
-- url     : https://prove2.me/submissions/ef6c4418-0c58-4330-87f1-88f8671b033d

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_3a.hex_ea.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_bcV
import Theorems.hex_eb.hex_47.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {β : Idx D j N →₀ ℕ} (hβ : β ≠ 0) (v : X.Vl la) :
    hasse X la w β (algebraMap (Rp X la N) (Lc X la w) (bcV X la N v)) = 0 := by
  rw [hasse_algebraMap, hasseRp_bcV X la hβ, map_zero]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
