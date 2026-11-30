-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.iterPd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:14:11.364128+00:00
-- url     : https://prove2.me/submissions/d18fdb22-1ab4-4935-a78d-362a67c37821

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_21.hex_cb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_itD_apply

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
theorem _root_.solution (β : Idx D j N →₀ ℕ) (x : Lc X la w) :
    iterPd X la w β x = (∏ p, (β p).factorial) • hasse X la w β x := Tay.itD_apply (X.Kl la) (tayLc_isTay X la w) (tayLc_iterAt X la w) (tayLc_isCst X la w)
    Finset.univ β (Finset.subset_univ _) x
end Formalism.MainNotions.Gaps.EtaleWeightGaps
