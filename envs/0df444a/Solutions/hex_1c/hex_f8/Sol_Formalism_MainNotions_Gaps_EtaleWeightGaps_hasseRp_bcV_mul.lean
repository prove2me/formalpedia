-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_bcV_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:00.555674+00:00
-- url     : https://prove2.me/submissions/ec6079f8-3da7-40ac-a279-78517a0f92fb

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (β : Idx D j N →₀ ℕ) (v : X.Vl la) (x : Rp X la N) :
    hasseRp X la N β (bcV X la N v * x) = bcV X la N v * hasseRp X la N β x := (tayRp_isCst_bcV X la N v).co_mul β x
end Formalism.MainNotions.Gaps.EtaleWeightGaps
