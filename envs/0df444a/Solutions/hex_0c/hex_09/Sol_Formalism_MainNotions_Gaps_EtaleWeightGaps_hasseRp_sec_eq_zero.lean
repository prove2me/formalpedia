-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_sec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:19:42.468347+00:00
-- url     : https://prove2.me/submissions/c6382e80-993d-4747-abdc-558a05672b5c

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_06.hex_ca.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseOp_Tv
import Theorems.hex_6e.hex_f6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_sec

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
theorem _root_.solution {β : Idx D j N →₀ ℕ} (h0 : β ≠ 0) (h1 : ∀ p, β ≠ Finsupp.single p 1)
    (i : Fin (WeightFamilies.dimY D j + 1)) : hasseRp X la N β (sec X la w i) = 0 := by
  rw [hasseRp_sec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hasseOp_Tv, if_neg h0, if_neg (h1 _), map_zero, zero_smul]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
