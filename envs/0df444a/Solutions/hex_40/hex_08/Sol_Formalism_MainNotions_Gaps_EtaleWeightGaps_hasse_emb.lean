-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.hasse_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:51:46.124308+00:00
-- url     : https://prove2.me/submissions/d2e2ddd2-c5ba-402b-a2df-3ebadee9018b

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_47.hex_db.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_emb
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
theorem _root_.solution {β : Idx D j N →₀ ℕ} (hβ : β ≠ 0) (F : X.Forms) :
    hasse X la w β (algebraMap (Rp X la N) (Lc X la w) (emb X la N F)) = 0 := by
  rw [hasse_algebraMap, hasseRp_emb X la hβ, map_zero]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
