-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_mem_Vw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:40:13.277128+00:00
-- url     : https://prove2.me/submissions/6b13cd1a-0483-42b3-aba8-2363918ff9ad

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_b8.hex_9a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tayRp_isCst_emb
import Theorems.hex_64.hex_9d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_mem_span_Kp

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {u : WeightFamilies.Wt D j} {x : Rp X la N} (hx : x ∈ Vw X la N u) (β : Idx D j N →₀ ℕ) :
    hasseRp X la N β x ∈ Vw X la N u := by
  have hT : ∀ t ∈ Set.range (fun F : B.Cusp j u => emb X la N (X.inc u F)), Tay.IsCst (tayRp X la N) t := by
    rintro t ⟨F, rfl⟩
    exact tayRp_isCst_emb X la _
  exact hasseRp_mem_span_Kp X la hT hx β
end Formalism.MainNotions.Gaps.EtaleWeightGaps
