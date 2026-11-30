-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.reduction_integral_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:31:14.924834+00:00
-- url     : https://prove2.me/submissions/65fbd649-08cb-4695-8d73-9a71e78a20ee

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Theorems.hex_eb.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ereal_bound
import Theorems.hex_87.hex_9a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoO_embV_mem_AAp
import Theorems.hex_fc.hex_76.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_depth_eq_nu
import Theorems.hex_c3.hex_fd.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Mlat_le_Dp
import Theorems.hex_06.hex_bc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_le_mm
import Theorems.hex_6e.hex_06.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_integralForms_eq_span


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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hC : Q.InCurve) (hT : Q.InTie S) (hw : ∀ k, G.w k ∈ X.WWc S.sW wL)
    {x : ↥(Vw X la G.N (addL wF wL T))} (hx : x ∈ M1 X la G.N (addL wF wL T)) :
    rhoO G la x ∈ Q.AAp T (Q.mm S T 0) := by
  have h2 : M1 X la G.N (addL wF wL T) ≤ (Q.AAp T (Q.mm S T 0)).comap (rhoO G la) := by
    rw [integralForms_eq_span, Submodule.span_le]
    rintro _ ⟨F, rfl⟩
    refine rhoO_embV_mem_AAp Q S hC hT hw _ _ fun ζ => ?_
    refine le_trans ?_ (ereal_bound (t := 0) (depth_eq_nu Q S hT ζ) (Mlat_le_Dp Q _ F.2 ζ))
    refine EReal.coe_le_coe_iff.2 ?_
    have := le_mm Q S (T := T) 0 ζ
    push_cast at this ⊢
    linarith
  exact h2 hx
end Formalism.MainNotions.Gaps.EtaleWeightGaps
