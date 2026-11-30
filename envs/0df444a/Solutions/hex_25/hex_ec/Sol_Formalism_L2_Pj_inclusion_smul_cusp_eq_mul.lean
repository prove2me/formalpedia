-- Prove2me | solution 1 for Formalism.L2.Pj.inclusion_smul_cusp_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:32:50.492138+00:00
-- url     : https://prove2.me/submissions/ff49492d-7a99-446d-bf29-4fc3f5f32148

import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
import Theorems.hex_9c.hex_95.Thm_Formalism_L2_Pj_CurveModel_coe_smul_base_cusp_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} (hw : ∀ ζ, FromW ζ (y ζ))
namespace Formalism.L2.Pj
theorem _root_.solution (g0 : B.Cusp j wF) (b : ↥(Frac0 (xplus X E hM) la G.w)) :
    ιW (hsW hw) ((b • g0H g0 : ↥(HK (xplus X E hM) la G.w wF)) : Lw (xplus X E hM) la G.w) =
      ιW (hsW hw) (b : Lw (xplus X E hM) la G.w) * g0L hw g0 := by
  rw [CurveModel.coe_smul_base_cusp_form (g0 := g0) b, map_mul]
end Formalism.L2.Pj
